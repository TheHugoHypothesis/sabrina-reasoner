import Sabrina.Semantics.Data.Datatypes
import Proofs.Frontend.IO.FunctionalSyntaxSpec

/-! # Proofs for `FunctionalSyntaxSpec.Reads` and Plain Literal Equivalence

Proves:
1. **Plain-literal AST justification** (`decodeLiteral_plainLiteral_eq_xsdString`): for every
   `x : String`, `Datatypes.decodeLiteral ⟨x ++ "@", plainLiteralDatatype⟩` equals
   `Datatypes.decodeLiteral ⟨x, xsdStringDatatype⟩`.
2. **Uniqueness for `Reads`** (`Reads_unique`): every string has at most one meaning under
   `Reads docId`: `Reads docId s a → Reads docId s b → a = b`.
3. **Subsumption** (`Denotes_imp_Reads`): every strictly W3C-valid document is read into the
   exact same `ParsedDocument` by `Reads`: `Denotes docId s doc → Reads docId s doc`.
4. **Targeted tests**: one positive test for each named extension `E1`–`E4`, plus negative
   tests for conflicting prefix redeclaration and empty blank nodes `_:`. -/

namespace Sabrina.OWL2.FunctionalSyntaxSpec

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
  (PrefixMap EntityKind EntityDecl AnnotationSubject AnnotationValue AnnotationAxiom
   ParsedDocument)

/-! ### 1. Plain-Literal AST Convention Justification (Item B) -/

/-- For every string `x`, `parsePlainLiteral (x ++ "@")` yields `some (x, "")`. -/
theorem parsePlainLiteral_append_at (x : String) :
    Datatypes.parsePlainLiteral (x ++ "@") = some (x, "") := by
  unfold Datatypes.parsePlainLiteral
  have hlist : (x ++ "@").toList = x.toList ++ ['@'] := by
    rw [String.toList_append]; rfl
  have hrev : (x ++ "@").toList.reverse = '@' :: x.toList.reverse := by
    rw [hlist, List.reverse_append]; rfl
  rw [hrev]
  have hspan : ('@' :: x.toList.reverse).span (· != '@') = ([], '@' :: x.toList.reverse) := by
    simp [List.span, List.span.loop]
  dsimp only
  rw [hspan]
  simp [List.reverse_reverse, String.ofList_toList]

/-- **Plain-literal semantic equivalence**: under SABRINA's datatype map, untagged `"x"`
    encoded as `⟨x, xsd:string⟩` decodes to the exact same value as W3C's
    `⟨x ++ "@", rdf:PlainLiteral⟩` for every `x : String`. -/
theorem decodeLiteral_plainLiteral_eq_xsdString (x : String) :
    Datatypes.decodeLiteral ⟨x ++ "@", plainLiteralDatatype⟩ =
    Datatypes.decodeLiteral ⟨x, xsdStringDatatype⟩ := by
  have hpl : Datatypes.findDatatype plainLiteralDatatype = some (.str .plainLiteral) := rfl
  have hxs : Datatypes.findDatatype xsdStringDatatype = some (.str .string) := rfl
  simp [Datatypes.decodeLiteral, hpl, hxs, Datatypes.Datatype.parse,
    parsePlainLiteral_append_at, Datatypes.Datatype.contains, Datatypes.StringKind.accepts]

/-! ### 2. Lexical Uniqueness for `Reads` (`TokenizesR_unique`) -/

private theorem pnBase_ne {c : Char} (hb : IsPNCharsBase c) (d : Char)
    (hlt : d.toNat < 0xC0) (h1 : ¬ ('A' ≤ d ∧ d ≤ 'Z')) (h2 : ¬ ('a' ≤ d ∧ d ≤ 'z')) :
    c ≠ d :=
  fun heq => isPNCharsBase_ne_of_toNat (heq ▸ hb) hlt (fun ha => isAsciiAlpha_ne_char ha h1 h2 rfl)

private theorem alpha_ne {c : Char} (ha : IsAsciiAlpha c) (d : Char)
    (h1 : ¬ ('A' ≤ d ∧ d ≤ 'Z')) (h2 : ¬ ('a' ≤ d ∧ d ≤ 'z')) : c ≠ d :=
  isAsciiAlpha_ne_char ha h1 h2

private theorem digit_ne {c : Char} (hd : IsAsciiDigit c) (d : Char)
    (h : ¬ ('0' ≤ d ∧ d ≤ '9')) : c ≠ d :=
  isAsciiDigit_ne_char hd h

private theorem pnBase_not_delim {c : Char} (hb : IsPNCharsBase c) : ¬ IsDelimiter c := by
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals exact pnBase_ne hb _ (by decide) (by decide) (by decide) rfl

private theorem alpha_not_delim {c : Char} (ha : IsAsciiAlpha c) : ¬ IsDelimiter c := by
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals exact alpha_ne ha _ (by decide) (by decide) rfl

private theorem digit_not_delim {c : Char} (hd : IsAsciiDigit c) : ¬ IsDelimiter c := by
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals exact digit_ne hd _ (by decide) rfl

theorem isXMLChar_of_pnCharsBase {c : Char} (h : IsPNCharsBase c) : IsXMLChar c := by
  unfold IsXMLChar
  rcases h with ha | h | h | h | h | h | h | h | h | h | h | h | h
  · have hb := isAsciiAlpha_bounds ha; omega
  all_goals omega

theorem isXMLChar_of_pnChars {c : Char} (h : IsPNChars c) : IsXMLChar c := by
  unfold IsXMLChar
  rcases h with (hb | rfl) | rfl | hd | h | h | h
  · exact isXMLChar_of_pnCharsBase hb
  · right; right; right; left; decide
  · right; right; right; left; decide
  · have hb := isAsciiDigit_bounds hd; omega
  all_goals omega

theorem isE2LocalChar_of_pnChars {c : Char} (h : IsPNChars c) : IsE2LocalChar c := by
  refine ⟨isXMLChar_of_pnChars h, ?_, ?_, ?_, ?_⟩
  · intro hw
    rcases h with (hb | rfl) | rfl | hd | h | h | h
    · exact isPNCharsBase_not_ws hb hw
    · rcases hw with h' | h' | h' | h' <;> cases h'
    · rcases hw with h' | h' | h' | h' <;> cases h'
    · exact isWS_not_digit hw hd
    all_goals (rcases hw with rfl | rfl | rfl | rfl <;> simp at h)
  · intro hd
    rcases h with (hb | rfl) | rfl | hdig | h | h | h
    · exact pnBase_not_delim hb hd
    · rcases hd with h' | h' | h' | h' | h' | h' | h' <;> cases h'
    · rcases hd with h' | h' | h' | h' | h' | h' | h' <;> cases h'
    · exact digit_not_delim hdig hd
    all_goals (rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h)
  · rintro rfl
    rcases h with (hb | h') | h' | hd | h | h | h
    · exact pnBase_ne hb '"' (by decide) (by decide) (by decide) rfl
    · cases h'
    · cases h'
    · exact digit_ne hd '"' (by decide) rfl
    all_goals simp at h
  · rintro rfl
    rcases h with (hb | h') | h' | hd | h | h | h
    · exact pnBase_ne hb '#' (by decide) (by decide) (by decide) rfl
    · cases h'
    · cases h'
    · exact digit_ne hd '#' (by decide) rfl
    all_goals simp at h

theorem isE2LocalChar_of_dot : IsE2LocalChar '.' := by
  refine ⟨by right; right; right; left; decide, ?_, ?_, by decide, by decide⟩
  · rintro (h | h | h | h) <;> cases h
  · rintro (h | h | h | h | h | h | h) <;> cases h

theorem isE2LocalChar_of_pnLocal {cs : List Char} (h : IsPNLocal cs) :
    ∀ c ∈ cs, IsE2LocalChar c := by
  intro c hc
  rcases isPNChars_of_local h c hc with hpn | rfl
  · exact isE2LocalChar_of_pnChars hpn
  · exact isE2LocalChar_of_dot

theorem matchItem_imp_matchItemR {it : LexItem} {w : List Char}
    (h : MatchItem it w) : MatchItemR it w := by
  cases it with
  | tok t =>
    cases t with
    | abbrevIRI pfx loc =>
      rcases h with ⟨hw, hpfx, hloc⟩
      refine ⟨hw, hpfx, ?_, isE2LocalChar_of_pnLocal hloc⟩
      intro he; subst he; exact isPNLocal_nonempty hloc rfl
    | nodeID lid =>
      rcases h with ⟨hw, hlid⟩
      refine ⟨hw, ?_, isE2LocalChar_of_pnLocal hlid⟩
      intro he; subst he; exact isPNLocal_nonempty hlid rfl
    | langTag tag =>
      rcases h with ⟨hw, hbcp⟩
      exact ⟨hw, Or.inl hbcp⟩
    | _ => exact h
  | _ => exact h

theorem matchItemR_nonempty {it : LexItem} {w : List Char} (h : MatchItemR it w) :
    w ≠ [] := by
  cases it with
  | tok t =>
    cases t with
    | abbrevIRI pfx loc =>
      rcases h with ⟨hw, _, _, _⟩
      intro he; rw [he] at hw; simp at hw
    | nodeID lid =>
      rcases h with ⟨hw, _, _⟩
      intro he; rw [he] at hw; cases hw
    | langTag tag =>
      rcases h with ⟨hw, _⟩
      intro he; rw [he] at hw; cases hw
    | _ => exact matchItem_nonempty (by simpa [MatchItemR] using h)
  | _ => exact matchItem_nonempty (by simpa [MatchItemR] using h)

private theorem abbrevIRI_R_head_and_colon {pfx loc : String} {w : List Char}
    (h : MatchItemR (.tok (.abbrevIRI pfx loc)) w) :
    ':' ∈ w ∧
    (∃ c rest, w = c :: rest ∧ (c = ':' ∨ IsPNCharsBase c)) := by
  rcases h with ⟨hw, hpfx, _, _⟩
  refine ⟨by rw [hw]; simp, ?_⟩
  rcases hpfx with rfl | hpre
  · exact ⟨':', loc.toList, by simpa using hw, Or.inl rfl⟩
  · obtain ⟨c0, rest, hpre', hbase⟩ := isPNPrefix_head hpre
    exact ⟨c0, rest ++ ':' :: loc.toList, by rw [hw, hpre']; rfl, Or.inr hbase⟩

private theorem abbrevIRI_R_vs_other {pfx loc : String} {it2 : LexItem} {w : List Char}
    (h1 : MatchItemR (.tok (.abbrevIRI pfx loc)) w) (h2 : MatchItemR it2 w) :
    it2 = .tok (.abbrevIRI pfx loc) := by
  obtain ⟨hcol, c0, rest, hw0, hc0⟩ := abbrevIRI_R_head_and_colon h1
  rcases h1 with ⟨hw1, hpfx1, hne1, _⟩
  cases it2 with
  | ws =>
    rcases h2 with ⟨_, hws⟩
    have hwc0 := hws c0 (by rw [hw0]; simp)
    rcases hc0 with rfl | hb
    · rcases hwc0 with h | h | h | h <;> cases h
    · exact (isPNCharsBase_not_ws hb hwc0).elim
  | comment =>
    rcases h2 with ⟨_, hw2, _⟩
    rw [hw0] at hw2; injection hw2 with hc
    rcases hc0 with rfl | hb
    · cases hc
    · exact (pnBase_ne hb '#' (by decide) (by decide) (by decide) hc).elim
  | tok t2 =>
    cases t2 with
    | lparen | rparen | eq | caret2 =>
      rw [hw0] at h2; injection h2 with hc
      rcases hc0 with rfl | hb
      · cases hc
      · exact (pnBase_ne hb _ (by decide) (by decide) (by decide) hc).elim
    | fullIRI iri =>
      rcases h2 with ⟨hw2, _⟩; rw [hw0] at hw2; injection hw2 with hc
      rcases hc0 with rfl | hb
      · cases hc
      · exact (pnBase_ne hb '<' (by decide) (by decide) (by decide) hc).elim
    | quotedStr val =>
      rcases h2 with ⟨_, hw2, _⟩; rw [hw0] at hw2; injection hw2 with hc
      rcases hc0 with rfl | hb
      · cases hc
      · exact (pnBase_ne hb '"' (by decide) (by decide) (by decide) hc).elim
    | langTag tag =>
      rcases h2 with ⟨hw2, _⟩; rw [hw0] at hw2; injection hw2 with hc
      rcases hc0 with rfl | hb
      · cases hc
      · exact (pnBase_ne hb '@' (by decide) (by decide) (by decide) hc).elim
    | nat n =>
      have hdig := digitsVal_all_digit h2 c0 (by rw [hw0]; simp)
      rcases hc0 with rfl | hb
      · exact (digit_ne hdig ':' (by decide) rfl).elim
      · exact (isPNCharsBase_not_digit hb hdig).elim
    | keyword k =>
      rcases h2 with ⟨hk, hw2⟩
      have halpha := (mem_allKeywords_props hk).2 ':' (by rw [← hw2]; exact hcol)
      exact (alpha_ne halpha ':' (by decide) (by decide) rfl).elim
    | prefixName p2 =>
      rcases h2 with ⟨hw2, hpfx2⟩
      have heq : pfx.toList ++ ':' :: loc.toList = p2.toList ++ ':' :: [] := by
        rw [← hw1, hw2]
      have hnc1 : ':' ∉ pfx.toList := by
        rcases hpfx1 with rfl | hp; · simp
        · exact isPNPrefix_no_colon hp
      have hnc2 : ':' ∉ p2.toList := by
        rcases hpfx2 with rfl | hp; · simp
        · exact isPNPrefix_no_colon hp
      obtain ⟨_, hloc⟩ := list_split_colon_unique hnc1 hnc2 heq
      have : loc = "" := string_toList_inj (by simpa using hloc)
      exact (hne1 this).elim
    | abbrevIRI p2 l2 =>
      rcases h2 with ⟨hw2, hpfx2, _, _⟩
      have heq : pfx.toList ++ ':' :: loc.toList = p2.toList ++ ':' :: l2.toList := by
        rw [← hw1, hw2]
      have hnc1 : ':' ∉ pfx.toList := by
        rcases hpfx1 with rfl | hp; · simp
        · exact isPNPrefix_no_colon hp
      have hnc2 : ':' ∉ p2.toList := by
        rcases hpfx2 with rfl | hp; · simp
        · exact isPNPrefix_no_colon hp
      obtain ⟨hp, hl⟩ := list_split_colon_unique hnc1 hnc2 heq
      rw [string_toList_inj hp, string_toList_inj hl]
    | nodeID lid =>
      rcases h2 with ⟨hw2, _, _⟩
      rw [hw0] at hw2; injection hw2 with hc
      rcases hc0 with rfl | hb
      · cases hc
      · exact (isPNCharsBase_ne_under hb hc).elim

private theorem nodeID_R_vs_other {lid : String} {it2 : LexItem} {w : List Char}
    (h1 : MatchItemR (.tok (.nodeID lid)) w) (h2 : MatchItemR it2 w) :
    it2 = .tok (.nodeID lid) := by
  have ⟨hw1, _, _⟩ := h1
  cases it2 with
  | ws =>
    rcases h2 with ⟨_, hws⟩
    have := hws '_' (by rw [hw1]; simp)
    rcases this with h | h | h | h <;> cases h
  | comment =>
    rcases h2 with ⟨_, hw2, _⟩; rw [hw1] at hw2; cases hw2
  | tok t2 =>
    cases t2 with
    | lparen | rparen | eq | caret2 => rw [hw1] at h2; cases h2
    | fullIRI iri => rcases h2 with ⟨hw2, _⟩; rw [hw1] at hw2; cases hw2
    | quotedStr val => rcases h2 with ⟨_, hw2, _⟩; rw [hw1] at hw2; cases hw2
    | langTag tag => rcases h2 with ⟨hw2, _⟩; rw [hw1] at hw2; cases hw2
    | nat n =>
      have hdig := digitsVal_all_digit h2 '_' (by rw [hw1]; simp)
      exact (digit_ne hdig '_' (by decide) rfl).elim
    | keyword k =>
      rcases h2 with ⟨hk, hw2⟩
      have halpha := (mem_allKeywords_props hk).2 '_' (by rw [← hw2, hw1]; simp)
      exact (alpha_ne halpha '_' (by decide) (by decide) rfl).elim
    | prefixName p2 =>
      rcases h2 with ⟨hw2, hpfx2⟩
      rcases hpfx2 with rfl | hp
      · rw [hw1] at hw2; cases hw2
      · obtain ⟨c0, rest, hp', hb⟩ := isPNPrefix_head hp
        rw [hp'] at hw2; rw [hw1] at hw2
        injection hw2 with hc
        exact (isPNCharsBase_ne_under hb hc.symm).elim
    | abbrevIRI p2 l2 =>
      have := abbrevIRI_R_vs_other h2 h1
      cases this
    | nodeID lid2 =>
      rcases h2 with ⟨hw2, _, _⟩
      rw [hw1] at hw2
      injection hw2 with _ hrest
      injection hrest with _ hl
      rw [string_toList_inj hl]

private theorem langTag_R_vs_other {tag : String} {it2 : LexItem} {w : List Char}
    (h1 : MatchItemR (.tok (.langTag tag)) w) (h2 : MatchItemR it2 w) :
    it2 = .tok (.langTag tag) := by
  rcases h1 with ⟨hw1, htag⟩
  cases it2 with
  | ws =>
    rcases h2 with ⟨_, hws⟩
    have := hws '@' (by rw [hw1]; simp)
    rcases this with h | h | h | h <;> cases h
  | comment =>
    rcases h2 with ⟨_, hw2, _⟩; rw [hw1] at hw2; cases hw2
  | tok t2 =>
    cases t2 with
    | lparen | rparen | eq | caret2 => rw [hw1] at h2; cases h2
    | fullIRI _ => rcases h2 with ⟨hw2, _⟩; rw [hw1] at hw2; cases hw2
    | quotedStr _ => rcases h2 with ⟨_, hw2, _⟩; rw [hw1] at hw2; cases hw2
    | langTag tag2 =>
      rcases h2 with ⟨hw2, _⟩
      rw [hw1] at hw2; injection hw2 with _ hl
      rw [string_toList_inj hl]
    | nat _ =>
      have hdig := digitsVal_all_digit h2 '@' (by rw [hw1]; simp)
      exact (digit_ne hdig '@' (by decide) rfl).elim
    | keyword k =>
      rcases h2 with ⟨hk, hw2⟩
      have halpha := (mem_allKeywords_props hk).2 '@' (by rw [← hw2, hw1]; simp)
      exact (alpha_ne halpha '@' (by decide) (by decide) rfl).elim
    | prefixName p2 =>
      rcases h2 with ⟨hw2, hpfx2⟩
      rcases hpfx2 with rfl | hp
      · rw [hw1] at hw2; cases hw2
      · obtain ⟨c0, _, hp', hb⟩ := isPNPrefix_head hp
        rw [hp'] at hw2; rw [hw1] at hw2; injection hw2 with hc
        exact (pnBase_ne hb '@' (by decide) (by decide) (by decide) hc.symm).elim
    | abbrevIRI _ _ =>
      have := abbrevIRI_R_vs_other h2 (show MatchItemR (.tok (.langTag tag)) w from ⟨hw1, htag⟩)
      cases this
    | nodeID _ =>
      have := nodeID_R_vs_other h2 (show MatchItemR (.tok (.langTag tag)) w from ⟨hw1, htag⟩)
      cases this

/-- No-ties theorem for `MatchItemR`: distinct `LexItem`s never match the same word. -/
theorem matchItemR_unique {it1 it2 : LexItem} {w : List Char}
    (h1 : MatchItemR it1 w) (h2 : MatchItemR it2 w) : it1 = it2 := by
  cases it1 with
  | tok t1 =>
    cases t1 with
    | abbrevIRI p1 l1 => exact (abbrevIRI_R_vs_other h1 h2).symm
    | nodeID lid1 => exact (nodeID_R_vs_other h1 h2).symm
    | langTag tag1 => exact (langTag_R_vs_other h1 h2).symm
    | _ =>
      cases it2 with
      | tok t2 =>
        cases t2 with
        | abbrevIRI p2 l2 => exact abbrevIRI_R_vs_other h2 h1
        | nodeID lid2 => exact nodeID_R_vs_other h2 h1
        | langTag tag2 => exact langTag_R_vs_other h2 h1
        | _ => exact matchItem_unique h1 h2
      | _ => exact matchItem_unique h1 h2
  | _ =>
    cases it2 with
    | tok t2 =>
      cases t2 with
      | abbrevIRI p2 l2 => exact abbrevIRI_R_vs_other h2 h1
      | nodeID lid2 => exact nodeID_R_vs_other h2 h1
      | langTag tag2 => exact langTag_R_vs_other h2 h1
      | _ => exact matchItem_unique h1 h2
    | _ => exact matchItem_unique h1 h2

theorem greedyMatchR_unique {cs : List Char} {it1 it2 : LexItem} {w1 w2 r1 r2 : List Char}
    (h1 : GreedyMatchR cs it1 w1 r1) (h2 : GreedyMatchR cs it2 w2 r2) :
    it1 = it2 ∧ w1 = w2 ∧ r1 = r2 := by
  obtain ⟨heq1, hm1, hmax1⟩ := h1
  obtain ⟨heq2, hm2, hmax2⟩ := h2
  have hlen : w1.length = w2.length :=
    Nat.le_antisymm (hmax2 it1 w1 r1 heq1 hm1) (hmax1 it2 w2 r2 heq2 hm2)
  have happ : w1 ++ r1 = w2 ++ r2 := heq1.symm.trans heq2
  obtain ⟨hw, hr⟩ := List.append_inj happ hlen
  subst hw; subst hr
  exact ⟨matchItemR_unique hm1 hm2, rfl, rfl⟩

theorem tokenizesR_unique {cs : List Char} {ts1 ts2 : List Terminal}
    (h1 : TokenizesR cs ts1) (h2 : TokenizesR cs ts2) : ts1 = ts2 := by
  induction h1 generalizing ts2 with
  | nil =>
    cases h2 with
    | nil => rfl
    | skipWS hg _ | skipComment hg _ | emitNoSep hg _ _ | emitWithSep hg _ _ _ _ _ _ =>
      obtain ⟨heq, hm, _⟩ := hg
      exact (matchItemR_nonempty hm (List.append_eq_nil_iff.mp heq.symm).1).elim
  | skipWS hg1 _ ih =>
    cases h2 with
    | nil =>
      obtain ⟨heq, hm, _⟩ := hg1
      exact (matchItemR_nonempty hm (List.append_eq_nil_iff.mp heq.symm).1).elim
    | skipWS hg2 h2' =>
      obtain ⟨_, _, rfl⟩ := greedyMatchR_unique hg1 hg2
      exact ih h2'
    | skipComment hg2 _ | emitNoSep hg2 _ _ | emitWithSep hg2 _ _ _ _ _ _ =>
      obtain ⟨hi, _, _⟩ := greedyMatchR_unique hg1 hg2; cases hi
  | skipComment hg1 _ ih =>
    cases h2 with
    | nil =>
      obtain ⟨heq, hm, _⟩ := hg1
      exact (matchItemR_nonempty hm (List.append_eq_nil_iff.mp heq.symm).1).elim
    | skipComment hg2 h2' =>
      obtain ⟨_, _, rfl⟩ := greedyMatchR_unique hg1 hg2
      exact ih h2'
    | skipWS hg2 _ | emitNoSep hg2 _ _ | emitWithSep hg2 _ _ _ _ _ _ =>
      obtain ⟨hi, _, _⟩ := greedyMatchR_unique hg1 hg2; cases hi
  | emitNoSep hg1 hok1 _ ih =>
    cases h2 with
    | nil =>
      obtain ⟨heq, hm, _⟩ := hg1
      exact (matchItemR_nonempty hm (List.append_eq_nil_iff.mp heq.symm).1).elim
    | skipWS hg2 _ | skipComment hg2 _ =>
      obtain ⟨hi, _, _⟩ := greedyMatchR_unique hg1 hg2; cases hi
    | emitNoSep hg2 _ h2' =>
      obtain ⟨hi, _, rfl⟩ := greedyMatchR_unique hg1 hg2
      injection hi with ht; subst ht
      exact congrArg (_ :: ·) (ih h2')
    | emitWithSep hg2 hne2 hnr2 hns2 _ _ _ =>
      obtain ⟨_, rfl, rfl⟩ := greedyMatchR_unique hg1 hg2
      rcases hok1 with hd | hr | hs
      · exact (hne2 hd).elim
      · exact (hnr2 hr).elim
      · exact (hns2 hs).elim
  | emitWithSep hg1 hne1 hnr1 hns1 _ hgs1 _ ih =>
    cases h2 with
    | nil =>
      obtain ⟨heq, hm, _⟩ := hg1
      exact (matchItemR_nonempty hm (List.append_eq_nil_iff.mp heq.symm).1).elim
    | skipWS hg2 _ | skipComment hg2 _ =>
      obtain ⟨hi, _, _⟩ := greedyMatchR_unique hg1 hg2; cases hi
    | emitNoSep hg2 hok2 _ =>
      obtain ⟨_, rfl, rfl⟩ := greedyMatchR_unique hg1 hg2
      rcases hok2 with hd | hr | hs
      · exact (hne1 hd).elim
      · exact (hnr1 hr).elim
      · exact (hns1 hs).elim
    | emitWithSep hg2 _ _ _ _ hgs2 h2' =>
      obtain ⟨hi, _, rfl⟩ := greedyMatchR_unique hg1 hg2
      injection hi with ht; subst ht
      obtain ⟨_, _, rfl⟩ := greedyMatchR_unique hgs1 hgs2
      exact congrArg (_ :: ·) (ih h2')

/-! ### 3. Phrase-Structure Uniqueness for `Reads` (`DocumentR_unique`, `Reads_unique`) -/

theorem iriR_det : DetIRI IRIR where
  unique h1 h2 := by
    cases h1 with
    | full => cases h2; exact ⟨rfl, rfl⟩
    | «abbrev» hl1 =>
      cases h2 with
      | «abbrev» hl2 =>
        rw [hl1] at hl2; injection hl2 with hb; subst hb; exact ⟨rfl, rfl⟩
    | emptyLocal hl1 =>
      cases h2 with
      | emptyLocal hl2 =>
        rw [hl1] at hl2; injection hl2 with hb; subst hb; exact ⟨rfl, rfl⟩
  not_rparen h := by cases h <;> simp
  not_nodeID h := by cases h
  not_quotedStr h := by cases h
  not_keyword h := by
    generalize hts : (Terminal.keyword _ :: _) = ts at h
    cases h <;> cases hts

theorem balancedR_unique {ts r1 r2 : List Terminal}
    (h1 : BalancedR ts r1) (h2 : BalancedR ts r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | nil hr1 =>
    cases h2 with
    | nil _ => rfl
    | paren _ _ => cases hr1
    | atom _ hnr _ => exact (hnr (by simpa using hr1)).elim
  | paren hb1 _ ih1 ih2 =>
    cases h2 with
    | nil hr2 => cases hr2
    | paren hb2 hr2 =>
      have heq := ih1 hb2
      injection heq with _ hts1
      subst hts1
      exact ih2 hr2
    | atom hnl _ _ => exact (hnl rfl).elim
  | atom hnl hnr _ ih =>
    cases h2 with
    | nil hr2 => exact (hnr (by simpa using hr2)).elim
    | paren _ _ => exact (hnl rfl).elim
    | atom _ _ h2' => exact ih h2'

theorem annotationR_unique {ts r1 r2 : List Terminal}
    (h1 : AnnotationR ts r1) (h2 : AnnotationR ts r2) : r1 = r2 := by
  cases h1 with
  | mk hb1 =>
    cases h2 with
    | mk hb2 =>
      have heq := balancedR_unique hb1 hb2
      injection heq

theorem annotationsR_unique {ts r1 r2 : List Terminal}
    (h1 : AnnotationsR ts r1) (h2 : AnnotationsR ts r2) : r1 = r2 := by
  induction h1 generalizing r2 with
  | nil hne =>
    cases h2 with
    | nil _ => rfl
    | cons ha _ => cases ha; exact (hne rfl).elim
  | cons ha1 _ ih =>
    cases h2 with
    | nil hne => cases ha1; exact (hne rfl).elim
    | cons ha2 hs2 =>
      obtain rfl := annotationR_unique ha1 ha2
      exact ih hs2

theorem annotationsR_det : DetAnnots (fun _ _ => AnnotationsR) :=
  ⟨fun h1 h2 => annotationsR_unique h1 h2⟩

private theorem prefixDeclsR_unique {pm ts r1 r2 pm1 pm2}
    (h1 : PrefixDeclsR pm ts r1 pm1) (h2 : PrefixDeclsR pm ts r2 pm2) :
    r1 = r2 ∧ pm1 = pm2 := by
  induction h1 generalizing r2 pm2 with
  | nil hne =>
    cases h2 with
    | nil _ => exact ⟨rfl, rfl⟩
    | cons _ _ => exact (hne rfl).elim
  | cons _ _ ih =>
    cases h2 with
    | nil hne => exact (hne rfl).elim
    | cons _ h2' => exact ih h2'

private theorem iriR_not_notIRIStartR {pm ts rem iri} (h : IRIR pm ts rem iri) :
    ¬ NotIRIStartR ts := by
  intro ⟨h1, h2, h3⟩
  cases h with
  | full => exact h1 _ rfl
  | «abbrev» _ => exact h2 _ _ rfl
  | emptyLocal _ => exact h3 _ rfl

private theorem bodyItemP_not_head_rparen {docId pm ts rem b}
    (h : BodyItemP docId pm ts rem b) : ts.head? ≠ some .rparen := by
  cases h with
  | imp hi => cases hi; simp
  | ontAnnot ha => cases ha; simp
  | item hx => exact axiomItemG_not_head_rparen hx

private theorem axiomItemG_not_import {I A docId pm rest rem it}
    (h : AxiomItemG I A docId pm (.keyword "Import" :: rest) rem it) : False := by
  generalize hts : (Terminal.keyword "Import" :: rest) = ts at h
  cases h with
  | dlSafeRule hr => cases hr; injection hts with hk _; simp at hk
  | _ => injection hts with hk _; simp at hk

private theorem axiomItemG_not_annotation {I A docId pm rest rem it}
    (h : AxiomItemG I A docId pm (.keyword "Annotation" :: rest) rem it) : False := by
  generalize hts : (Terminal.keyword "Annotation" :: rest) = ts at h
  cases h with
  | dlSafeRule hr => cases hr; injection hts with hk _; simp at hk
  | _ => injection hts with hk _; simp at hk

private theorem bodyItemP_unique {docId pm ts r1 r2 b1 b2}
    (h1 : BodyItemP docId pm ts r1 b1) (h2 : BodyItemP docId pm ts r2 b2) :
    r1 = r2 ∧ b1 = b2 := by
  cases h1 with
  | imp hi1 =>
    cases h2 with
    | imp hi2 =>
      obtain ⟨rfl, rfl⟩ := importG_unique iriR_det hi1 hi2; exact ⟨rfl, rfl⟩
    | ontAnnot ha2 =>
      cases hi1
      exact (by_eq (P := fun t => AnnotationR t _) ha2 fun _ hts h => by
        cases h; injection hts with hk _; simp at hk)
    | item hx2 => cases hi1; exact (axiomItemG_not_import hx2).elim
  | ontAnnot ha1 =>
    cases h2 with
    | imp hi2 =>
      cases ha1
      exact (by_eq (P := fun t => ImportG IRIR _ t _ _) hi2 fun _ hts h => by
        cases h; injection hts with hk _; simp at hk)
    | ontAnnot ha2 =>
      obtain rfl := annotationR_unique ha1 ha2; exact ⟨rfl, rfl⟩
    | item hx2 => cases ha1; exact (axiomItemG_not_annotation hx2).elim
  | item hx1 =>
    cases h2 with
    | imp hi2 => cases hi2; exact (axiomItemG_not_import hx1).elim
    | ontAnnot ha2 => cases ha2; exact (axiomItemG_not_annotation hx1).elim
    | item hx2 =>
      obtain ⟨rfl, rfl⟩ := axiomItemG_unique iriR_det annotationsR_det hx1 hx2
      exact ⟨rfl, rfl⟩

/-- Phrase-structure uniqueness for `Reads`: a terminal sequence has at most one
    `DocumentR` derivation. -/
theorem documentR_unique {docId : String} {ts : List Terminal} {d1 d2 : ParsedDocument}
    (h1 : DocumentR docId ts d1) (h2 : DocumentR docId ts d2) : d1 = d2 := by
  cases h1 with
  | mk hp1 hh1 hb1 =>
    cases h2 with
    | mk hp2 hh2 hb2 =>
      obtain ⟨hts1, rfl⟩ := prefixDeclsR_unique hp1 hp2
      injection hts1 with _ hts1'
      injection hts1' with _ hts1''
      subst hts1''
      obtain ⟨rfl, hhdr⟩ := optHeaderIRIsG_unique iriR_det
        (fun h => iriR_not_notIRIStartR h) hh1 hh2
      injection hhdr with hont hver; subst hont; subst hver
      obtain ⟨_, rfl⟩ := manyP_unique (fun _ _ _ h => bodyItemP_not_head_rparen h)
        (fun _ _ _ _ _ => bodyItemP_unique) hb1 hb2
      rfl

/-- **Uniqueness theorem for `Reads`**: every text is read into at most one
    `ParsedDocument` for a given document ID. -/
theorem Reads_unique {docId : String} {s : String} {a b : ParsedDocument}
    (ha : Reads docId s a) (hb : Reads docId s b) : a = b := by
  obtain ⟨ts1, ht1, hd1⟩ := ha
  obtain ⟨ts2, ht2, hd2⟩ := hb
  obtain rfl := tokenizesR_unique ht1 ht2
  exact documentR_unique hd1 hd2

/-! ### 4. Subsumption: `Denotes docId s doc → Reads docId s doc` -/

private theorem not_sep_of_nonSpecial_matchItemR {it : LexItem} {w : List Char}
    {c0 : Char} {rest : List Char}
    (hm : MatchItemR it w) (hw : w = c0 :: rest)
    (hns : ¬ IsWS c0 ∧ c0 ≠ '#' ∧ ¬ IsDelimiter c0 ∧ c0 ≠ '"') :
    ∀ c ∈ w, ¬ IsWS c ∧ ¬ IsDelimiter c ∧ c ≠ '#' := by
  have not_delim_of_alpha : ∀ {x}, IsAsciiAlpha x → ¬ IsDelimiter x := fun ha => alpha_not_delim ha
  have not_delim_of_digit : ∀ {x}, IsAsciiDigit x → ¬ IsDelimiter x := fun hd => digit_not_delim hd
  cases it with
  | ws =>
    rcases hm with ⟨_, hws⟩
    exact (hns.1 (hws c0 (by rw [hw]; simp))).elim
  | comment =>
    rcases hm with ⟨_, hw', _⟩; rw [hw] at hw'; injection hw' with hc
    exact (hns.2.1 hc).elim
  | tok t =>
    cases t with
    | lparen =>
      rw [hw] at hm; injection hm with hc; exact (hns.2.2.1 (hc ▸ Or.inr (Or.inl rfl))).elim
    | rparen =>
      rw [hw] at hm; injection hm with hc
      exact (hns.2.2.1 (hc ▸ Or.inr (Or.inr (Or.inl rfl)))).elim
    | eq => rw [hw] at hm; injection hm with hc; exact (hns.2.2.1 (hc ▸ Or.inl rfl)).elim
    | caret2 =>
      rw [hw] at hm; injection hm with hc
      exact (hns.2.2.1 (hc ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))).elim
    | fullIRI _ =>
      rcases hm with ⟨hw', _⟩; rw [hw] at hw'; injection hw' with hc
      exact (hns.2.2.1 (hc ▸ Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
    | quotedStr _ =>
      rcases hm with ⟨_, hw', _⟩; rw [hw] at hw'; injection hw' with hc
      exact (hns.2.2.2 hc).elim
    | langTag _ =>
      rcases hm with ⟨hw', _⟩; rw [hw] at hw'; injection hw' with hc
      exact (hns.2.2.1 (hc ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).elim
    | keyword k =>
      rcases hm with ⟨hk, rfl⟩
      intro c hc
      have ha := (mem_allKeywords_props hk).2 c hc
      exact ⟨fun hw' => isWS_not_alpha hw' ha, not_delim_of_alpha ha,
        fun h => alpha_ne ha '#' (by decide) (by decide) h⟩
    | nat n =>
      intro c hc
      have hd := digitsVal_all_digit hm c hc
      exact ⟨fun hw' => isWS_not_digit hw' hd, not_delim_of_digit hd,
        fun h => digit_ne hd '#' (by decide) h⟩
    | prefixName pfx =>
      rcases hm with ⟨rfl, hpfx⟩
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hp | rfl
      · rcases hpfx with rfl | hpre
        · simp at hp
        · rcases isPNChars_of_prefix hpre c hp with hpn | rfl
          · have he := isE2LocalChar_of_pnChars hpn
            exact ⟨he.2.1, he.2.2.1, he.2.2.2.2⟩
          · exact ⟨isE2LocalChar_of_dot.2.1, isE2LocalChar_of_dot.2.2.1,
              isE2LocalChar_of_dot.2.2.2.2⟩
      · refine ⟨?_, ?_, by decide⟩
        · rintro (h | h | h | h) <;> cases h
        · rintro (h | h | h | h | h | h | h) <;> cases h
    | abbrevIRI pfx loc =>
      rcases hm with ⟨rfl, hpfx, _, hloc⟩
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hp | rfl | hl
      · rcases hpfx with rfl | hpre
        · simp at hp
        · rcases isPNChars_of_prefix hpre c hp with hpn | rfl
          · have he := isE2LocalChar_of_pnChars hpn
            exact ⟨he.2.1, he.2.2.1, he.2.2.2.2⟩
          · exact ⟨isE2LocalChar_of_dot.2.1, isE2LocalChar_of_dot.2.2.1,
              isE2LocalChar_of_dot.2.2.2.2⟩
      · refine ⟨?_, ?_, by decide⟩
        · rintro (h | h | h | h) <;> cases h
        · rintro (h | h | h | h | h | h | h) <;> cases h
      · have he := hloc c hl
        exact ⟨he.2.1, he.2.2.1, he.2.2.2.2⟩
    | nodeID lid =>
      rcases hm with ⟨rfl, _, hlid⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hl
      · refine ⟨?_, ?_, by decide⟩
        · rintro (h | h | h | h) <;> cases h
        · rintro (h | h | h | h | h | h | h) <;> cases h
      · refine ⟨?_, ?_, by decide⟩
        · rintro (h | h | h | h) <;> cases h
        · rintro (h | h | h | h | h | h | h) <;> cases h
      · have he := hlid c hl
        exact ⟨he.2.1, he.2.2.1, he.2.2.2.2⟩

private theorem mem_of_append_longer {α : Type} {w w' rest rest' : List α} {c : α}
    (heq : w ++ c :: rest = w' ++ rest') (hlt : w.length < w'.length) : c ∈ w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => simp at hlt
    | cons a as => injection heq with h _; subst h; simp
  | cons a as ih =>
    cases w' with
    | nil => simp at hlt
    | cons b bs =>
      injection heq with _ htl
      have hlt' : as.length < bs.length := by simpa using hlt
      exact List.mem_cons_of_mem b (ih htl hlt')

private theorem isBCP47LanguageTag_chars {tag : List Char} (h : IsBCP47LanguageTag tag) :
    tag ≠ [] ∧ ∀ c ∈ tag, IsAsciiAlphanum c ∨ c = '-' := by
  have hjoin : ∀ ps : List (List Char), (∀ s ∈ ps, ∀ c ∈ s, IsAsciiAlphanum c) →
      ∀ c ∈ JoinHyphen ps, IsAsciiAlphanum c ∨ c = '-' := by
    intro ps hp c hc
    induction ps with
    | nil => simp [JoinHyphen] at hc
    | cons p rest ih =>
      cases rest with
      | nil => exact Or.inl (hp p (List.mem_cons_self ..) c hc)
      | cons q qs =>
        simp only [JoinHyphen, List.mem_append, List.mem_cons] at hc
        rcases hc with h1 | rfl | h2
        · exact Or.inl (hp p (List.mem_cons_self ..) c h1)
        · exact Or.inr rfl
        · exact ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) h2
  rcases h with hlt | ⟨priv, hpriv, rfl⟩ | ⟨g, hg, hmap⟩
  · rcases hlt with ⟨lang, script, region, variants, exts, priv,
      hlang, hscript, hregion, hvars, hexts, hpriv, rfl⟩
    have hne : JoinHyphen (lang ++ script ++ region ++ variants ++ exts.flatten ++ priv) ≠ [] := by
      have hf : ∃ p rest, lang ++ script ++ region ++ variants ++ exts.flatten ++ priv = p :: rest ∧ p ≠ [] := by
        rcases hlang with ⟨p, ext, rfl, hp, _⟩ | ⟨p, rfl, hp⟩
        · refine ⟨p, ext ++ script ++ region ++ variants ++ exts.flatten ++ priv, by simp, ?_⟩
          intro h0; have := hp.1; simp [h0] at this
        · refine ⟨p, script ++ region ++ variants ++ exts.flatten ++ priv, by simp, ?_⟩
          intro h0; have := hp.1; simp [h0] at this
      rcases hf with ⟨p, rest, heq, hpne⟩
      rw [heq]; cases rest with
      | nil => exact hpne
      | cons _ _ => simp only [JoinHyphen]; intro h0; cases p <;> simp at h0 hpne
    refine ⟨hne, hjoin _ ?_⟩
    intro s hs c hc
    simp only [List.mem_append, List.mem_flatten] at hs
    rcases hs with (((((hs | hs) | hs) | hs) | ⟨e, he, hs⟩) | hs)
    · rcases hlang with ⟨p, ext, rfl, hp, hext⟩ | ⟨p, rfl, hp⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inl (hp.2.2 c hc)
        · rcases hext with rfl | ⟨_, _, ha⟩
          · simp at hs
          · exact Or.inl ((ha s hs).2.2 c hc)
      · simp at hs; subst hs; exact Or.inl (hp.2.2 c hc)
    · rcases hscript with rfl | ⟨sc, rfl, hsc⟩
      · simp at hs
      · simp at hs; subst hs; exact Or.inl (hsc.2.2 c hc)
    · rcases hregion with rfl | ⟨rg, rfl, hrg⟩
      · simp at hs
      · simp at hs; subst hs
        rcases hrg with hrg | hrg
        · exact Or.inl (hrg.2.2 c hc)
        · exact Or.inr (hrg.2.2 c hc)
    · rcases hvars s hs with hv | ⟨d, a, b, c', rfl, hd, ha, hb, hc'⟩
      · exact hv.2.2 c hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact Or.inr hd
        · exact ha
        · exact hb
        · exact hc'
    · rcases hexts e he with ⟨sig, rest, rfl, ⟨c0, rfl, hc0, _, _⟩, _, hrest⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · simp at hc; subst hc; exact hc0
      · exact (hrest s hs).2.2 c hc
    · rcases hpriv with rfl | ⟨x, rest, rfl, hx, _, hrest⟩
      · simp at hs
      · rcases List.mem_cons.mp hs with rfl | hs
        · rcases hx with rfl | rfl <;>
            (simp at hc; subst hc; exact Or.inl (by unfold IsAsciiAlpha; decide))
        · exact (hrest s hs).2.2 c hc
  · rcases hpriv with ⟨x, rest, rfl, hx, hneRest, hrest⟩
    have hne : JoinHyphen (x :: rest) ≠ [] := by
      cases rest with
      | nil => exact False.elim (hneRest rfl)
      | cons _ _ =>
        simp only [JoinHyphen]
        rcases hx with rfl | rfl <;> simp
    refine ⟨hne, hjoin _ ?_⟩
    intro s hs c hc
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases hx with rfl | rfl <;>
        (simp at hc; subst hc; exact Or.inl (by unfold IsAsciiAlpha; decide))
    · exact (hrest s hs).2.2 c hc
  · have hgf : ∀ g ∈ bcp47Grandfathered, g.toList ≠ [] ∧
        ∀ d ∈ g.toList, ('a' ≤ d ∧ d ≤ 'z') ∨ d = '-' := by decide
    obtain ⟨hgne, hgch⟩ := hgf g hg
    refine ⟨fun hnil => by rw [hnil] at hmap; exact hgne hmap.symm, ?_⟩
    intro c hc
    have hd : toAsciiLowerChar c ∈ g.toList := by
      rw [← hmap]; exact List.mem_map_of_mem hc
    have hlow := hgch (toAsciiLowerChar c) hd
    unfold toAsciiLowerChar at hlow
    split at hlow
    · rename_i hAZ; exact Or.inl (Or.inl (Or.inl hAZ))
    · rcases hlow with haz | hdash
      · exact Or.inl (Or.inl (Or.inr haz))
      · exact Or.inr hdash

private theorem not_sep_of_langTag_char {c : Char} (h : IsAsciiAlphanum c ∨ c = '-') :
    ¬ IsWS c ∧ ¬ IsDelimiter c ∧ c ≠ '#' := by
  rcases h with (ha | hd) | rfl
  · exact ⟨fun hw => isWS_not_alpha hw ha, alpha_not_delim ha,
      alpha_ne ha '#' (by decide) (by decide)⟩
  · exact ⟨fun hw => isWS_not_digit hw hd, digit_not_delim hd, digit_ne hd '#' (by decide)⟩
  · refine ⟨?_, ?_, by decide⟩
    · rintro (h | h | h | h) <;> cases h
    · rintro (h | h | h | h | h | h | h) <;> cases h

private theorem matchItemR_eq_matchItem_of_special_head {it : LexItem} {w : List Char}
    {c0 : Char} {rest : List Char}
    (hm : MatchItemR it w) (hw : w = c0 :: rest)
    (hs : IsWS c0 ∨ c0 = '#' ∨ (IsDelimiter c0 ∧ c0 ≠ '@') ∨ c0 = '"') :
    MatchItem it w := by
  cases it with
  | tok t =>
    cases t with
    | abbrevIRI pfx loc =>
      obtain ⟨_, c1, _, hw1, hc1⟩ := abbrevIRI_R_head_and_colon hm
      rw [hw] at hw1; injection hw1 with hc; subst hc
      rcases hc1 with rfl | hb
      · rcases hs with h | h | ⟨h, _⟩ | h
        · rcases h with h' | h' | h' | h' <;> cases h'
        · cases h
        · rcases h with h' | h' | h' | h' | h' | h' | h' <;> cases h'
        · cases h
      · rcases hs with h | h | ⟨h, _⟩ | h
        · exact (isPNCharsBase_not_ws hb h).elim
        · exact (pnBase_ne hb '#' (by decide) (by decide) (by decide) h).elim
        · exact (pnBase_not_delim hb h).elim
        · exact (pnBase_ne hb '"' (by decide) (by decide) (by decide) h).elim
    | nodeID lid =>
      rcases hm with ⟨hw1, _, _⟩
      rw [hw] at hw1; injection hw1 with hc; subst hc
      rcases hs with h | h | ⟨h, _⟩ | h
      · rcases h with h' | h' | h' | h' <;> cases h'
      · cases h
      · rcases h with h' | h' | h' | h' | h' | h' | h' <;> cases h'
      · cases h
    | langTag tag =>
      rcases hm with ⟨hw1, _⟩
      rw [hw] at hw1; injection hw1 with hc; subst hc
      rcases hs with h | h | ⟨_, hne⟩ | h
      · rcases h with h' | h' | h' | h' <;> cases h'
      · cases h
      · exact (hne rfl).elim
      · cases h
    | _ => exact hm
  | _ => exact hm

private theorem greedyMatch_imp_greedyMatchR_special {cs w rest : List Char} {it : LexItem}
    (hg : GreedyMatch cs it w rest)
    (hs : ∀ c0 r, w = c0 :: r → IsWS c0 ∨ c0 = '#' ∨ (IsDelimiter c0 ∧ c0 ≠ '@') ∨ c0 = '"') :
    GreedyMatchR cs it w rest := by
  obtain ⟨heq, hm, hmax⟩ := hg
  refine ⟨heq, matchItem_imp_matchItemR hm, ?_⟩
  intro it' w' rest' heq' hm'
  cases hwn : w with
  | nil => exact (matchItem_nonempty hm hwn).elim
  | cons c0 r =>
    cases hwn' : w' with
    | nil => simp
    | cons c0' r' =>
      have hc : c0 = c0' := by
        have h := heq.symm.trans heq'
        rw [hwn, hwn'] at h
        injection h
      subst hc
      have hm'' : MatchItem it' w' :=
        matchItemR_eq_matchItem_of_special_head hm' hwn' (hs c0 r hwn)
      rw [← hwn, ← hwn']
      exact hmax it' w' rest' heq' hm''

private theorem greedyMatch_imp_greedyMatchR_of_boundary {cs w rest : List Char} {it : LexItem}
    (hg : GreedyMatch cs it w rest)
    (hbd : rest = [] ∨ ∃ c rest0, rest = c :: rest0 ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#')) :
    GreedyMatchR cs it w rest := by
  obtain ⟨heq, hm, hmax⟩ := hg
  cases w with
  | nil => exact (matchItem_nonempty hm rfl).elim
  | cons c0 r =>
    by_cases hs : IsWS c0 ∨ c0 = '#' ∨ (IsDelimiter c0 ∧ c0 ≠ '@') ∨ c0 = '"'
    · exact greedyMatch_imp_greedyMatchR_special ⟨heq, hm, hmax⟩ (fun c1 r1 h => by
        injection h with hc; subst hc; exact hs)
    · by_cases hat : c0 = '@'
      · subst hat
        refine ⟨heq, matchItem_imp_matchItemR hm, ?_⟩
        intro it' w' rest' heq' hm'
        cases w' with
        | nil => simp
        | cons c0' r' =>
          have hc : '@' = c0' := by injection (heq.symm.trans heq')
          subst hc
          rcases hbd with rfl | ⟨c, rest0, rfl, hcs⟩
          · have hlen := congrArg List.length (heq.symm.trans heq')
            simp only [List.append_nil, List.length_append, List.length_cons] at hlen ⊢
            omega
          · by_cases hle : ('@' :: r').length ≤ ('@' :: r).length
            · exact hle
            · have hlt : ('@' :: r).length < ('@' :: r').length := Nat.lt_of_not_ge hle
              have hmem : c ∈ r' := by
                have := mem_of_append_longer (heq.symm.trans heq') hlt
                -- '@' :: r is nonempty, so c cannot be the first element '@'
                have htl : r ++ c :: rest0 = r' ++ rest' := by
                  injection (heq.symm.trans heq')
                exact mem_of_append_longer htl (by simpa using hlt)
              have htag : ∃ tag, it' = .tok (.langTag tag) := by
                cases it' with
                | ws =>
                  have := hm'.2 '@' (by simp); rcases this with h | h | h | h <;> cases h
                | comment => rcases hm' with ⟨_, hw, _⟩; cases hw
                | tok t' =>
                  cases t' with
                  | langTag tag => exact ⟨tag, rfl⟩
                  | lparen | rparen | eq | caret2 => cases hm'
                  | fullIRI _ => rcases hm' with ⟨hw, _⟩; cases hw
                  | quotedStr _ => rcases hm' with ⟨_, hw, _⟩; cases hw
                  | nat _ => exact (digit_ne (digitsVal_all_digit hm' '@' (by simp)) '@' (by decide) rfl).elim
                  | keyword k =>
                    rcases hm' with ⟨hk, hw⟩
                    exact (alpha_ne ((mem_allKeywords_props hk).2 '@' (by rw [← hw]; simp)) '@' (by decide) (by decide) rfl).elim
                  | prefixName p =>
                    rcases hm' with ⟨hw, hp⟩
                    rcases hp with rfl | hpre
                    · cases hw
                    · obtain ⟨c1, _, hp', hb⟩ := isPNPrefix_head hpre
                      rw [hp'] at hw; injection hw with hc
                      exact (pnBase_ne hb '@' (by decide) (by decide) (by decide) hc.symm).elim
                  | abbrevIRI _ _ =>
                    obtain ⟨_, c1, _, hw1, hc1⟩ := abbrevIRI_R_head_and_colon hm'
                    injection hw1 with hc
                    rcases hc1 with rfl | hb
                    · cases hc
                    · exact (pnBase_ne hb '@' (by decide) (by decide) (by decide) hc.symm).elim
                  | nodeID _ => rcases hm' with ⟨hw, _, _⟩; cases hw
              obtain ⟨tag, rfl⟩ := htag
              rcases hm' with ⟨hw', hbcp'⟩
              injection hw' with _ hr'
              have hch := (isBCP47LanguageTag_chars hbcp').2 c (hr' ▸ hmem)
              have hns' := not_sep_of_langTag_char hch
              rcases hcs with hd | hw' | hh
              · exact (hns'.2.1 hd).elim
              · exact (hns'.1 hw').elim
              · exact (hns'.2.2 hh).elim
      · have hns : ¬ IsWS c0 ∧ c0 ≠ '#' ∧ ¬ IsDelimiter c0 ∧ c0 ≠ '"' :=
          ⟨fun h => hs (Or.inl h), fun h => hs (Or.inr (Or.inl h)),
           fun h => hs (Or.inr (Or.inr (Or.inl ⟨h, hat⟩))),
           fun h => hs (Or.inr (Or.inr (Or.inr h)))⟩
        refine ⟨heq, matchItem_imp_matchItemR hm, ?_⟩
        intro it' w' rest' heq' hm'
        cases w' with
        | nil => simp
        | cons c0' r' =>
          have hc : c0 = c0' := by
            have h := heq.symm.trans heq'
            injection h
          subst hc
          rcases hbd with rfl | ⟨c, rest0, rfl, hcs⟩
          · have hlen := congrArg List.length (heq.symm.trans heq')
            simp only [List.append_nil, List.length_append, List.length_cons] at hlen ⊢
            omega
          · by_cases hle : (c0 :: r').length ≤ (c0 :: r).length
            · exact hle
            · have hlt : (c0 :: r).length < (c0 :: r').length := Nat.lt_of_not_ge hle
              have hmem : c ∈ c0 :: r' := mem_of_append_longer (heq.symm.trans heq') hlt
              have hns' := not_sep_of_nonSpecial_matchItemR hm' rfl hns c hmem
              rcases hcs with hd | hw' | hh
              · exact (hns'.2.1 hd).elim
              · exact (hns'.1 hw').elim
              · exact (hns'.2.2 hh).elim

private theorem matchItem_head_special_of_endsWithDelim {t : Terminal} {w : List Char}
    (hm : MatchItem (.tok t) w) (hd : EndsWithDelimiter w) :
    ∀ c0 r, w = c0 :: r → IsWS c0 ∨ c0 = '#' ∨ (IsDelimiter c0 ∧ c0 ≠ '@') ∨ c0 = '"' := by
  obtain ⟨cl, hlast, hdel⟩ := hd
  intro c0 r hw
  cases t with
  | lparen =>
    rw [hw] at hm; injection hm with hc; subst hc
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), by decide⟩))
  | rparen =>
    rw [hw] at hm; injection hm with hc; subst hc
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩))
  | eq =>
    rw [hw] at hm; injection hm with hc; subst hc
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, by decide⟩))
  | caret2 =>
    rw [hw] at hm; injection hm with hc; subst hc
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by decide⟩))
  | fullIRI _ =>
    rcases hm with ⟨hw', _⟩; rw [hw] at hw'; injection hw' with hc; subst hc
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩))
  | quotedStr _ =>
    rcases hm with ⟨_, hw', _⟩; rw [hw] at hw'; injection hw' with hc; subst hc
    exact Or.inr (Or.inr (Or.inr rfl))
  | langTag tag =>
    rcases hm with ⟨hw', hbcp⟩
    obtain ⟨hne, hchars⟩ := isBCP47LanguageTag_chars (Or.inl hbcp)
    have hcl : cl ∈ tag.toList := by
      cases htl : tag.toList with
      | nil => exact (hne htl).elim
      | cons a as =>
        rw [hw', htl] at hlast; simp only [List.getLast?_cons_cons] at hlast
        exact List.mem_of_getLast? hlast
    exact ((not_sep_of_langTag_char (hchars cl hcl)).2.1 hdel).elim
  | keyword k =>
    have hmem : cl ∈ w := List.mem_of_getLast? hlast
    rcases hm with ⟨hk, rfl⟩
    have ha := (mem_allKeywords_props hk).2 cl hmem
    exact (alpha_not_delim ha hdel).elim
  | nat n =>
    have hmem : cl ∈ w := List.mem_of_getLast? hlast
    exact (digit_not_delim (digitsVal_all_digit hm cl hmem) hdel).elim
  | prefixName pfx =>
    rcases hm with ⟨rfl, _⟩
    have hlast' := getLast?_append_cons pfx.toList ':' []
    rw [hlast'] at hlast; injection hlast with hcl; subst hcl
    rcases hdel with h | h | h | h | h | h | h <;> cases h
  | abbrevIRI pfx loc =>
    have hmem : cl ∈ w := List.mem_of_getLast? hlast
    have hmR := matchItem_imp_matchItemR hm
    rcases hm with ⟨hw', hpfx, _⟩
    have hns : ¬ IsWS c0 ∧ c0 ≠ '#' ∧ ¬ IsDelimiter c0 ∧ c0 ≠ '"' := by
      rcases hpfx with rfl | hp
      · rw [hw] at hw'; injection hw' with hc; subst hc
        refine ⟨?_, by decide, ?_, by decide⟩
        · rintro (h | h | h | h) <;> cases h
        · rintro (h | h | h | h | h | h | h) <;> cases h
      · obtain ⟨c1, _, hp', hb⟩ := isPNPrefix_head hp
        rw [hp'] at hw'; rw [hw] at hw'; injection hw' with hc; subst hc
        exact ⟨fun h => isPNCharsBase_not_ws hb h,
          pnBase_ne hb '#' (by decide) (by decide) (by decide),
          pnBase_not_delim hb,
          pnBase_ne hb '"' (by decide) (by decide) (by decide)⟩
    exact ((not_sep_of_nonSpecial_matchItemR hmR hw hns cl hmem).2.1 hdel).elim
  | nodeID lid =>
    have hmem : cl ∈ w := List.mem_of_getLast? hlast
    have hmR := matchItem_imp_matchItemR hm
    rcases hm with ⟨hw', _⟩
    rw [hw] at hw'; injection hw' with hc; subst hc
    have hns : ¬ IsWS '_' ∧ '_' ≠ '#' ∧ ¬ IsDelimiter '_' ∧ '_' ≠ '"' := by
      refine ⟨?_, by decide, ?_, by decide⟩
      · rintro (h | h | h | h) <;> cases h
      · rintro (h | h | h | h | h | h | h) <;> cases h
    exact ((not_sep_of_nonSpecial_matchItemR hmR hw hns cl hmem).2.1 hdel).elim

/-- Every W3C §2.2 tokenization (`Tokenizes`) is also an extended tokenization (`TokenizesR`). -/
theorem tokenizes_imp_tokenizesR {cs : List Char} {ts : List Terminal}
    (h : Tokenizes cs ts) : TokenizesR cs ts := by
  induction h with
  | nil => exact .nil
  | skipWS hg _ ih =>
    refine .skipWS (greedyMatch_imp_greedyMatchR_special hg fun c0 _ hw => ?_) ih
    exact Or.inl (hg.2.1.2 c0 (by rw [hw]; simp))
  | skipComment hg _ ih =>
    refine .skipComment (greedyMatch_imp_greedyMatchR_special hg fun c0 _ hw => ?_) ih
    rcases hg.2.1 with ⟨_, hw', _⟩; rw [hw] at hw'; injection hw' with hc; subst hc
    exact Or.inr (Or.inl rfl)
  | @emitNoSep cs t w rest ts hg hok _ ih =>
    rcases hok with hd | hr | hs
    · have hgR := greedyMatch_imp_greedyMatchR_special hg
        (matchItem_head_special_of_endsWithDelim hg.2.1 hd)
      exact .emitNoSep hgR (Or.inl hd) ih
    · have hgR := greedyMatch_imp_greedyMatchR_of_boundary hg (Or.inl hr)
      exact .emitNoSep hgR (Or.inr (Or.inl hr)) ih
    · obtain ⟨c, hhead, hdel⟩ := hs
      cases hrest : rest with
      | nil => rw [hrest] at hhead; cases hhead
      | cons c' r' =>
        rw [hrest] at hhead; injection hhead with hc; subst hc
        have hgR := greedyMatch_imp_greedyMatchR_of_boundary hg
          (Or.inr ⟨c', r', hrest, Or.inl hdel⟩)
        exact .emitNoSep hgR (Or.inr (Or.inr ⟨c', by simp [hrest], hdel⟩)) ih
  | @emitWithSep cs t w rest sep wSep rest' ts hg hne hnr hns hsep hgs _ ih =>
    have hbd : ∃ c rest0, rest = c :: rest0 ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#') := by
      rcases hgs with ⟨heq, hm, _⟩
      rcases hsep with rfl | rfl
      · rcases hm with ⟨hwne, hws⟩
        cases hws' : wSep with
        | nil => exact (hwne hws').elim
        | cons c r =>
          rw [hws'] at heq
          exact ⟨c, r ++ rest', heq, Or.inr (Or.inl (hws c (by simp [hws'])))⟩
      · rcases hm with ⟨body, hw', _⟩
        rw [hw'] at heq
        exact ⟨'#', body ++ rest', heq, Or.inr (Or.inr rfl)⟩
    have hgR := greedyMatch_imp_greedyMatchR_of_boundary hg (Or.inr hbd)
    have hgsR : GreedyMatchR rest sep wSep rest' := by
      rcases hsep with rfl | rfl
      · exact greedyMatch_imp_greedyMatchR_special hgs fun c0 _ hw =>
          Or.inl (hgs.2.1.2 c0 (by rw [hw]; simp))
      · exact greedyMatch_imp_greedyMatchR_special hgs fun c0 _ hw => by
          rcases hgs.2.1 with ⟨_, hw', _⟩; rw [hw] at hw'; injection hw' with hc; subst hc
          exact Or.inr (Or.inl rfl)
    exact .emitWithSep hgR hne hnr hns hsep hgsR ih

/-! #### Monotonicity of Shared Phrase-Structure Productions -/

private theorem manyP_mono {α : Type} {P1 P2 : List Terminal → List Terminal → α → Prop}
    {Stop : List Terminal → Prop}
    (hmono : ∀ ts rem x, P1 ts rem x → P2 ts rem x)
    {ts rem xs} (h : ManyP P1 Stop ts rem xs) : ManyP P2 Stop ts rem xs := by
  induction h with
  | nil hs => exact .nil hs
  | cons hp _ ih => exact .cons (hmono _ _ _ hp) ih

private theorem iriP_imp_iriR {pm ts rem i} (h : IRIP pm ts rem i) : IRIR pm ts rem i := by
  cases h with
  | full => exact .full
  | «abbrev» hl _ => exact .abbrev hl

private theorem individualG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {docId pm ts rem a} (h : IndividualG I1 docId pm ts rem a) :
    IndividualG I2 docId pm ts rem a := by
  cases h with
  | named hi => exact .named (hI _ _ _ _ hi)
  | anon => exact .anon

private theorem literalG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {pm ts rem l} (h : LiteralG I1 pm ts rem l) : LiteralG I2 pm ts rem l := by
  cases h with
  | typedLit hi => exact .typedLit (hI _ _ _ _ hi)
  | langLit => exact .langLit
  | plainLit h1 h2 => exact .plainLit h1 h2

private theorem objPropG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {pm ts rem r} (h : ObjPropG I1 pm ts rem r) : ObjPropG I2 pm ts rem r := by
  cases h with
  | named hi => exact .named (hI _ _ _ _ hi)
  | inverse hi => exact .inverse (hI _ _ _ _ hi)

private theorem annotationSubjectG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {docId pm ts rem s} (h : AnnotationSubjectG I1 docId pm ts rem s) :
    AnnotationSubjectG I2 docId pm ts rem s := by
  cases h with
  | iri hi => exact .iri (hI _ _ _ _ hi)
  | anon => exact .anon

private theorem annotationValueG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {docId pm ts rem v} (h : AnnotationValueG I1 docId pm ts rem v) :
    AnnotationValueG I2 docId pm ts rem v := by
  cases h with
  | anon => exact .anon
  | iri hi => exact .iri (hI _ _ _ _ hi)
  | lit hl => exact .lit (literalG_mono hI hl)

private theorem facetPairG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {pm ts rem f} (h : FacetPairG I1 pm ts rem f) : FacetPairG I2 pm ts rem f := by
  obtain ⟨ts1, hi, hl⟩ := h
  exact ⟨ts1, hI _ _ _ _ hi, literalG_mono hI hl⟩

private theorem dataRangeG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {pm ts rem d} (h : DataRangeG I1 pm ts rem d) : DataRangeG I2 pm ts rem d :=
  DataRangeG.rec
    (motive_1 := fun ts rem d _ => DataRangeG I2 pm ts rem d)
    (motive_2 := fun ts rem ds _ => DataRangesG I2 pm ts rem ds)
    (fun hi => .datatype (hI _ _ _ _ hi))
    (fun _ _ _ ih1 ih2 ihs => .intersection ih1 ih2 ihs)
    (fun _ _ _ ih1 ih2 ihs => .union ih1 ih2 ihs)
    (fun _ ih => .complement ih)
    (fun hl hm => .oneOf (literalG_mono hI hl) (manyP_mono (fun _ _ _ => literalG_mono hI) hm))
    (fun hi hf hm => .restriction (hI _ _ _ _ hi) (facetPairG_mono hI hf)
      (manyP_mono (fun _ _ _ => facetPairG_mono hI) hm))
    (fun hr => .nil hr)
    (fun _ _ ihd ihs => .cons ihd ihs)
    h

private theorem classExprG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {docId pm ts rem c} (h : ClassExprG I1 docId pm ts rem c) :
    ClassExprG I2 docId pm ts rem c :=
  ClassExprG.rec
    (motive_1 := fun ts rem c _ => ClassExprG I2 docId pm ts rem c)
    (motive_2 := fun ts rem cs _ => ClassExprsG I2 docId pm ts rem cs)
    (fun hi => .named (hI _ _ _ _ hi))
    (fun _ _ _ ih1 ih2 ihs => .intersection ih1 ih2 ihs)
    (fun _ _ _ ih1 ih2 ihs => .union ih1 ih2 ihs)
    (fun _ ih => .complement ih)
    (fun ha hm => .oneOf (individualG_mono hI ha)
      (manyP_mono (fun _ _ _ => individualG_mono hI) hm))
    (fun hr _ ihc => .objectSome (objPropG_mono hI hr) ihc)
    (fun hr _ ihc => .objectAll (objPropG_mono hI hr) ihc)
    (fun hr ha => .objectValue (objPropG_mono hI hr) (individualG_mono hI ha))
    (fun hr => .objectSelf (objPropG_mono hI hr))
    (fun hr => .objectMinUnqual (objPropG_mono hI hr))
    (fun hr _ ihc => .objectMinQual (objPropG_mono hI hr) ihc)
    (fun hr => .objectMaxUnqual (objPropG_mono hI hr))
    (fun hr _ ihc => .objectMaxQual (objPropG_mono hI hr) ihc)
    (fun hr => .objectExactUnqual (objPropG_mono hI hr))
    (fun hr _ ihc => .objectExactQual (objPropG_mono hI hr) ihc)
    (fun hi hd => .dataSome (hI _ _ _ _ hi) (dataRangeG_mono hI hd))
    (fun hi hd => .dataAll (hI _ _ _ _ hi) (dataRangeG_mono hI hd))
    (fun hi hl => .dataValue (hI _ _ _ _ hi) (literalG_mono hI hl))
    (fun hi => .dataMinUnqual (hI _ _ _ _ hi))
    (fun hi hd => .dataMinQual (hI _ _ _ _ hi) (dataRangeG_mono hI hd))
    (fun hi => .dataMaxUnqual (hI _ _ _ _ hi))
    (fun hi hd => .dataMaxQual (hI _ _ _ _ hi) (dataRangeG_mono hI hd))
    (fun hi => .dataExactUnqual (hI _ _ _ _ hi))
    (fun hi hd => .dataExactQual (hI _ _ _ _ hi) (dataRangeG_mono hI hd))
    (fun hr => .nil hr)
    (fun _ _ ihc ihs => .cons ihc ihs)
    h

private theorem swrlIArgG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {docId pm ts rem a} (h : SWRLIArgG I1 docId pm ts rem a) :
    SWRLIArgG I2 docId pm ts rem a := by
  cases h with
  | var hi => exact .var (hI _ _ _ _ hi)
  | ind ha => exact .ind (individualG_mono hI ha)

private theorem swrlDArgG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {pm ts rem a} (h : SWRLDArgG I1 pm ts rem a) : SWRLDArgG I2 pm ts rem a := by
  cases h with
  | var hi => exact .var (hI _ _ _ _ hi)
  | lit hl => exact .lit (literalG_mono hI hl)

private theorem swrlAtomG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {docId pm ts rem a} (h : SWRLAtomG I1 docId pm ts rem a) :
    SWRLAtomG I2 docId pm ts rem a := by
  cases h with
  | classAtom hc ha => exact .classAtom (classExprG_mono hI hc) (swrlIArgG_mono hI ha)
  | dataRangeAtom hd ha => exact .dataRangeAtom (dataRangeG_mono hI hd) (swrlDArgG_mono hI ha)
  | objectPropertyAtom hr ha hb =>
    exact .objectPropertyAtom (objPropG_mono hI hr) (swrlIArgG_mono hI ha) (swrlIArgG_mono hI hb)
  | dataPropertyAtom hp ha hb =>
    exact .dataPropertyAtom (hI _ _ _ _ hp) (swrlIArgG_mono hI ha) (swrlDArgG_mono hI hb)
  | sameIndividualAtom ha hb =>
    exact .sameIndividualAtom (swrlIArgG_mono hI ha) (swrlIArgG_mono hI hb)
  | differentIndividualsAtom ha hb =>
    exact .differentIndividualsAtom (swrlIArgG_mono hI ha) (swrlIArgG_mono hI hb)
  | builtinAtom hb hm =>
    exact .builtinAtom (hI _ _ _ _ hb) (manyP_mono (fun _ _ _ => swrlDArgG_mono hI) hm)

private theorem swrlRuleG_mono {I1 I2 : IRIRel} {A1 A2 : AnnotsRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    (hA : ∀ docId pm ts rem, A1 docId pm ts rem → A2 docId pm ts rem)
    {docId pm ts rem r} (h : SWRLRuleG I1 A1 docId pm ts rem r) :
    SWRLRuleG I2 A2 docId pm ts rem r := by
  cases h with
  | mk ha hb hh =>
    exact .mk (hA _ _ _ _ ha)
      (manyP_mono (fun _ _ _ => swrlAtomG_mono hI) hb)
      (manyP_mono (fun _ _ _ => swrlAtomG_mono hI) hh)

private theorem entityG_mono {I1 I2 : IRIRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    {pm ts rem d} (h : EntityG I1 pm ts rem d) : EntityG I2 pm ts rem d := by
  cases h with
  | cls hi => exact .cls (hI _ _ _ _ hi)
  | datatype hi => exact .datatype (hI _ _ _ _ hi)
  | objectProperty hi => exact .objectProperty (hI _ _ _ _ hi)
  | dataProperty hi => exact .dataProperty (hI _ _ _ _ hi)
  | annotationProperty hi => exact .annotationProperty (hI _ _ _ _ hi)
  | namedIndividual hi => exact .namedIndividual (hI _ _ _ _ hi)

private theorem axiomItemG_mono {I1 I2 : IRIRel} {A1 A2 : AnnotsRel}
    (hI : ∀ pm ts rem i, I1 pm ts rem i → I2 pm ts rem i)
    (hA : ∀ docId pm ts rem, A1 docId pm ts rem → A2 docId pm ts rem)
    {docId pm ts rem it} (h : AxiomItemG I1 A1 docId pm ts rem it) :
    AxiomItemG I2 A2 docId pm ts rem it := by
  cases h with
  | declaration ha he => exact .declaration (hA _ _ _ _ ha) (entityG_mono hI he)
  | annotAssertion ha hp hs hv =>
    exact .annotAssertion (hA _ _ _ _ ha) (hI _ _ _ _ hp)
      (annotationSubjectG_mono hI hs) (annotationValueG_mono hI hv)
  | subAnnotProp ha h1 h2 => exact .subAnnotProp (hA _ _ _ _ ha) (hI _ _ _ _ h1) (hI _ _ _ _ h2)
  | annotDomain ha h1 h2 => exact .annotDomain (hA _ _ _ _ ha) (hI _ _ _ _ h1) (hI _ _ _ _ h2)
  | annotRange ha h1 h2 => exact .annotRange (hA _ _ _ _ ha) (hI _ _ _ _ h1) (hI _ _ _ _ h2)
  | subClassOf ha h1 h2 =>
    exact .subClassOf (hA _ _ _ _ ha) (classExprG_mono hI h1) (classExprG_mono hI h2)
  | equivalentClasses ha h1 h2 hm =>
    exact .equivalentClasses (hA _ _ _ _ ha) (classExprG_mono hI h1) (classExprG_mono hI h2)
      (manyP_mono (fun _ _ _ => classExprG_mono hI) hm)
  | disjointClasses ha h1 h2 hm =>
    exact .disjointClasses (hA _ _ _ _ ha) (classExprG_mono hI h1) (classExprG_mono hI h2)
      (manyP_mono (fun _ _ _ => classExprG_mono hI) hm)
  | disjointUnion ha hh h1 h2 hm =>
    exact .disjointUnion (hA _ _ _ _ ha) (hI _ _ _ _ hh)
      (classExprG_mono hI h1) (classExprG_mono hI h2)
      (manyP_mono (fun _ _ _ => classExprG_mono hI) hm)
  | subObjectProperty ha h1 h2 =>
    exact .subObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI h1) (objPropG_mono hI h2)
  | subObjectPropertyChain ha h1 h2 hm hs =>
    exact .subObjectPropertyChain (hA _ _ _ _ ha) (objPropG_mono hI h1) (objPropG_mono hI h2)
      (manyP_mono (fun _ _ _ => objPropG_mono hI) hm) (objPropG_mono hI hs)
  | equivalentObjectProperties ha h1 h2 hm =>
    exact .equivalentObjectProperties (hA _ _ _ _ ha) (objPropG_mono hI h1) (objPropG_mono hI h2)
      (manyP_mono (fun _ _ _ => objPropG_mono hI) hm)
  | disjointObjectProperties ha h1 h2 hm =>
    exact .disjointObjectProperties (hA _ _ _ _ ha) (objPropG_mono hI h1) (objPropG_mono hI h2)
      (manyP_mono (fun _ _ _ => objPropG_mono hI) hm)
  | inverseObjectProperties ha h1 h2 =>
    exact .inverseObjectProperties (hA _ _ _ _ ha) (objPropG_mono hI h1) (objPropG_mono hI h2)
  | objectPropertyDomain ha hr hc =>
    exact .objectPropertyDomain (hA _ _ _ _ ha) (objPropG_mono hI hr) (classExprG_mono hI hc)
  | objectPropertyRange ha hr hc =>
    exact .objectPropertyRange (hA _ _ _ _ ha) (objPropG_mono hI hr) (classExprG_mono hI hc)
  | functionalObjectProperty ha hr =>
    exact .functionalObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | inverseFunctionalObjectProperty ha hr =>
    exact .inverseFunctionalObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | reflexiveObjectProperty ha hr =>
    exact .reflexiveObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | irreflexiveObjectProperty ha hr =>
    exact .irreflexiveObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | symmetricObjectProperty ha hr =>
    exact .symmetricObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | asymmetricObjectProperty ha hr =>
    exact .asymmetricObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | transitiveObjectProperty ha hr =>
    exact .transitiveObjectProperty (hA _ _ _ _ ha) (objPropG_mono hI hr)
  | subDataProperty ha h1 h2 =>
    exact .subDataProperty (hA _ _ _ _ ha) (hI _ _ _ _ h1) (hI _ _ _ _ h2)
  | equivalentDataProperties ha h1 h2 hm =>
    exact .equivalentDataProperties (hA _ _ _ _ ha) (hI _ _ _ _ h1) (hI _ _ _ _ h2)
      (manyP_mono (fun _ _ _ => hI _ _ _ _) hm)
  | disjointDataProperties ha h1 h2 hm =>
    exact .disjointDataProperties (hA _ _ _ _ ha) (hI _ _ _ _ h1) (hI _ _ _ _ h2)
      (manyP_mono (fun _ _ _ => hI _ _ _ _) hm)
  | dataPropertyDomain ha hp hc =>
    exact .dataPropertyDomain (hA _ _ _ _ ha) (hI _ _ _ _ hp) (classExprG_mono hI hc)
  | dataPropertyRange ha hp hd =>
    exact .dataPropertyRange (hA _ _ _ _ ha) (hI _ _ _ _ hp) (dataRangeG_mono hI hd)
  | functionalDataProperty ha hp =>
    exact .functionalDataProperty (hA _ _ _ _ ha) (hI _ _ _ _ hp)
  | datatypeDefinition ha ht hd =>
    exact .datatypeDefinition (hA _ _ _ _ ha) (hI _ _ _ _ ht) (dataRangeG_mono hI hd)
  | hasKey ha hc hos hds =>
    exact .hasKey (hA _ _ _ _ ha) (classExprG_mono hI hc)
      (manyP_mono (fun _ _ _ => objPropG_mono hI) hos)
      (manyP_mono (fun _ _ _ => hI _ _ _ _) hds)
  | sameIndividual ha h1 h2 hm =>
    exact .sameIndividual (hA _ _ _ _ ha) (individualG_mono hI h1) (individualG_mono hI h2)
      (manyP_mono (fun _ _ _ => individualG_mono hI) hm)
  | differentIndividuals ha h1 h2 hm =>
    exact .differentIndividuals (hA _ _ _ _ ha) (individualG_mono hI h1)
      (individualG_mono hI h2) (manyP_mono (fun _ _ _ => individualG_mono hI) hm)
  | classAssertion ha hc hi =>
    exact .classAssertion (hA _ _ _ _ ha) (classExprG_mono hI hc) (individualG_mono hI hi)
  | objectAssertion ha hr h1 h2 =>
    exact .objectAssertion (hA _ _ _ _ ha) (objPropG_mono hI hr)
      (individualG_mono hI h1) (individualG_mono hI h2)
  | negativeObjectAssertion ha hr h1 h2 =>
    exact .negativeObjectAssertion (hA _ _ _ _ ha) (objPropG_mono hI hr)
      (individualG_mono hI h1) (individualG_mono hI h2)
  | dataAssertion ha hp hi hl =>
    exact .dataAssertion (hA _ _ _ _ ha) (hI _ _ _ _ hp)
      (individualG_mono hI hi) (literalG_mono hI hl)
  | negativeDataAssertion ha hp hi hl =>
    exact .negativeDataAssertion (hA _ _ _ _ ha) (hI _ _ _ _ hp)
      (individualG_mono hI hi) (literalG_mono hI hl)
  | dlSafeRule hr => exact .dlSafeRule (swrlRuleG_mono hI hA hr)

/-! #### Annotations, Prefixes, Headers, and Document Subsumption -/

private theorem iriP_balanced {pm ts ts1 rem i}
    (hi : IRIP pm ts ts1 i) (hb : BalancedR ts1 rem) : BalancedR ts rem := by
  cases hi with
  | full => exact .atom (by simp) (by simp) hb
  | «abbrev» _ _ => exact .atom (by simp) (by simp) hb

private theorem literalP_balanced {pm ts ts1 rem l}
    (hl : LiteralP pm ts ts1 l) (hb : BalancedR ts1 rem) : BalancedR ts rem := by
  cases hl with
  | typedLit hi =>
    exact .atom (by simp) (by simp)
      (.atom (by simp) (by simp) (iriP_balanced hi hb))
  | langLit =>
    exact .atom (by simp) (by simp) (.atom (by simp) (by simp) hb)
  | plainLit _ _ =>
    exact .atom (by simp) (by simp) hb

private theorem annotationValueP_balanced {docId pm ts ts1 rem v}
    (hv : AnnotationValueP docId pm ts ts1 v) (hb : BalancedR ts1 rem) : BalancedR ts rem := by
  cases hv with
  | anon => exact .atom (by simp) (by simp) hb
  | iri hi => exact iriP_balanced hi hb
  | lit hl => exact literalP_balanced hl hb

private theorem annotationsP_imp_annotationsR {docId pm ts rem}
    (h : AnnotationsP docId pm ts rem) : AnnotationsR ts rem :=
  AnnotationsP.rec
    (motive_1 := fun ts rem _ => AnnotationR ts rem)
    (motive_2 := fun ts rem _ => AnnotationsR ts rem)
    (fun ha hi hv _ =>
      AnnotationR.mk (annotationsP_balanced ha
        (iriP_balanced hi (annotationValueP_balanced hv (.nil rfl)))))
    (fun hne => .nil hne)
    (fun _ _ iha ihs => .cons iha ihs)
    h
where
  annotationsP_balanced {ts1 rem1 rem2} (h : AnnotationsP docId pm ts1 rem1)
      (hb : BalancedR rem1 rem2) : BalancedR ts1 rem2 :=
    AnnotationsP.rec
      (motive_1 := fun ts rem _ => AnnotationR ts rem)
      (motive_2 := fun ts rem _ => ∀ rem', BalancedR rem rem' → BalancedR ts rem')
      (fun _ hi hv iha =>
        AnnotationR.mk (iha _ (iriP_balanced hi (annotationValueP_balanced hv (.nil rfl)))))
      (fun _ _ hb => hb)
      (fun _ _ iha ihs rem' hb => by
        cases iha with
        | mk hbal => exact .atom (by simp) (by simp) (.paren hbal (ihs rem' hb)))
      h rem2 hb

private theorem prefixDeclsP_imp_prefixDeclsR {pm ts rem pm'}
    (h : PrefixDeclsP pm ts rem pm') : PrefixDeclsR pm ts rem pm' := by
  induction h with
  | nil hne => exact .nil hne
  | cons _ hlu _ ih => exact .cons (Or.inl hlu) ih

private theorem not_prefixName_of_doc_tail {docId pm ts2 ts3 ts4 imps items}
    (hi : ManyP (ImportP pm) (fun t => t.head? ≠ some (.keyword "Import")) ts2 ts3 imps)
    (ha : AnnotationsP docId pm ts3 ts4)
    (hx : ManyP (AxiomItemP docId pm) (fun t => t.head? = some .rparen) ts4 [.rparen] items) :
    ∀ pfx, ts2.head? ≠ some (.prefixName pfx) := by
  intro pfx
  cases hi with
  | cons hp _ => cases hp; simp
  | nil _ =>
    cases ha with
    | cons han _ => cases han; simp
    | nil _ =>
      cases hx with
      | nil hr => rw [hr]; simp
      | cons hax _ =>
        cases hax with
        | dlSafeRule hr => cases hr; simp
        | _ => simp

private theorem optHeaderIRIsP_imp_optHeaderIRIsR {pm ts1 ts2 hdr}
    (h : OptHeaderIRIsP pm ts1 ts2 hdr)
    (hnp : ∀ pfx, ts2.head? ≠ some (.prefixName pfx)) :
    OptHeaderIRIsG IRIR NotIRIStartR pm ts1 ts2 hdr := by
  cases h with
  | none hn => exact .none ⟨hn.1, hn.2, hnp⟩
  | ontOnly hi hn => exact .ontOnly (iriP_imp_iriR hi) ⟨hn.1, hn.2, hnp⟩
  | ontAndVer hi hv => exact .ontAndVer (iriP_imp_iriR hi) (iriP_imp_iriR hv)

private theorem annotationsR_to_bodyItems {docId pm ts3 ts4 rem items}
    (ha : AnnotationsR ts3 ts4)
    (hb : ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts4 rem items) :
    ∃ body, ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts3 rem body ∧
      body.filterMap (fun | .imp i => some i | _ => none) =
        items.filterMap (fun | .imp i => some i | _ => none) ∧
      body.filterMap (fun | .item d => some d | _ => none) =
        items.filterMap (fun | .item d => some d | _ => none) := by
  induction ha with
  | nil _ => exact ⟨items, hb, rfl, rfl⟩
  | cons han _ ih =>
    obtain ⟨body, hmb, himp, hit⟩ := ih hb
    exact ⟨.ontAnnot :: body, .cons (.ontAnnot han) hmb, by simpa using himp, by simpa using hit⟩

private theorem imports_to_bodyItems {docId pm ts2 ts3 rem imps items}
    (hi : ManyP (ImportP pm) (fun t => t.head? ≠ some (.keyword "Import")) ts2 ts3 imps)
    (hb : ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts3 rem items) :
    ∃ body, ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts2 rem body ∧
      body.filterMap (fun | .imp i => some i | _ => none) =
        imps ++ items.filterMap (fun | .imp i => some i | _ => none) ∧
      body.filterMap (fun | .item d => some d | _ => none) =
        items.filterMap (fun | .item d => some d | _ => none) := by
  induction hi with
  | nil _ => exact ⟨items, hb, rfl, rfl⟩
  | cons hp _ ih =>
    obtain ⟨body, hmb, himp, hit⟩ := ih hb
    cases hp with
    | mk hiri =>
      refine ⟨.imp _ :: body, .cons (.imp (.mk (iriP_imp_iriR hiri))) hmb, ?_, ?_⟩
      · simp [himp]
      · simp [hit]

private theorem axiomItems_to_bodyItems {docId pm ts4 rem items}
    (hx : ManyP (AxiomItemP docId pm) (fun t => t.head? = some .rparen) ts4 rem items) :
    ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen)
      ts4 rem (items.map BodyItemR.item) := by
  induction hx with
  | nil hr => exact .nil hr
  | cons hax _ ih =>
    exact .cons
      (.item (axiomItemG_mono (fun _ _ _ _ => iriP_imp_iriR)
        (fun _ _ _ _ => annotationsP_imp_annotationsR) hax))
      ih

private theorem filterMap_imp_map_item (items : List DocItem) :
    (items.map BodyItemR.item).filterMap (fun | .imp i => some i | _ => none) = [] := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem filterMap_item_map_item (items : List DocItem) :
    (items.map BodyItemR.item).filterMap (fun | .item d => some d | _ => none) = items := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- Phrase-structure subsumption: every `DocumentP` derivation is a `DocumentR` derivation
    for the exact same `ParsedDocument`. -/
theorem documentP_imp_documentR {docId : String} {ts : List Terminal} {doc : ParsedDocument}
    (h : DocumentP docId ts doc) : DocumentR docId ts doc := by
  cases h with
  | mk hp hh hi ha hx =>
    rename_i ts1 ts2 ts3 ts4 pm ontIRI verIRI imps items
    have hnp := not_prefixName_of_doc_tail hi ha hx
    have hxb := axiomItems_to_bodyItems hx
    obtain ⟨body1, hb1, himp1, hit1⟩ :=
      annotationsR_to_bodyItems (annotationsP_imp_annotationsR ha) hxb
    obtain ⟨body2, hb2, himp2, hit2⟩ := imports_to_bodyItems hi hb1
    have hdoc : mkParsedDoc pm ontIRI verIRI imps items =
        mkParsedDocR pm ontIRI verIRI body2 := by
      unfold mkParsedDocR; dsimp only
      have h1 : body2.filterMap (fun | .imp i => some i | _ => none) = imps := by
        rw [himp2, himp1, filterMap_imp_map_item, List.append_nil]
      have h2 : body2.filterMap (fun | .item d => some d | _ => none) = items := by
        rw [hit2, hit1, filterMap_item_map_item]
      congr 1
      · exact h1.symm.trans (congrArg (body2.filterMap ·) (funext fun x => by cases x <;> rfl))
      · exact h2.symm.trans (congrArg (body2.filterMap ·) (funext fun x => by cases x <;> rfl))
    rw [hdoc]
    exact .mk (prefixDeclsP_imp_prefixDeclsR hp) (optHeaderIRIsP_imp_optHeaderIRIsR hh hnp) hb2

/-- **Main subsumption theorem**: every strictly W3C-valid document (`Denotes`) is read into
    the exact same `ParsedDocument` by `Reads`. -/
theorem Denotes_imp_Reads {docId : String} {s : String} {doc : ParsedDocument}
    (h : Denotes docId s doc) : Reads docId s doc := by
  obtain ⟨ts, ht, hd⟩ := h
  exact ⟨ts, tokenizes_imp_tokenizesR ht, documentP_imp_documentR hd⟩

/-! ### 5. Positive Tests for Extensions E1–E4 and Negative Tests for `Reads` -/

private def concatStrR : List String → String
  | [] => ""
  | s :: ss => s ++ concatStrR ss

private theorem toList_concatStrR (ss : List String) :
    (concatStrR ss).toList = (ss.map String.toList).flatten := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [concatStrR, String.toList_append, ih]

private theorem greedyR_lparen (rest : List Char) :
    GreedyMatchR ('(' :: rest) (.tok .lparen) ['('] rest :=
  greedyMatch_imp_greedyMatchR_special
    ⟨rfl, rfl, fun it' w' rest' heq hm' => by
      cases w' with
      | nil => simp
      | cons c r =>
        injection heq with hc; subst hc
        have hi := matchItem_head_info hm'
        cases it' with
        | tok t =>
          cases t with
          | lparen => rw [hm']; decide
          | _ => simp_all [IsWS, IsAsciiAlpha, IsAsciiDigit, IsPNCharsBase]
        | _ => simp_all [IsWS]⟩
    (fun _ _ hw => by
      injection hw with hc; subst hc
      exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), by decide⟩)))

private theorem greedyR_rparen (rest : List Char) :
    GreedyMatchR (')' :: rest) (.tok .rparen) [')'] rest :=
  greedyMatch_imp_greedyMatchR_special
    ⟨rfl, rfl, fun it' w' rest' heq hm' => by
      cases w' with
      | nil => simp
      | cons c r =>
        injection heq with hc; subst hc
        have hi := matchItem_head_info hm'
        cases it' with
        | tok t =>
          cases t with
          | rparen => rw [hm']; decide
          | _ => simp_all [IsWS, IsAsciiAlpha, IsAsciiDigit, IsPNCharsBase]
        | _ => simp_all [IsWS]⟩
    (fun _ _ hw => by
      injection hw with hc; subst hc
      exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩)))

private theorem greedyR_eq (rest : List Char) :
    GreedyMatchR ('=' :: rest) (.tok .eq) ['='] rest :=
  greedyMatch_imp_greedyMatchR_special
    ⟨rfl, rfl, fun it' w' rest' heq hm' => by
      cases w' with
      | nil => simp
      | cons c r =>
        injection heq with hc; subst hc
        have hi := matchItem_head_info hm'
        cases it' with
        | tok t =>
          cases t with
          | eq => rw [hm']; decide
          | _ => simp_all [IsWS, IsAsciiAlpha, IsAsciiDigit, IsPNCharsBase]
        | _ => simp_all [IsWS]⟩
    (fun _ _ hw => by
      injection hw with hc; subst hc
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, by decide⟩)))

private theorem greedyR_fullIRI {iri : String} {rest : List Char}
    (hiri : IsAbsoluteIRI iri.toList) :
    GreedyMatchR ('<' :: iri.toList ++ '>' :: rest) (.tok (.fullIRI iri))
      ('<' :: iri.toList ++ ['>']) rest := by
  have h1 : GreedyMatch ('<' :: iri.toList ++ '>' :: rest) (.tok (.fullIRI iri))
      ('<' :: iri.toList ++ ['>']) rest := by
    refine ⟨by simp [List.append_assoc], ⟨rfl, hiri⟩, ?_⟩
    intro it' w' rest' heq hm'
    cases w' with
    | nil => simp
    | cons c r =>
      have heq0 := heq
      injection heq with hc _; subst hc
      have hi := matchItem_head_info hm'
      cases it' with
      | tok t =>
        cases t with
        | fullIRI iri2 =>
          rcases hm' with ⟨hw2, hiri2⟩
          have heq2 : '<' :: iri.toList ++ '>' :: rest = '<' :: iri2.toList ++ '>' :: rest' := by
            rw [hw2] at heq0; simpa [List.append_assoc] using heq0
          have heq' : iri.toList ++ '>' :: rest = iri2.toList ++ '>' :: rest' := by
            injection heq2
          have hlt : ∀ {a b r1 r2 : List Char},
              a ++ '>' :: r1 = b ++ '>' :: r2 →
              (∀ c ∈ a, c ≠ '>') → (∀ c ∈ b, c ≠ '>') → a = b := by
            intro a; induction a with
            | nil =>
              intro b r1 r2 h _ hb
              cases b with
              | nil => rfl
              | cons x xs => injection h with hx; exact (hb x (by simp) hx.symm).elim
            | cons x xs ih =>
              intro b r1 r2 h ha hb
              cases b with
              | nil => injection h with hx; exact (ha x (by simp) hx).elim
              | cons y ys =>
                injection h with hxy htl
                subst hxy
                exact congrArg (x :: ·) (ih htl (fun c hc => ha c (by simp [hc]))
                  (fun c hc => hb c (by simp [hc])))
          have hng : ∀ {s : List Char}, IsAbsoluteIRI s → ∀ c ∈ s, c ≠ '>' := by
            intro s hs c hc
            rcases hs with ⟨c0, sr, tl, rfl, ha0, hsr, htl⟩
            simp only [List.mem_cons, List.mem_append] at hc
            rcases hc with (rfl | h1) | rfl | h2
            · exact alpha_ne ha0 '>' (by decide) (by decide)
            · rcases hsr c h1 with (ha | hd) | rfl | rfl | rfl
              · exact alpha_ne ha '>' (by decide) (by decide)
              · exact digit_ne hd '>' (by decide)
              · decide
              · decide
              · decide
            · decide
            · exact (htl c h2).2.2.2.1
          have := hlt heq' (hng hiri) (hng hiri2)
          rw [hw2, this]; exact Nat.le_refl _
        | _ => simp_all [IsWS, IsAsciiAlpha, IsAsciiDigit, IsPNCharsBase]
      | _ => simp_all [IsWS]
  exact greedyMatch_imp_greedyMatchR_special h1 (fun _ _ hw => by
    injection hw with hc; subst hc
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩)))

private theorem greedyR_sp1 {rest : List Char}
    (hnext : rest = [] ∨ ∃ c r, rest = c :: r ∧ ¬ IsWS c) :
    GreedyMatchR (' ' :: rest) .ws [' '] rest :=
  greedyMatch_imp_greedyMatchR_special
    ⟨rfl, ⟨by simp, by intro c hc; simp at hc; subst hc; exact Or.inl rfl⟩,
      fun it' w' rest' heq hm' => by
        cases w' with
        | nil => simp
        | cons c r =>
          injection heq with hc htl; subst hc
          have hi := matchItem_head_info hm'
          cases it' with
          | ws =>
            rcases hm' with ⟨_, hws⟩
            cases r with
            | nil => decide
            | cons c2 r2 =>
              rcases hnext with rfl | ⟨c', _, rfl, hnws⟩
              · cases htl
              · injection htl with hc2' _
                exact (hnws (hws c' (by rw [← hc2']; simp))).elim
          | comment => simp_all [IsWS]
          | tok t => cases t <;> simp_all [IsWS, IsAsciiAlpha, IsAsciiDigit, IsPNCharsBase]⟩
    (fun _ _ hw => by injection hw with hc; subst hc; exact Or.inl (Or.inl rfl))

private theorem greedyR_of_delim_or_ws_boundary {it : LexItem} {w rest : List Char}
    (hm : MatchItemR it w)
    (hns : ∀ c0 r, w = c0 :: r → ¬ IsWS c0 ∧ c0 ≠ '#' ∧ ¬ IsDelimiter c0 ∧ c0 ≠ '"')
    (hbd : rest = [] ∨ ∃ c r, rest = c :: r ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#')) :
    GreedyMatchR (w ++ rest) it w rest := by
  refine ⟨rfl, hm, ?_⟩
  intro it' w' rest' heq hm'
  cases w with
  | nil => exact (matchItemR_nonempty hm rfl).elim
  | cons c0 r =>
    cases w' with
    | nil => simp
    | cons c0' r' =>
      have hc : c0 = c0' := by injection heq
      subst hc
      rcases hbd with rfl | ⟨c, r0, rfl, hcs⟩
      · have hlen := congrArg List.length heq
        simp only [List.append_nil, List.length_append, List.length_cons] at hlen ⊢
        omega
      · by_cases hle : (c0 :: r').length ≤ (c0 :: r).length
        · exact hle
        · have hlt : (c0 :: r).length < (c0 :: r').length := Nat.lt_of_not_ge hle
          have hmem : c ∈ c0 :: r' := mem_of_append_longer heq hlt
          have hns' := not_sep_of_nonSpecial_matchItemR hm' rfl (hns c0 r rfl) c hmem
          rcases hcs with hd | hw' | hh
          · exact (hns'.2.1 hd).elim
          · exact (hns'.1 hw').elim
          · exact (hns'.2.2 hh).elim

private theorem not_special_of_alpha {c : Char} (ha : IsAsciiAlpha c) :
    ¬ IsWS c ∧ c ≠ '#' ∧ ¬ IsDelimiter c ∧ c ≠ '"' := by
  exact ⟨fun h => isWS_not_alpha h ha, alpha_ne ha '#' (by decide) (by decide),
    alpha_not_delim ha, alpha_ne ha '"' (by decide) (by decide)⟩

private theorem not_special_of_colon :
    ¬ IsWS ':' ∧ ':' ≠ '#' ∧ ¬ IsDelimiter ':' ∧ ':' ≠ '"' := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · rintro (h | h | h | h) <;> cases h
  · rintro (h | h | h | h | h | h | h) <;> cases h

private theorem not_special_of_under :
    ¬ IsWS '_' ∧ '_' ≠ '#' ∧ ¬ IsDelimiter '_' ∧ '_' ≠ '"' := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · rintro (h | h | h | h) <;> cases h
  · rintro (h | h | h | h | h | h | h) <;> cases h

private theorem not_special_of_digit {c : Char} (hd : IsAsciiDigit c) :
    ¬ IsWS c ∧ c ≠ '#' ∧ ¬ IsDelimiter c ∧ c ≠ '"' := by
  exact ⟨fun h => isWS_not_digit h hd, digit_ne hd '#' (by decide),
    digit_not_delim hd, digit_ne hd '"' (by decide)⟩

private theorem greedyR_keyword {k : String} {rest : List Char}
    (hk : k ∈ allKeywords)
    (hbd : rest = [] ∨ ∃ c r, rest = c :: r ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#')) :
    GreedyMatchR (k.toList ++ rest) (.tok (.keyword k)) k.toList rest :=
  greedyR_of_delim_or_ws_boundary ⟨hk, rfl⟩ (fun c0 _ hw =>
    not_special_of_alpha ((mem_allKeywords_props hk).2 c0 (by rw [hw]; simp))) hbd

private theorem greedyR_prefixName {pfx : String} {rest : List Char}
    (hpfx : pfx = "" ∨ IsPNPrefix pfx.toList)
    (hbd : rest = [] ∨ ∃ c r, rest = c :: r ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#')) :
    GreedyMatchR (pfx.toList ++ ':' :: rest) (.tok (.prefixName pfx))
      (pfx.toList ++ [':']) rest := by
  have heq : (pfx.toList ++ [':']) ++ rest = pfx.toList ++ ':' :: rest := by
    simp [List.append_assoc]
  rw [← heq]
  exact greedyR_of_delim_or_ws_boundary ⟨rfl, hpfx⟩ (fun c0 _ hw => by
    rcases hpfx with rfl | hp
    · simp at hw; obtain ⟨rfl, _⟩ := hw; exact not_special_of_colon
    · obtain ⟨c1, _, hp', hb⟩ := isPNPrefix_head hp
      rw [hp'] at hw; simp at hw; obtain ⟨rfl, _⟩ := hw
      exact ⟨fun h => isPNCharsBase_not_ws hb h,
        pnBase_ne hb '#' (by decide) (by decide) (by decide),
        pnBase_not_delim hb,
        pnBase_ne hb '"' (by decide) (by decide) (by decide)⟩) hbd

private theorem greedyR_abbrevIRI {pfx loc : String} {rest : List Char}
    (hpfx : pfx = "" ∨ IsPNPrefix pfx.toList)
    (hne : loc ≠ "") (hloc : ∀ c ∈ loc.toList, IsE2LocalChar c)
    (hbd : rest = [] ∨ ∃ c r, rest = c :: r ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#')) :
    GreedyMatchR (pfx.toList ++ ':' :: loc.toList ++ rest) (.tok (.abbrevIRI pfx loc))
      (pfx.toList ++ ':' :: loc.toList) rest :=
  greedyR_of_delim_or_ws_boundary ⟨rfl, hpfx, hne, hloc⟩ (fun c0 _ hw => by
    rcases hpfx with rfl | hp
    · simp at hw; obtain ⟨rfl, _⟩ := hw; exact not_special_of_colon
    · obtain ⟨c1, _, hp', hb⟩ := isPNPrefix_head hp
      rw [hp'] at hw; simp at hw; obtain ⟨rfl, _⟩ := hw
      exact ⟨fun h => isPNCharsBase_not_ws hb h,
        pnBase_ne hb '#' (by decide) (by decide) (by decide),
        pnBase_not_delim hb,
        pnBase_ne hb '"' (by decide) (by decide) (by decide)⟩) hbd

private theorem greedyR_nodeID {lid : String} {rest : List Char}
    (hne : lid ≠ "") (hlid : ∀ c ∈ lid.toList, IsE2LocalChar c)
    (hbd : rest = [] ∨ ∃ c r, rest = c :: r ∧ (IsDelimiter c ∨ IsWS c ∨ c = '#')) :
    GreedyMatchR ('_' :: ':' :: lid.toList ++ rest) (.tok (.nodeID lid))
      ('_' :: ':' :: lid.toList) rest :=
  greedyR_of_delim_or_ws_boundary ⟨rfl, hne, hlid⟩ (fun _ _ hw => by
    injection hw with hc; subst hc; exact not_special_of_under) hbd

private theorem isE2LocalChar_of_ascii {c : Char}
    (h : 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E ∧
      c ≠ '=' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '@' ∧ c ≠ '^' ∧
      c ≠ '"' ∧ c ≠ '#') : IsE2LocalChar c := by
  refine ⟨by right; right; right; left; omega, ?_, ?_, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp_all [Char.toNat]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h.2.2.1 rfl
    · exact h.2.2.2.1 rfl
    · exact h.2.2.2.2.1 rfl
    · exact h.2.2.2.2.2.1 rfl
    · exact h.2.2.2.2.2.2.1 rfl
    · exact h.2.2.2.2.2.2.2.1 rfl
    · exact h.2.2.2.2.2.2.2.2.1 rfl

private theorem isE2LocalChar_of_all {s : String}
    (h : s.toList.all (fun c =>
      decide (0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E ∧
        c ≠ '=' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '@' ∧ c ≠ '^' ∧
        c ≠ '"' ∧ c ≠ '#')) = true) :
    ∀ c ∈ s.toList, IsE2LocalChar c := by
  intro c hc
  exact isE2LocalChar_of_ascii (of_decide_eq_true (List.all_eq_true.mp h c hc))

/-- **Positive test for Extension E1**: repeating the standard prefix `owl:` and a user
    prefix `ex:` with the **same** IRI is accepted by `Reads`. -/
theorem pos_reads_e1_repeat_prefix :
    let pm : PrefixMap :=
      ("ex", "http://e.org/#") :: ("ex", "http://e.org/#") ::
      ("owl", "http://www.w3.org/2002/07/owl#") :: standardPrefixes
    Reads "doc:0"
      ("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)" ++
       "Prefix(ex:=<http://e.org/#>)" ++
       "Prefix(ex:=<http://e.org/#>)Ontology()")
      { prefixes := pm, ontology := [] } := by
  intro pm
  have hOwl : IsAbsoluteIRI "http://www.w3.org/2002/07/owl#".toList :=
    isAbsoluteIRI_http "//www.w3.org/2002/07/owl#".toList (isIRIChar_of_all (by decide))
  have hEx : IsAbsoluteIRI "http://e.org/#".toList :=
    isAbsoluteIRI_http "//e.org/#".toList (isIRIChar_of_all (by decide))
  refine ⟨[
    .keyword "Prefix", .lparen, .prefixName "owl", .eq,
      .fullIRI "http://www.w3.org/2002/07/owl#", .rparen,
    .keyword "Prefix", .lparen, .prefixName "ex", .eq, .fullIRI "http://e.org/#", .rparen,
    .keyword "Prefix", .lparen, .prefixName "ex", .eq, .fullIRI "http://e.org/#", .rparen,
    .keyword "Ontology", .lparen, .rparen], ?_, ?_⟩
  · have hstr :
        ("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)" ++
         "Prefix(ex:=<http://e.org/#>)" ++
         "Prefix(ex:=<http://e.org/#>)Ontology()") =
        concatStrR ["Prefix", "(", "owl" ++ ":", "=",
          "<" ++ "http://www.w3.org/2002/07/owl#" ++ ">", ")",
          "Prefix", "(", "ex" ++ ":", "=", "<" ++ "http://e.org/#" ++ ">", ")",
          "Prefix", "(", "ex" ++ ":", "=", "<" ++ "http://e.org/#" ++ ">", ")",
          "Ontology", "(", ")"] := by decide
    rw [hstr, toList_concatStrR]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      toList_lparen, toList_rparen, toList_eq, toList_wrap_iri, toList_prefix_tok,
      List.cons_append, List.nil_append]
    refine .emitNoSep (greedyR_keyword (k := "Prefix") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_prefixName (pfx := "owl")
        (Or.inr (isPNPrefix_of_ascii (by decide)))
        (Or.inr ⟨'=', _, rfl, Or.inl (Or.inl rfl)⟩))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine .emitNoSep (greedyR_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hOwl)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Prefix") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_prefixName (pfx := "ex")
        (Or.inr (isPNPrefix_of_ascii (by decide)))
        (Or.inr ⟨'=', _, rfl, Or.inl (Or.inl rfl)⟩))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine .emitNoSep (greedyR_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hEx)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Prefix") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_prefixName (pfx := "ex")
        (Or.inr (isPNPrefix_of_ascii (by decide)))
        (Or.inr ⟨'=', _, rfl, Or.inl (Or.inl rfl)⟩))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine .emitNoSep (greedyR_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hEx)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Ontology") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) .nil
  · refine DocumentR.mk
      (.cons (Or.inr rfl) (.cons (Or.inl rfl) (.cons (Or.inr rfl) (.nil (by simp)))))
      (.none ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩)
      (.nil rfl)

/-- **Positive test for Extension E2**: empty local name (`:`), local name ending in `.`
    and containing `:`, `%`, `/`, and extended blank node label `_:b.1/2`. -/
theorem pos_reads_e2_extended_local_names :
    let pm : PrefixMap := ("", "http://e.org/") :: standardPrefixes
    Reads "doc:0"
      ("Prefix(:=<http://e.org/>)Ontology(" ++
       "ClassAssertion(: _:b.1/2)" ++
       "SubClassOf(:a:b%20/c. :))")
      { prefixes := pm
        ontology :=
          [ .classAssertion (.named "http://e.org/") (.anonymous "doc:0" "b.1/2"),
            .subClassOf (.named "http://e.org/a:b%20/c.") (.named "http://e.org/") ] } := by
  intro pm
  have hBase : IsAbsoluteIRI "http://e.org/".toList :=
    isAbsoluteIRI_http "//e.org/".toList (isIRIChar_of_all (by decide))
  refine ⟨[
    .keyword "Prefix", .lparen, .prefixName "", .eq, .fullIRI "http://e.org/", .rparen,
    .keyword "Ontology", .lparen,
    .keyword "ClassAssertion", .lparen, .prefixName "", .nodeID "b.1/2", .rparen,
    .keyword "SubClassOf", .lparen, .abbrevIRI "" "a:b%20/c.", .prefixName "", .rparen,
    .rparen], ?_, ?_⟩
  · have hstr :
        ("Prefix(:=<http://e.org/>)Ontology(" ++
         "ClassAssertion(: _:b.1/2)" ++
         "SubClassOf(:a:b%20/c. :))") =
        concatStrR ["Prefix", "(", "" ++ ":", "=", "<" ++ "http://e.org/" ++ ">", ")",
          "Ontology", "(",
          "ClassAssertion", "(", "" ++ ":", " ", "_:" ++ "b.1/2", ")",
          "SubClassOf", "(", "" ++ ":" ++ "a:b%20/c.", " ", "" ++ ":", ")", ")"] := by decide
    have hbn : ("_:" ++ "b.1/2").toList = '_' :: ':' :: "b.1/2".toList := by decide
    rw [hstr, toList_concatStrR]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      toList_lparen, toList_rparen, toList_eq, toList_sp, toList_wrap_iri, toList_prefix_tok,
      toList_abbrev_tok, hbn, List.cons_append, List.nil_append]
    refine .emitNoSep (greedyR_keyword (k := "Prefix") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_prefixName (pfx := "") (Or.inl rfl)
        (Or.inr ⟨'=', _, rfl, Or.inl (Or.inl rfl)⟩))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine .emitNoSep (greedyR_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hBase)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Ontology") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "ClassAssertion") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitWithSep (greedyR_prefixName (pfx := "") (Or.inl rfl)
        (Or.inr ⟨' ', _, rfl, Or.inr (Or.inl (Or.inl rfl))⟩))
      (by rintro ⟨c, hl, hd⟩; simp at hl; subst hl; rcases hd with h|h|h|h|h|h|h <;> cases h)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh; rcases hd with h|h|h|h|h|h|h <;> cases h)
      (Or.inl rfl) (greedyR_sp1 (Or.inr ⟨'_', _, rfl,
        not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)⟩)) ?_
    refine .emitNoSep (greedyR_nodeID (lid := "b.1/2") (by decide)
        (isE2LocalChar_of_all (by decide))
        (Or.inr ⟨')', _, rfl, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "SubClassOf") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitWithSep (greedyR_abbrevIRI (pfx := "") (loc := "a:b%20/c.") (Or.inl rfl)
        (by decide) (isE2LocalChar_of_all (by decide))
        (Or.inr ⟨' ', _, rfl, Or.inr (Or.inl (Or.inl rfl))⟩))
      (by rintro ⟨c, hl, hd⟩
          have hmem : c ∈ ':' :: "a:b%20/c.".toList := List.mem_of_getLast? hl
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · rcases hd with h|h|h|h|h|h|h <;> cases h
          · exact (isE2LocalChar_of_all (s := "a:b%20/c.") (by decide) c hmem').2.2.1 hd)
      (by simp)
      (by rintro ⟨c, hh, hd⟩; simp at hh; subst hh; rcases hd with h|h|h|h|h|h|h <;> cases h)
      (Or.inl rfl) (greedyR_sp1 (Or.inr ⟨':', _, rfl,
        not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)⟩)) ?_
    refine .emitNoSep (greedyR_prefixName (pfx := "") (Or.inl rfl)
        (Or.inr ⟨')', _, rfl, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) .nil
  · have hlu : List.lookup "" pm = some "http://e.org/" := rfl
    have heq : "http://e.org/" ++ "a:b%20/c." = "http://e.org/a:b%20/c." := rfl
    have hd : DocumentR "doc:0"
        [.keyword "Prefix", .lparen, .prefixName "", .eq, .fullIRI "http://e.org/", .rparen,
         .keyword "Ontology", .lparen,
         .keyword "ClassAssertion", .lparen, .prefixName "", .nodeID "b.1/2", .rparen,
         .keyword "SubClassOf", .lparen, .abbrevIRI "" "a:b%20/c.", .prefixName "", .rparen,
         .rparen]
        (mkParsedDocR pm none none
          [.item (.logical (.classAssertion (.named "http://e.org/") (.anonymous "doc:0" "b.1/2"))),
           .item (.logical (.subClassOf (.named ("http://e.org/" ++ "a:b%20/c."))
             (.named "http://e.org/")))]) :=
      DocumentR.mk
        (.cons (Or.inl rfl) (.nil (by simp)))
        (.none ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩)
        (.cons (.item (.classAssertion (.nil (by simp)) (.named (.emptyLocal hlu)) .anon))
          (.cons (.item (.subClassOf (.nil (by simp))
              (.named (.abbrev hlu)) (.named (.emptyLocal hlu))))
            (.nil rfl)))
    simpa [mkParsedDocR, mkParsedDoc, partitionItems, heq] using hd

/-- **Positive test for Extension E3**: `Annotation()` with empty / arbitrary balanced body
    is accepted and discarded by `Reads`. -/
theorem pos_reads_e3_balanced_annotation :
    Reads "doc:0" "Ontology(Annotation()Annotation((1)))"
      { prefixes := standardPrefixes, ontology := [] } := by
  refine ⟨[
    .keyword "Ontology", .lparen,
    .keyword "Annotation", .lparen, .rparen,
    .keyword "Annotation", .lparen, .lparen, .nat 1, .rparen, .rparen,
    .rparen], ?_, ?_⟩
  · have hstr : "Ontology(Annotation()Annotation((1)))" =
        concatStrR ["Ontology", "(", "Annotation", "(", ")",
          "Annotation", "(", "(", "1", ")", ")", ")"] := by decide
    have h1 : "1".toList = ['1'] := by decide
    rw [hstr, toList_concatStrR]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      toList_lparen, toList_rparen, h1, List.cons_append, List.nil_append]
    refine .emitNoSep (greedyR_keyword (k := "Ontology") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Annotation") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Annotation") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_of_delim_or_ws_boundary (it := .tok (.nat 1)) (w := ['1'])
        ⟨⟨by decide, by decide⟩, rfl⟩
        (fun _ _ hw => by
          injection hw with hc; subst hc; exact not_special_of_digit ⟨by decide, by decide⟩)
        (Or.inr ⟨')', _, rfl, Or.inl (Or.inr (Or.inr (Or.inl rfl)))⟩))
      (Or.inr (Or.inr ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩)) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) .nil
  · refine DocumentR.mk (.nil (by simp))
      (.none ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩)
      (.cons (.ontAnnot (.mk (.nil rfl)))
        (.cons (.ontAnnot (.mk (.paren (.atom (by decide) (by decide) (.nil rfl)) (.nil rfl))))
          (.nil rfl)))

/-- **Positive test for Extension E4**: `Import(...)` and `Annotation(...)` standing after
    an axiom inside `Ontology(...)` are accepted by `Reads`. -/
theorem pos_reads_e4_interleaved_import_and_annotation :
    Reads "doc:0"
      "Ontology(Declaration(Class(<urn:a>))Import(<urn:b>)Annotation())"
      { prefixes := standardPrefixes
        imports := ["urn:b"]
        declarations := [⟨.cls, "urn:a"⟩]
        ontology := [] } := by
  have hA : IsAbsoluteIRI "urn:a".toList :=
    isAbsoluteIRI_urn "a".toList (isIRIChar_of_all (by decide))
  have hB : IsAbsoluteIRI "urn:b".toList :=
    isAbsoluteIRI_urn "b".toList (isIRIChar_of_all (by decide))
  refine ⟨[
    .keyword "Ontology", .lparen,
    .keyword "Declaration", .lparen, .keyword "Class", .lparen, .fullIRI "urn:a", .rparen, .rparen,
    .keyword "Import", .lparen, .fullIRI "urn:b", .rparen,
    .keyword "Annotation", .lparen, .rparen,
    .rparen], ?_, ?_⟩
  · have hstr : "Ontology(Declaration(Class(<urn:a>))Import(<urn:b>)Annotation())" =
        concatStrR ["Ontology", "(",
          "Declaration", "(", "Class", "(", "<" ++ "urn:a" ++ ">", ")", ")",
          "Import", "(", "<" ++ "urn:b" ++ ">", ")",
          "Annotation", "(", ")", ")"] := by decide
    rw [hstr, toList_concatStrR]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      toList_lparen, toList_rparen, toList_wrap_iri, List.cons_append, List.nil_append]
    refine .emitNoSep (greedyR_keyword (k := "Ontology") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Declaration") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Class") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hA)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Import") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hB)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Annotation") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) .nil
  · refine DocumentR.mk (.nil (by simp))
      (.none ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩)
      (.cons (.item (.declaration (.nil (by simp)) (.cls .full)))
        (.cons (.imp (.mk .full))
          (.cons (.ontAnnot (.mk (.nil rfl))) (.nil rfl))))

/-! #### Negative Tests for `Reads` -/

private theorem tokenizesR_step_noSep {cs w rest : List Char} {t : Terminal} {ts : List Terminal}
    (ht : TokenizesR cs ts) (hg : GreedyMatchR cs (.tok t) w rest)
    (hok : EndsWithDelimiter w ∨ rest = [] ∨ StartsWithDelimiter rest) :
    ∃ ts', ts = t :: ts' ∧ TokenizesR rest ts' := by
  cases ht with
  | nil =>
    obtain ⟨heq, hm, _⟩ := hg
    exact (matchItemR_nonempty hm (List.append_eq_nil_iff.mp heq.symm).1).elim
  | skipWS hg' _ | skipComment hg' _ =>
    obtain ⟨hi, _, _⟩ := greedyMatchR_unique hg hg'; cases hi
  | emitNoSep hg' _ ht' =>
    obtain ⟨hi, _, rfl⟩ := greedyMatchR_unique hg hg'
    injection hi with hteq; subst hteq
    exact ⟨_, rfl, ht'⟩
  | emitWithSep hg' hne hnr hns _ _ _ =>
    obtain ⟨_, rfl, rfl⟩ := greedyMatchR_unique hg hg'
    rcases hok with h | h | h
    · exact (hne h).elim
    · exact (hnr h).elim
    · exact (hns h).elim

/-- **Negative test for Extension E1**: redeclaring `owl:` with a *different* IRI is
    rejected by `Reads`. -/
theorem neg_reads_e1_conflicting_prefix :
    ¬ ∃ doc, Reads "doc:0" "Prefix(owl:=<http://evil.org/#>)Ontology()" doc := by
  rintro ⟨doc, ts, htok, hdoc⟩
  have hEvil : IsAbsoluteIRI "http://evil.org/#".toList :=
    isAbsoluteIRI_http "//evil.org/#".toList (isIRIChar_of_all (by decide))
  have htok1 : TokenizesR "Prefix(owl:=<http://evil.org/#>)Ontology()".toList
      [.keyword "Prefix", .lparen, .prefixName "owl", .eq, .fullIRI "http://evil.org/#", .rparen,
       .keyword "Ontology", .lparen, .rparen] := by
    have hstr : "Prefix(owl:=<http://evil.org/#>)Ontology()" =
        concatStrR ["Prefix", "(", "owl" ++ ":", "=", "<" ++ "http://evil.org/#" ++ ">", ")",
          "Ontology", "(", ")"] := by decide
    rw [hstr, toList_concatStrR]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      toList_lparen, toList_rparen, toList_eq, toList_wrap_iri, toList_prefix_tok,
      List.cons_append, List.nil_append]
    refine .emitNoSep (greedyR_keyword (k := "Prefix") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_prefixName (pfx := "owl")
        (Or.inr (isPNPrefix_of_ascii (by decide)))
        (Or.inr ⟨'=', _, rfl, Or.inl (Or.inl rfl)⟩))
      (Or.inr (Or.inr ⟨'=', rfl, Or.inl rfl⟩)) ?_
    refine .emitNoSep (greedyR_eq _) (Or.inl ⟨'=', rfl, Or.inl rfl⟩) ?_
    refine .emitNoSep (greedyR_fullIRI hEvil)
      (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) ?_
    refine .emitNoSep (greedyR_keyword (k := "Ontology") (by decide)
        (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
      (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)) ?_
    refine .emitNoSep (greedyR_lparen _) (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩) ?_
    refine .emitNoSep (greedyR_rparen _) (Or.inl ⟨')', rfl, Or.inr (Or.inr (Or.inl rfl))⟩) .nil
  obtain rfl := tokenizesR_unique htok htok1
  cases hdoc with
  | mk hp _ _ =>
    refine by_eq (P := fun t => PrefixDeclsR standardPrefixes t _ _) hp fun ts' hts hp' => ?_
    cases hp' with
    | nil hne =>
      injection hts with hk _
      injection hk with hk'
      simp at hk'
    | cons hok _ =>
      injection hts with _ h1
      injection h1 with _ h2
      injection h2 with hpfx h3
      injection h3 with _ h4
      injection h4 with hiri _
      injection hpfx with hpfx'; injection hiri with hiri'
      subst hpfx'; subst hiri'
      rcases hok with h | h <;> simp [standardPrefixes] at h

/-- **Negative test for Item D (empty blank node)**: `_:` has no label and is rejected
    by `Reads`. -/
theorem neg_reads_empty_blank_node :
    ¬ ∃ doc, Reads "doc:0" "Ontology(ClassAssertion(<urn:C> _:))" doc := by
  rintro ⟨doc, ts, htok, _⟩
  have hC : IsAbsoluteIRI "urn:C".toList :=
    isAbsoluteIRI_urn "C".toList (isIRIChar_of_all (by decide))
  have hstr : "Ontology(ClassAssertion(<urn:C> _:))" =
      concatStrR ["Ontology", "(", "ClassAssertion", "(",
        "<" ++ "urn:C" ++ ">", " ", "_:", ")", ")"] := by
    decide
  have hbn : "_:".toList = ['_', ':'] := by decide
  rw [hstr, toList_concatStrR] at htok
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    toList_lparen, toList_rparen, toList_sp, toList_wrap_iri, hbn,
    List.cons_append, List.nil_append] at htok
  obtain ⟨_, _, htok⟩ := tokenizesR_step_noSep htok
    (greedyR_keyword (k := "Ontology") (by decide)
      (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  obtain ⟨_, _, htok⟩ := tokenizesR_step_noSep htok (greedyR_lparen _)
    (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  obtain ⟨_, _, htok⟩ := tokenizesR_step_noSep htok
    (greedyR_keyword (k := "ClassAssertion") (by decide)
      (Or.inr ⟨'(', _, rfl, Or.inl (Or.inr (Or.inl rfl))⟩))
    (Or.inr (Or.inr ⟨'(', rfl, Or.inr (Or.inl rfl)⟩))
  obtain ⟨_, _, htok⟩ := tokenizesR_step_noSep htok (greedyR_lparen _)
    (Or.inl ⟨'(', rfl, Or.inr (Or.inl rfl)⟩)
  obtain ⟨ts0, _, htok⟩ := tokenizesR_step_noSep htok (greedyR_fullIRI hC)
    (Or.inl ⟨'>', by simp, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  change TokenizesR (' ' :: ['_', ':', ')', ')']) ts0 at htok
  -- Consume single space
  have htok' : TokenizesR ['_', ':', ')', ')'] ts0 := by
    cases htok with
    | skipWS hg h =>
      obtain ⟨_, _, rfl⟩ := greedyMatchR_unique hg
        (greedyR_sp1 (Or.inr ⟨'_', _, rfl,
          not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)⟩))
      exact h
    | skipComment hg _ | emitNoSep hg _ _ | emitWithSep hg _ _ _ _ _ _ =>
      obtain ⟨hi, _, _⟩ := greedyMatchR_unique hg
        (greedyR_sp1 (Or.inr ⟨'_', _, rfl,
          not_isWS_of_ne (by decide) (by decide) (by decide) (by decide)⟩))
      cases hi
  -- Now ['_', ':', ')', ')'] cannot match any MatchItemR!
  have hno : ∀ it w rest, ['_', ':', ')', ')'] = w ++ rest → ¬ MatchItemR it w := by
    intro it w rest heq hm
    cases w with
    | nil => exact matchItemR_nonempty hm rfl
    | cons c0 r =>
      injection heq with hc htl; subst hc
      cases it with
      | ws =>
        have := hm.2 '_' (by simp)
        rcases this with h | h | h | h <;> cases h
      | comment => rcases hm with ⟨_, hw, _⟩; cases hw
      | tok t =>
        cases t with
        | lparen | rparen | eq | caret2 => cases hm
        | fullIRI _ => rcases hm with ⟨hw, _⟩; cases hw
        | quotedStr _ => rcases hm with ⟨_, hw, _⟩; cases hw
        | langTag _ => rcases hm with ⟨hw, _⟩; cases hw
        | keyword k =>
          rcases hm with ⟨hk, hw⟩
          exact alpha_ne ((mem_allKeywords_props hk).2 '_' (by rw [← hw]; simp))
            '_' (by decide) (by decide) rfl
        | nat n =>
          exact digit_ne (digitsVal_all_digit hm '_' (by simp)) '_' (by decide) rfl
        | prefixName p =>
          rcases hm with ⟨hw, hp⟩
          rcases hp with rfl | hpre
          · cases hw
          · obtain ⟨c1, _, hp', hb⟩ := isPNPrefix_head hpre
            rw [hp'] at hw; injection hw with hc
            exact isPNCharsBase_ne_under hb hc.symm
        | abbrevIRI p l =>
          rcases hm with ⟨hw, hp, _, _⟩
          rcases hp with rfl | hpre
          · cases hw
          · obtain ⟨c1, _, hp', hb⟩ := isPNPrefix_head hpre
            rw [hp'] at hw; injection hw with hc
            exact isPNCharsBase_ne_under hb hc.symm
        | nodeID lid =>
          rcases hm with ⟨hw, hne, hlid⟩
          injection hw with _ hr
          rw [hr] at htl
          cases hl : lid.toList with
          | nil => exact hne (string_toList_inj hl)
          | cons c1 r1 =>
            rw [hl] at htl; injection htl with _ htl'
            injection htl' with hc1
            have := (hlid c1 (by simp [hl])).2.2.1
            exact this (hc1 ▸ Or.inr (Or.inr (Or.inl rfl)))
  cases htok' with
  | skipWS hg _ | skipComment hg _ | emitNoSep hg _ _ | emitWithSep hg _ _ _ _ _ _ =>
    exact hno _ _ _ hg.1 hg.2.1

end Sabrina.OWL2.FunctionalSyntaxSpec
