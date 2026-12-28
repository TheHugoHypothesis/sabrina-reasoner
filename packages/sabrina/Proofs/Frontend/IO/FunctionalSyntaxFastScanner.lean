import Sabrina.Frontend.IO.FunctionalSyntaxFast

/-! Scanner equivalence between `FunctionalSyntaxFast.scanNext` (UTF-8 byte-slice scanner)
    and `FunctionalSyntax.tokenize` (character-list reference tokenizer).

    Covers:
    1. UTF-8 byte-position / character-list slice bridge (`AtSlice`), including non-ASCII UTF-8
       characters and arbitrary valid slice bounds `[pos, len)` (reused by parallel chunk proofs).
    2. Lookup tables (`iriByteTab`, `wordByteTab`, `boundaryByteTab`) and ASCII byte predicates.
    3. Range helpers (`rangeEqLitFast`, `matchKeywordRange` for all 82 keywords, `allDigitsRange`,
       `parseNatRange`, `isPNPrefixRange`, `decodeStr`).
    4. Single-step `scanNext` ↔ `refScanNext` equivalence (whitespace, comments, delimiters,
       `<IRI>`, `"..."` with `\"`/`\\` escapes, `@langtag` E5, E2 words, non-ASCII).
    5. Whole-stream `scanAll` ↔ `tokenizeCharsGo` and `FunctionalSyntax.tokenize`. -/

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.FunctionalSyntaxFast
open Sabrina.OWL2.ByteScan (byteAt rawExtract isAsciiWS)

/-! ### 1. UTF-8 Byte/Character Slice Bridge -/

/-- UTF-8 byte length of a character list. -/
def charsBytes (cs : List Char) : Nat :=
  (String.ofList cs).utf8ByteSize

theorem charsBytes_eq_utf8Encode_size (cs : List Char) :
    charsBytes cs = cs.utf8Encode.size := by
  unfold charsBytes
  rw [← String.size_toByteArray, String.toByteArray_ofList]

@[simp] theorem charsBytes_nil : charsBytes [] = 0 := by
  simp [charsBytes]

theorem charsBytes_append (a b : List Char) :
    charsBytes (a ++ b) = charsBytes a + charsBytes b := by
  rw [charsBytes_eq_utf8Encode_size, charsBytes_eq_utf8Encode_size,
      charsBytes_eq_utf8Encode_size, List.utf8Encode_append, ByteArray.size_append]

theorem charsBytes_singleton (c : Char) :
    charsBytes [c] = c.utf8Size := by
  rw [charsBytes_eq_utf8Encode_size, List.utf8Encode_singleton,
      List.size_toByteArray, String.length_utf8EncodeChar]

@[simp] theorem charsBytes_cons (c : Char) (cs : List Char) :
    charsBytes (c :: cs) = c.utf8Size + charsBytes cs := by
  have h : c :: cs = [c] ++ cs := rfl
  rw [h, charsBytes_append, charsBytes_singleton]

theorem charsBytes_toList (s : String) : charsBytes s.toList = s.utf8ByteSize := by
  simp [charsBytes, String.ofList_toList]

/-- `AtSlice s p len cs` means `cs` is the exact sequence of Unicode characters occupying
    the UTF-8 byte slice `[p, len)` of `s`, with `p` and `len` at valid UTF-8 boundaries. -/
def AtSlice (s : String) (p len : Nat) (cs : List Char) : Prop :=
  ∃ pref suf : List Char,
    s.toList = pref ++ cs ++ suf ∧
    charsBytes pref = p ∧
    charsBytes (pref ++ cs) = len

theorem atSlice_full (s : String) : AtSlice s 0 s.utf8ByteSize s.toList :=
  ⟨[], [], by simp, by simp, by simp [charsBytes_toList]⟩

theorem atSlice_bounds {s : String} {p len : Nat} {cs : List Char}
    (h : AtSlice s p len cs) :
    p + charsBytes cs = len ∧ p ≤ len ∧ len ≤ s.utf8ByteSize := by
  rcases h with ⟨pref, suf, hs, hp, hlen⟩
  have h1 : p + charsBytes cs = len := by
    rw [← hp, ← charsBytes_append, hlen]
  have h2 : len ≤ s.utf8ByteSize := by
    have hsz : s.utf8ByteSize = charsBytes (pref ++ cs) + charsBytes suf := by
      rw [← charsBytes_toList, hs, charsBytes_append]
    omega
  exact ⟨h1, by omega, h2⟩

theorem atSlice_le_byteSize {s : String} {p len : Nat} {cs : List Char}
    (h : AtSlice s p len cs) : len ≤ s.utf8ByteSize :=
  (atSlice_bounds h).2.2

theorem atSlice_nil_iff {s : String} {p len : Nat} {cs : List Char}
    (h : AtSlice s p len cs) : cs = [] ↔ p = len := by
  have ⟨h1, _, _⟩ := atSlice_bounds h
  constructor
  · intro heq; subst heq; simp at h1; exact h1
  · intro heq
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [charsBytes_cons] at h1
      have hpos := Char.utf8Size_pos c
      omega

theorem atSlice_cons_lt {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) : p < len := by
  have ⟨h1, _, _⟩ := atSlice_bounds h
  simp only [charsBytes_cons] at h1
  have := Char.utf8Size_pos c
  omega

theorem atSlice_cons_lt_byteSize {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) : p < s.utf8ByteSize :=
  Nat.lt_of_lt_of_le (atSlice_cons_lt h) (atSlice_le_byteSize h)

private theorem utf8GetAux_append_left (pref cs : List Char) (i : String.Pos.Raw) :
    String.Pos.Raw.utf8GetAux (pref ++ cs) i ⟨i.byteIdx + charsBytes pref⟩ =
    String.Pos.Raw.utf8GetAux cs ⟨i.byteIdx + charsBytes pref⟩ ⟨i.byteIdx + charsBytes pref⟩ := by
  induction pref generalizing i with
  | nil => simp
  | cons a rest ih =>
    simp only [List.cons_append, String.Pos.Raw.utf8GetAux, charsBytes_cons]
    have hpos := Char.utf8Size_pos a
    have hne : i ≠ ⟨i.byteIdx + (a.utf8Size + charsBytes rest)⟩ := by
      intro h; cases i; simp only [String.Pos.Raw.mk.injEq] at h; omega
    rw [ite_eq_right (fun hc => False.elim (hne hc))]
    have heq : (i + a).byteIdx + charsBytes rest = i.byteIdx + (a.utf8Size + charsBytes rest) := by
      simp [String.Pos.Raw.byteIdx_add_char]; omega
    rw [← heq]
    exact ih (i + a)

theorem atSlice_cons_get {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) : String.Pos.Raw.get s ⟨p⟩ = c := by
  rcases h with ⟨pref, suf, hs, hp, _⟩
  unfold String.Pos.Raw.get
  rw [hs, List.append_assoc, ← hp]
  have h1 := utf8GetAux_append_left pref (c :: (rest ++ suf)) 0
  simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add] at h1
  have h2 : (pref ++ c :: (rest ++ suf)) = pref ++ (c :: rest ++ suf) := by
    simp
  rw [← h2, h1]
  simp [String.Pos.Raw.utf8GetAux]

theorem atSlice_cons_next {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) :
    (String.Pos.Raw.next s ⟨p⟩).byteIdx = p + c.utf8Size ∧
    AtSlice s (p + c.utf8Size) len rest := by
  have hget := atSlice_cons_get h
  constructor
  · simp [String.Pos.Raw.next, hget, String.Pos.Raw.byteIdx_add_char]
  · rcases h with ⟨pref, suf, hs, hp, hlen⟩
    refine ⟨pref ++ [c], suf, ?_, ?_, ?_⟩
    · simp [hs, List.append_assoc]
    · rw [charsBytes_append, charsBytes_singleton, hp]
    · simpa [List.append_assoc] using hlen

private theorem utf8EncodeChar_head_ascii {c : Char} (h : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] ∧ c.utf8Size = 1 := by
  have hle : c.val.toNat ≤ 127 := by
    change c.toNat ≤ 127; omega
  have hsz : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (by
    change c.val.toNat ≤ 127; exact hle)
  refine ⟨?_, hsz⟩
  unfold String.utf8EncodeChar
  rw [ite_eq_left hle]
  rfl

private theorem utf8EncodeChar_head_nonAscii {c : Char} (h : 128 ≤ c.toNat) :
    ∃ b rest, String.utf8EncodeChar c = b :: rest ∧ 128 ≤ b.toNat := by
  have hgt : ¬ c.val.toNat ≤ 127 := by change ¬ c.toNat ≤ 127; omega
  unfold String.utf8EncodeChar
  rw [ite_eq_right (fun hc => False.elim (hgt hc))]
  split
  · refine ⟨UInt8.ofNat (c.val.toNat / 64 % 32 + 192), _, rfl, ?_⟩
    rw [UInt8.toNat_ofNat']; omega
  · split
    · refine ⟨UInt8.ofNat (c.val.toNat / 4096 % 16 + 224), _, rfl, ?_⟩
      rw [UInt8.toNat_ofNat']; omega
    · refine ⟨UInt8.ofNat (c.val.toNat / 262144 % 8 + 240), _, rfl, ?_⟩
      rw [UInt8.toNat_ofNat']; omega

theorem utf8EncodeChar_all_ge_128 {c : Char} (h : 128 ≤ c.toNat) :
    ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  have hgt : ¬ c.val.toNat ≤ 127 := by change ¬ c.toNat ≤ 127; omega
  unfold String.utf8EncodeChar
  rw [ite_eq_right (fun hc => False.elim (hgt hc))]
  split
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> (rw [UInt8.toNat_ofNat']; omega)
  · split
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> (rw [UInt8.toNat_ofNat']; omega)
    · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> (rw [UInt8.toNat_ofNat']; omega)

theorem atSlice_cons_getUTF8Byte_eq {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) (hp : p < s.utf8ByteSize) :
    s.getUTF8Byte ⟨p⟩ hp =
      (String.utf8EncodeChar c)[0]'(by rw [String.length_utf8EncodeChar]; exact Char.utf8Size_pos c) := by
  rcases h with ⟨pref, suf, hs, hpref, _⟩
  rw [String.getUTF8Byte_eq_getElem]
  have hba : s.toByteArray = pref.utf8Encode ++ ([c].utf8Encode ++ (rest ++ suf).utf8Encode) := by
    have hof := congrArg String.toByteArray (String.ofList_toList (s := s))
    rw [String.toByteArray_ofList, hs, List.append_assoc, List.cons_append] at hof
    rw [← hof, List.utf8Encode_append, List.utf8Encode_cons]
  have hps : pref.utf8Encode.size = p := by
    rw [← charsBytes_eq_utf8Encode_size, hpref]
  have hcsz : 0 < [c].utf8Encode.size := by
    rw [List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]
    exact Char.utf8Size_pos c
  have hget : ∀ (a b : ByteArray) (heq : a = b) (i : Nat) (h1 : i < a.size) (h2 : i < b.size),
      a[i]'h1 = b[i]'h2 := fun _ _ heq _ _ _ => by cases heq; rfl
  rw [hget _ _ hba p (by rw [String.size_toByteArray]; exact hp)
      (by rw [← hba, String.size_toByteArray]; exact hp)]
  rw [ByteArray.getElem_append_right (by omega)]
  have hsub : p - pref.utf8Encode.size = 0 := by omega
  simp only [hsub]
  rw [ByteArray.getElem_append_left hcsz]
  simp [List.utf8Encode_singleton]

theorem atSlice_cons_byte_ascii {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) (hp : p < s.utf8ByteSize) (ha : c.toNat < 0x80) :
    s.getUTF8Byte ⟨p⟩ hp = UInt8.ofNat c.toNat ∧
    c.utf8Size = 1 ∧
    AtSlice s (p + 1) len rest := by
  have hb := atSlice_cons_getUTF8Byte_eq h hp
  have ⟨henc, hsz⟩ := utf8EncodeChar_head_ascii ha
  have hnext := (atSlice_cons_next h).2
  rw [hsz] at hnext
  refine ⟨?_, hsz, hnext⟩
  rw [hb]; simp [henc]

theorem atSlice_cons_byte_nonAscii {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) (hp : p < s.utf8ByteSize) (hna : 0x80 ≤ c.toNat) :
    0x80 ≤ (s.getUTF8Byte ⟨p⟩ hp).toNat := by
  have hb := atSlice_cons_getUTF8Byte_eq h hp
  obtain ⟨b, tl, henc, hge⟩ := utf8EncodeChar_head_nonAscii hna
  rw [hb]; simp [henc, hge]

theorem atSlice_cons_byteAt {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) :
    byteAt s p = s.getUTF8Byte ⟨p⟩ (atSlice_cons_lt_byteSize h) := by
  unfold byteAt
  rw [dite_eq_left (atSlice_cons_lt_byteSize h)]

theorem atSlice_cons_byteAt_ascii {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) (ha : c.toNat < 0x80) :
    byteAt s p = UInt8.ofNat c.toNat ∧
    c.utf8Size = 1 ∧
    AtSlice s (p + 1) len rest := by
  rw [atSlice_cons_byteAt h]
  exact atSlice_cons_byte_ascii h (atSlice_cons_lt_byteSize h) ha

theorem atSlice_cons_byteAt_nonAscii {s : String} {p len : Nat} {c : Char} {rest : List Char}
    (h : AtSlice s p len (c :: rest)) (hna : 0x80 ≤ c.toNat) :
    0x80 ≤ (byteAt s p).toNat := by
  rw [atSlice_cons_byteAt h]
  exact atSlice_cons_byte_nonAscii h (atSlice_cons_lt_byteSize h) hna

private theorem extract_go₂_append (mid tail : List Char) (i : String.Pos.Raw) :
    String.Pos.Raw.extract.go₂ (mid ++ tail) i ⟨i.byteIdx + charsBytes mid⟩ = mid := by
  induction mid generalizing i with
  | nil =>
    cases tail with
    | nil => simp [String.Pos.Raw.extract.go₂]
    | cons a rest => simp [String.Pos.Raw.extract.go₂]
  | cons a rest ih =>
    simp only [List.cons_append, String.Pos.Raw.extract.go₂, charsBytes_cons]
    have hpos := Char.utf8Size_pos a
    have hne : i ≠ ⟨i.byteIdx + (a.utf8Size + charsBytes rest)⟩ := by
      intro h; cases i; simp only [String.Pos.Raw.mk.injEq] at h; omega
    rw [ite_eq_right (fun hc => False.elim (hne hc))]
    congr 1
    have heq : (i + a).byteIdx + charsBytes rest = i.byteIdx + (a.utf8Size + charsBytes rest) := by
      simp [String.Pos.Raw.byteIdx_add_char]; omega
    rw [← heq]
    exact ih (i + a)

private theorem extract_go₁_append (pref mid tail : List Char) (i : String.Pos.Raw)
    (hmid : mid ≠ []) :
    String.Pos.Raw.extract.go₁ (pref ++ mid ++ tail) i
      ⟨i.byteIdx + charsBytes pref⟩ ⟨i.byteIdx + charsBytes pref + charsBytes mid⟩ = mid := by
  induction pref generalizing i with
  | nil =>
    cases mid with
    | nil => exact False.elim (hmid rfl)
    | cons c rest =>
      simp only [List.nil_append, List.cons_append, charsBytes_nil, Nat.add_zero,
        String.Pos.Raw.extract.go₁, ↓reduceIte]
      exact extract_go₂_append (c :: rest) tail i
  | cons a rest ih =>
    simp only [List.cons_append, String.Pos.Raw.extract.go₁, charsBytes_cons]
    have hpos := Char.utf8Size_pos a
    have hne : i ≠ ⟨i.byteIdx + (a.utf8Size + charsBytes rest)⟩ := by
      intro h; cases i; simp only [String.Pos.Raw.mk.injEq] at h; omega
    rw [ite_eq_right (fun hc => False.elim (hne hc))]
    have h1 : (i + a).byteIdx + charsBytes rest = i.byteIdx + (a.utf8Size + charsBytes rest) := by
      simp [String.Pos.Raw.byteIdx_add_char]; omega
    have h2 : (i + a).byteIdx + charsBytes rest + charsBytes mid =
              i.byteIdx + (a.utf8Size + charsBytes rest) + charsBytes mid := by omega
    have hgo := ih (i + a)
    rw [h1] at hgo
    simpa [Nat.add_assoc] using hgo

theorem atSlice_pos_eq_of_suffix {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    p2 = p1 + charsBytes mid := by
  have ⟨hb1, _, _⟩ := atSlice_bounds h1
  have ⟨hb2, _, _⟩ := atSlice_bounds h2
  rw [charsBytes_append] at hb1
  omega

theorem atSlice_rawExtract {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    rawExtract s p1 p2 = String.ofList mid := by
  have hp2 := atSlice_pos_eq_of_suffix h1 h2
  unfold rawExtract String.Pos.Raw.extract
  cases mid with
  | nil =>
    simp only [charsBytes_nil, Nat.add_zero] at hp2
    subst hp2
    simp
  | cons c rest =>
    have hpos := Char.utf8Size_pos c
    have hlt : ¬ (p1 ≥ p2) := by
      rw [hp2, charsBytes_cons]; omega
    dsimp only
    rw [ite_eq_right (fun hc => False.elim (hlt hc))]
    rcases h1 with ⟨pref, suf, hs, hpref, _⟩
    congr 1
    rw [hs, ← hpref, hp2, ← hpref]
    have hgo := extract_go₁_append pref (c :: rest) (tail ++ suf) 0 (by simp)
    simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, List.append_assoc] at hgo
    simpa [List.append_assoc] using hgo

theorem atSlice_sub {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    AtSlice s p1 p2 mid := by
  have hp2 := atSlice_pos_eq_of_suffix h1 h2
  rcases h1 with ⟨pref, suf, hs, hpref, _⟩
  refine ⟨pref, tail ++ suf, by simpa [List.append_assoc] using hs, hpref, ?_⟩
  rw [charsBytes_append, hpref, hp2]

theorem atSlice_append_split {s : String} {p len : Nat} {a b : List Char}
    (h : AtSlice s p len (a ++ b)) :
    AtSlice s (p + charsBytes a) len b := by
  rcases h with ⟨pref, suf, hs, hpref, hlen⟩
  refine ⟨pref ++ a, suf, by simpa [List.append_assoc] using hs, ?_, ?_⟩
  · rw [charsBytes_append, hpref]
  · simpa [List.append_assoc] using hlen

/-! ### 2. Byte Lookup Tables and ASCII Character Predicates -/

private theorem for_all_u8 (P : UInt8 → Bool)
    (hlo : ∀ i : Fin 128, P (UInt8.ofNat i.val) = true)
    (hhi : ∀ i : Fin 128, P (UInt8.ofNat (128 + i.val)) = true) :
    ∀ b : UInt8, P b = true := by
  intro b
  have heq : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [← heq]
  by_cases hlt : b.toNat < 128
  · exact hlo ⟨b.toNat, hlt⟩
  · have hsub : 128 + (b.toNat - 128) = b.toNat := by omega
    rw [← hsub]
    exact hhi ⟨b.toNat - 128, by have := b.toNat_lt; omega⟩

private theorem for_all_ascii (P : Char → Bool)
    (h : ∀ i : Fin 128, P (Char.ofNat i.val) = true) :
    ∀ c : Char, c.toNat < 128 → P c = true := by
  intro c hc
  have heq : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  rw [← heq]
  exact h ⟨c.toNat, hc⟩

private theorem byteArray_uget_ofFn (f : Fin 256 → UInt8) (b : UInt8)
    (h : b.toUSize.toNat < (ByteArray.mk (Array.ofFn f)).size) :
    (ByteArray.mk (Array.ofFn f)).uget b.toUSize h = f ⟨b.toNat, b.toNat_lt⟩ := by
  simp only [ByteArray.uget, Array.ugetElem_eq_getElem, Array.getElem_ofFn, UInt8.toNat_toUSize]

theorem iriByteClass_eq (b : UInt8) :
    iriByteClass b =
      if b >= 0x80 then 3
      else if b == 0x3E then 2
      else if isAsciiIRICharByte b then 1
      else 0 := by
  have h := byteArray_uget_ofFn (fun i =>
    let x := UInt8.ofNat i.val
    if x >= 0x80 then 3 else if x == 0x3E then 2 else if isAsciiIRICharByte x then 1 else 0) b
    (by simp [ByteArray.size, UInt8.toNat_toUSize]; exact b.toNat_lt)
  simpa only [iriByteClass, iriByteTab, UInt8.ofNat_toNat] using h

theorem wordByteClass_eq (b : UInt8) :
    wordByteClass b =
      if b >= 0x80 then 3
      else if b == 0x3A then 2
      else if isAsciiE2LocalByte b then 1
      else 0 := by
  have h := byteArray_uget_ofFn (fun i =>
    let x := UInt8.ofNat i.val
    if x >= 0x80 then 3 else if x == 0x3A then 2 else if isAsciiE2LocalByte x then 1 else 0) b
    (by simp [ByteArray.size, UInt8.toNat_toUSize]; exact b.toNat_lt)
  simpa only [wordByteClass, wordByteTab, UInt8.ofNat_toNat] using h

theorem isBoundaryByte_eq (b : UInt8) :
    isBoundaryByte b = (isAsciiWS b || b == 0x23 || isDelimiterByte b) := by
  have h := byteArray_uget_ofFn (fun i =>
    let x := UInt8.ofNat i.val
    if isAsciiWS x || x == 0x23 || isDelimiterByte x then 1 else 0) b
    (by simp [ByteArray.size, UInt8.toNat_toUSize]; exact b.toNat_lt)
  change (boundaryByteTab.uget b.toUSize _ == 1) = _
  rw [show boundaryByteTab.uget b.toUSize _ = _ from h]
  simp only [UInt8.ofNat_toNat]
  cases (isAsciiWS b || b == 0x23 || isDelimiterByte b) <;> rfl

theorem ascii_byte_toNat {c : Char} (ha : c.toNat < 0x80) :
    (UInt8.ofNat c.toNat).toNat = c.toNat := by
  rw [UInt8.toNat_ofNat']; omega

theorem isAsciiWS_eq_isWSChar {c : Char} (ha : c.toNat < 0x80) :
    isAsciiWS (UInt8.ofNat c.toNat) = isWSChar c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isAsciiWS (UInt8.ofNat x.toNat) == isWSChar x)
    (by decide) c ha)

theorem isDelimiterByte_eq_isDelimiterChar {c : Char} (ha : c.toNat < 0x80) :
    isDelimiterByte (UInt8.ofNat c.toNat) = isDelimiterChar c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isDelimiterByte (UInt8.ofNat x.toNat) == isDelimiterChar x)
    (by decide) c ha)

theorem isAsciiAlphaByte_eq_isAsciiAlpha {c : Char} (ha : c.toNat < 0x80) :
    isAsciiAlphaByte (UInt8.ofNat c.toNat) = isAsciiAlpha c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isAsciiAlphaByte (UInt8.ofNat x.toNat) == isAsciiAlpha x)
    (by decide) c ha)

theorem isAsciiDigitByte_eq_isAsciiDigit {c : Char} (ha : c.toNat < 0x80) :
    isAsciiDigitByte (UInt8.ofNat c.toNat) = isAsciiDigit c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isAsciiDigitByte (UInt8.ofNat x.toNat) == isAsciiDigit x)
    (by decide) c ha)

theorem isSchemeContByte_eq_isSchemeContChar {c : Char} (ha : c.toNat < 0x80) :
    isSchemeContByte (UInt8.ofNat c.toNat) = isSchemeContChar c :=
  beq_iff_eq.mp (for_all_ascii
    (fun x => isSchemeContByte (UInt8.ofNat x.toNat) == isSchemeContChar x)
    (by decide) c ha)

theorem isXMLChar_ascii {c : Char} (ha : c.toNat < 0x80) :
    isXMLChar c =
      (UInt8.ofNat c.toNat >= 0x20 || UInt8.ofNat c.toNat == 0x09 ||
       UInt8.ofNat c.toNat == 0x0A || UInt8.ofNat c.toNat == 0x0D) :=
  beq_iff_eq.mp (for_all_ascii (fun x =>
    isXMLChar x == (UInt8.ofNat x.toNat >= 0x20 || UInt8.ofNat x.toNat == 0x09 ||
                    UInt8.ofNat x.toNat == 0x0A || UInt8.ofNat x.toNat == 0x0D))
    (by decide) c ha)

theorem isAsciiIRICharByte_eq_isIRIChar {c : Char} (ha : c.toNat < 0x80) :
    isAsciiIRICharByte (UInt8.ofNat c.toNat) = isIRIChar c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isAsciiIRICharByte (UInt8.ofNat x.toNat) == isIRIChar x)
    (by decide) c ha)

theorem isAsciiE2LocalByte_eq_isE2LocalChar {c : Char} (ha : c.toNat < 0x80) :
    isAsciiE2LocalByte (UInt8.ofNat c.toNat) = isE2LocalChar c :=
  beq_iff_eq.mp (for_all_ascii
    (fun x => isAsciiE2LocalByte (UInt8.ofNat x.toNat) == isE2LocalChar x)
    (by decide) c ha)

theorem isAsciiPNCharsByte_eq_isPNChars {c : Char} (ha : c.toNat < 0x80) :
    isAsciiPNCharsByte (UInt8.ofNat c.toNat) = isPNChars c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isAsciiPNCharsByte (UInt8.ofNat x.toNat) == isPNChars x)
    (by decide) c ha)

theorem isPNCharsBase_ascii {c : Char} (ha : c.toNat < 0x80) :
    isPNCharsBase c = isAsciiAlpha c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isPNCharsBase x == isAsciiAlpha x)
    (by decide) c ha)

theorem isLangTagByte_eq_isLangTagChar {c : Char} (ha : c.toNat < 0x80) :
    isLangTagByte (UInt8.ofNat c.toNat) = isLangTagChar c :=
  beq_iff_eq.mp (for_all_ascii (fun x => isLangTagByte (UInt8.ofNat x.toNat) == isLangTagChar x)
    (by decide) c ha)

private theorem char_ne_of_nonAscii {c d : Char} (hc : 0x80 ≤ c.toNat) (hd : d.toNat < 0x80) :
    c ≠ d := fun heq => by subst heq; omega

theorem isIRIChar_nonAscii {c : Char} (hna : 0x80 ≤ c.toNat) :
    isIRIChar c = isXMLChar c := by
  unfold isIRIChar
  have h1 : decide (0x20 < c.toNat) = true := decide_eq_true (by omega)
  have hne : ∀ d : Char, d.toNat < 0x80 → (c != d) = true := fun d hd => by
    simp [char_ne_of_nonAscii hna hd]
  simp [h1, hne '<' (by decide), hne '>' (by decide), hne '"' (by decide),
    hne '{' (by decide), hne '}' (by decide), hne '|' (by decide),
    hne '\\' (by decide), hne '^' (by decide), hne '`' (by decide)]

theorem isE2LocalChar_nonAscii {c : Char} (hna : 0x80 ≤ c.toNat) :
    isE2LocalChar c = isXMLChar c := by
  unfold isE2LocalChar isWSChar isDelimiterChar
  have hne : ∀ d : Char, d.toNat < 0x80 → (c == d) = false := fun d hd =>
    beq_false_of_ne (char_ne_of_nonAscii hna hd)
  have hbne : ∀ d : Char, d.toNat < 0x80 → (c != d) = true := fun d hd => by
    simp [char_ne_of_nonAscii hna hd]
  simp [hne ' ' (by decide), hne '\t' (by decide), hne '\n' (by decide), hne '\r' (by decide),
    hne '=' (by decide), hne '(' (by decide), hne ')' (by decide), hne '<' (by decide),
    hne '>' (by decide), hne '@' (by decide), hne '^' (by decide),
    hbne '"' (by decide), hbne '#' (by decide)]

theorem isLangTagChar_nonAscii {c : Char} (hna : 0x80 ≤ c.toNat) :
    isLangTagChar c = false := by
  unfold isLangTagChar isAsciiAlphanum isAsciiAlpha isAsciiDigit
  have hle : ∀ a b : Char, b.toNat < 0x80 → (a ≤ c && c ≤ b) = false := by
    intro a b hb
    apply Bool.eq_false_iff.mpr
    intro hand
    have hle' : c ≤ b := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hand).2
    have : c.toNat ≤ b.toNat := Char.le_def.mp hle'
    omega
  have hne : (c == '-') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
  simp [hle 'A' 'Z' (by decide), hle 'a' 'z' (by decide), hle '0' '9' (by decide), hne]

theorem isBoundaryHead_nonAscii {c : Char} {rest : List Char} (hna : 0x80 ≤ c.toNat) :
    isBoundaryHead (c :: rest) = false := by
  unfold isBoundaryHead isDelimiterChar isWSChar
  have hne : ∀ d : Char, d.toNat < 0x80 → (c == d) = false := fun d hd =>
    beq_false_of_ne (char_ne_of_nonAscii hna hd)
  simp [hne '=' (by decide), hne '(' (by decide), hne ')' (by decide), hne '<' (by decide),
    hne '>' (by decide), hne '@' (by decide), hne '^' (by decide),
    hne ' ' (by decide), hne '\t' (by decide), hne '\n' (by decide), hne '\r' (by decide),
    hne '#' (by decide)]

theorem isBoundaryByte_nonAscii {b : UInt8} (hna : 0x80 ≤ b.toNat) :
    isBoundaryByte b = false := by
  rw [isBoundaryByte_eq]
  have h := for_all_u8 (fun x => !(x >= 0x80) || !(isAsciiWS x || x == 0x23 || isDelimiterByte x))
    (by decide) (by decide) b
  have hge : b >= 0x80 := UInt8.le_iff_toNat_le.mpr hna
  simp only [decide_eq_true hge, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
  exact h

theorem isBoundaryAt_eq_isBoundaryHead {s : String} {p len : Nat} {cs : List Char}
    (h : AtSlice s p len cs) :
    isBoundaryAt s len p = isBoundaryHead cs := by
  unfold isBoundaryAt
  cases cs with
  | nil =>
    have hp := (atSlice_nil_iff h).mp rfl
    subst hp
    simp [isBoundaryHead]
  | cons c rest =>
    have hlt := atSlice_cons_lt h
    rw [ite_eq_right (by omega)]
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, _⟩ := atSlice_cons_byteAt_ascii h ha
      rw [hb, isBoundaryByte_eq]
      exact beq_iff_eq.mp (for_all_ascii (fun x =>
        (isAsciiWS (UInt8.ofNat x.toNat) || UInt8.ofNat x.toNat == 0x23 ||
         isDelimiterByte (UInt8.ofNat x.toNat)) ==
        (isDelimiterChar x || isWSChar x || x == '#')) (by decide) c ha)
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byteAt_nonAscii h hna
      rw [isBoundaryByte_nonAscii hge, isBoundaryHead_nonAscii hna]

/-! ### 3. Range Helpers: Literals, Keywords, Digits, `PN_PREFIX`, String Decoding -/

private theorem rangeEqLitGo_iff (s : String) (p : Nat) (lit : String) (k n : Nat)
    (hs : p + (n - k) ≤ s.utf8ByteSize) (hl : n ≤ lit.utf8ByteSize) :
    rangeEqLitGo s p lit k n hs hl = true ↔
      ∀ j (hj : j < n - k),
        s.getUTF8Byte ⟨p + j⟩ (show p + j < s.utf8ByteSize by omega) =
        lit.getUTF8Byte ⟨k + j⟩ (show k + j < lit.utf8ByteSize by omega) := by
  suffices ∀ m p k (hs : p + (n - k) ≤ s.utf8ByteSize), n - k ≤ m →
      (rangeEqLitGo s p lit k n hs hl = true ↔
        ∀ j (hj : j < n - k),
          s.getUTF8Byte ⟨p + j⟩ (show p + j < s.utf8ByteSize by omega) =
          lit.getUTF8Byte ⟨k + j⟩ (show k + j < lit.utf8ByteSize by omega)) from
    this (n - k) p k hs (Nat.le_refl _)
  intro m; induction m with
  | zero =>
    intro p k hs hm
    have hge : ¬ k < n := by omega
    rw [rangeEqLitGo, dite_eq_right (fun hc => False.elim (hge hc))]
    constructor
    · intro _ j hj; omega
    · intro _; rfl
  | succ m ih =>
    intro p k hs hm
    rw [rangeEqLitGo]
    by_cases hlt : k < n
    · rw [dite_eq_left hlt]
      by_cases heq : s.getUTF8Byte ⟨p⟩ (show p < s.utf8ByteSize by omega) =
                     lit.getUTF8Byte ⟨k⟩ (show k < lit.utf8ByteSize by omega)
      · have hne : (s.getUTF8Byte ⟨p⟩ (show p < s.utf8ByteSize by omega) !=
                    lit.getUTF8Byte ⟨k⟩ (show k < lit.utf8ByteSize by omega)) = false := by
          simp [heq]
        rw [ite_eq_right (by simp [hne])]
        rw [ih (p + 1) (k + 1) (by omega) (by omega)]
        constructor
        · intro hall j hj
          cases j with
          | zero => simpa using heq
          | succ j' =>
            have := hall j' (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        · intro hall j hj
          have := hall (j + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      · have hne : (s.getUTF8Byte ⟨p⟩ (show p < s.utf8ByteSize by omega) !=
                    lit.getUTF8Byte ⟨k⟩ (show k < lit.utf8ByteSize by omega)) = true := by
          simp [heq]
        rw [ite_eq_left hne]
        constructor
        · intro hc; cases hc
        · intro hall
          have := hall 0 (by omega)
          exact False.elim (heq (by simpa using this))
    · rw [dite_eq_right (fun hc => False.elim (hlt hc))]
      constructor
      · intro _ j hj; omega
      · intro _; rfl

theorem rangeEqLitFast_iff {s : String} {p1 p2 len : Nat} {mid tail : List Char} {lit : String}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    rangeEqLitFast s p1 p2 lit = (String.ofList mid == lit) := by
  have hp2 := atSlice_pos_eq_of_suffix h1 h2
  have hle2 := atSlice_le_byteSize h2
  have ⟨_, hp2_le, _⟩ := atSlice_bounds h2
  have hba_eq : (String.ofList mid).toByteArray = s.toByteArray.extract p1 p2 := by
    rcases h1 with ⟨pref, suf, hs, hpref, _⟩
    have hof := congrArg String.toByteArray (String.ofList_toList (s := s))
    rw [String.toByteArray_ofList, hs] at hof
    rw [← hof, String.toByteArray_ofList, List.utf8Encode_append, List.utf8Encode_append,
        List.utf8Encode_append]
    have hps : pref.utf8Encode.size = p1 := by rw [← charsBytes_eq_utf8Encode_size, hpref]
    have hms : mid.utf8Encode.size = charsBytes mid := (charsBytes_eq_utf8Encode_size mid).symm
    apply ByteArray.ext
    apply Array.ext
    · change mid.utf8Encode.size =
        ((pref.utf8Encode ++ (mid.utf8Encode ++ tail.utf8Encode) ++ suf.utf8Encode).extract p1 p2).size
      simp only [ByteArray.size_extract, ByteArray.size_append, hps, hms, hp2]
      have hmin : min (p1 + charsBytes mid) (p1 + (charsBytes mid + tail.utf8Encode.size) + suf.utf8Encode.size) =
                  p1 + charsBytes mid := Nat.min_eq_left (by omega)
      omega
    · intro i hi1 hi2
      have hi_mid : i < mid.utf8Encode.size := hi1
      have hsz_ba : i < ((pref.utf8Encode ++ (mid.utf8Encode ++ tail.utf8Encode) ++ suf.utf8Encode).extract p1 p2).size := hi2
      change mid.utf8Encode[i]'hi_mid =
        ((pref.utf8Encode ++ (mid.utf8Encode ++ tail.utf8Encode) ++ suf.utf8Encode).extract p1 p2)[i]'hsz_ba
      rw [ByteArray.getElem_extract]
      have hilt1 : p1 + i < (pref.utf8Encode ++ (mid.utf8Encode ++ tail.utf8Encode)).size := by
        simp [ByteArray.size_append, hps]; omega
      rw [ByteArray.getElem_append_left hilt1]
      rw [ByteArray.getElem_append_right (by omega)]
      have hidx : p1 + i - pref.utf8Encode.size = i := by omega
      simp only [hidx]
      rw [ByteArray.getElem_append_left hi_mid]
  unfold rangeEqLitFast
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  by_cases hsz : p2 - p1 = lit.utf8ByteSize
  · have hne : ((p2 - p1) != lit.utf8ByteSize) = false := by simp [hsz]
    rw [ite_eq_right (by simp [hne])]
    have hs1 : p1 + (p2 - p1) ≤ s.utf8ByteSize := by omega
    have hl1 : p2 - p1 ≤ lit.utf8ByteSize := by omega
    rw [dite_eq_left hs1, dite_eq_left hl1, rangeEqLitGo_iff]
    simp only [Nat.sub_zero, Nat.zero_add]
    constructor
    · intro hall
      apply String.toByteArray_inj.mp
      rw [hba_eq]
      apply ByteArray.ext
      apply Array.ext
      · change (s.toByteArray.extract p1 p2).size = lit.toByteArray.size
        simp only [ByteArray.size_extract, String.size_toByteArray]
        have hmin : min p2 s.utf8ByteSize = p2 := Nat.min_eq_left (by omega)
        omega
      · intro i hi1 hi2
        have hsz1 : i < (s.toByteArray.extract p1 p2).size := hi1
        have hsz2 : i < lit.toByteArray.size := hi2
        change (s.toByteArray.extract p1 p2)[i]'hsz1 = lit.toByteArray[i]'hsz2
        rw [ByteArray.getElem_extract]
        have hj : i < p2 - p1 := by
          have := String.size_toByteArray (s := lit); omega
        have heq := hall i hj
        rw [String.getUTF8Byte_eq_getElem, String.getUTF8Byte_eq_getElem] at heq
        exact heq
    · intro heq j hj
      rw [String.getUTF8Byte_eq_getElem, String.getUTF8Byte_eq_getElem]
      have hba2 : lit.toByteArray = s.toByteArray.extract p1 p2 := by
        rw [← heq, hba_eq]
      have hj' : j < (s.toByteArray.extract p1 p2).size := by
        rw [← hba2, String.size_toByteArray]; omega
      have hget : ∀ (a b : ByteArray) (h : a = b) (i : Nat) (h1 : i < a.size) (h2 : i < b.size),
          a[i]'h1 = b[i]'h2 := fun _ _ h _ _ _ => by cases h; rfl
      rw [hget _ _ hba2 j (by rw [String.size_toByteArray]; omega) hj', ByteArray.getElem_extract]
  · have hne : ((p2 - p1) != lit.utf8ByteSize) = true := by simp [hsz]
    rw [ite_eq_left hne]
    constructor
    · intro hc; cases hc
    · intro heq
      have hlen := congrArg String.utf8ByteSize heq
      change charsBytes mid = lit.utf8ByteSize at hlen
      omega

/-- Map a `KwTag` back to its W3C OWL 2 / SWRL keyword spelling (`.none` → `none`). -/
def kwTagToString : KwTag → Option String
  | .none => none
  | .kwPrefix => some "Prefix"
  | .kwOntology => some "Ontology"
  | .kwImport => some "Import"
  | .kwDeclaration => some "Declaration"
  | .kwClass => some "Class"
  | .kwDatatype => some "Datatype"
  | .kwObjectProperty => some "ObjectProperty"
  | .kwDataProperty => some "DataProperty"
  | .kwAnnotationProperty => some "AnnotationProperty"
  | .kwNamedIndividual => some "NamedIndividual"
  | .kwAnnotation => some "Annotation"
  | .kwAnnotationAssertion => some "AnnotationAssertion"
  | .kwSubAnnotationPropertyOf => some "SubAnnotationPropertyOf"
  | .kwAnnotationPropertyDomain => some "AnnotationPropertyDomain"
  | .kwAnnotationPropertyRange => some "AnnotationPropertyRange"
  | .kwObjectInverseOf => some "ObjectInverseOf"
  | .kwDataIntersectionOf => some "DataIntersectionOf"
  | .kwDataUnionOf => some "DataUnionOf"
  | .kwDataComplementOf => some "DataComplementOf"
  | .kwDataOneOf => some "DataOneOf"
  | .kwDatatypeRestriction => some "DatatypeRestriction"
  | .kwObjectIntersectionOf => some "ObjectIntersectionOf"
  | .kwObjectUnionOf => some "ObjectUnionOf"
  | .kwObjectComplementOf => some "ObjectComplementOf"
  | .kwObjectOneOf => some "ObjectOneOf"
  | .kwObjectSomeValuesFrom => some "ObjectSomeValuesFrom"
  | .kwObjectAllValuesFrom => some "ObjectAllValuesFrom"
  | .kwObjectHasValue => some "ObjectHasValue"
  | .kwObjectHasSelf => some "ObjectHasSelf"
  | .kwObjectMinCardinality => some "ObjectMinCardinality"
  | .kwObjectMaxCardinality => some "ObjectMaxCardinality"
  | .kwObjectExactCardinality => some "ObjectExactCardinality"
  | .kwDataSomeValuesFrom => some "DataSomeValuesFrom"
  | .kwDataAllValuesFrom => some "DataAllValuesFrom"
  | .kwDataHasValue => some "DataHasValue"
  | .kwDataMinCardinality => some "DataMinCardinality"
  | .kwDataMaxCardinality => some "DataMaxCardinality"
  | .kwDataExactCardinality => some "DataExactCardinality"
  | .kwSubClassOf => some "SubClassOf"
  | .kwEquivalentClasses => some "EquivalentClasses"
  | .kwDisjointClasses => some "DisjointClasses"
  | .kwDisjointUnion => some "DisjointUnion"
  | .kwSubObjectPropertyOf => some "SubObjectPropertyOf"
  | .kwObjectPropertyChain => some "ObjectPropertyChain"
  | .kwEquivalentObjectProperties => some "EquivalentObjectProperties"
  | .kwDisjointObjectProperties => some "DisjointObjectProperties"
  | .kwInverseObjectProperties => some "InverseObjectProperties"
  | .kwObjectPropertyDomain => some "ObjectPropertyDomain"
  | .kwObjectPropertyRange => some "ObjectPropertyRange"
  | .kwFunctionalObjectProperty => some "FunctionalObjectProperty"
  | .kwInverseFunctionalObjectProperty => some "InverseFunctionalObjectProperty"
  | .kwReflexiveObjectProperty => some "ReflexiveObjectProperty"
  | .kwIrreflexiveObjectProperty => some "IrreflexiveObjectProperty"
  | .kwSymmetricObjectProperty => some "SymmetricObjectProperty"
  | .kwAsymmetricObjectProperty => some "AsymmetricObjectProperty"
  | .kwTransitiveObjectProperty => some "TransitiveObjectProperty"
  | .kwSubDataPropertyOf => some "SubDataPropertyOf"
  | .kwEquivalentDataProperties => some "EquivalentDataProperties"
  | .kwDisjointDataProperties => some "DisjointDataProperties"
  | .kwDataPropertyDomain => some "DataPropertyDomain"
  | .kwDataPropertyRange => some "DataPropertyRange"
  | .kwFunctionalDataProperty => some "FunctionalDataProperty"
  | .kwDatatypeDefinition => some "DatatypeDefinition"
  | .kwHasKey => some "HasKey"
  | .kwSameIndividual => some "SameIndividual"
  | .kwDifferentIndividuals => some "DifferentIndividuals"
  | .kwClassAssertion => some "ClassAssertion"
  | .kwObjectPropertyAssertion => some "ObjectPropertyAssertion"
  | .kwNegativeObjectPropertyAssertion => some "NegativeObjectPropertyAssertion"
  | .kwDataPropertyAssertion => some "DataPropertyAssertion"
  | .kwNegativeDataPropertyAssertion => some "NegativeDataPropertyAssertion"
  | .kwDLSafeRule => some "DLSafeRule"
  | .kwBody => some "Body"
  | .kwHead => some "Head"
  | .kwVariable => some "Variable"
  | .kwClassAtom => some "ClassAtom"
  | .kwDataRangeAtom => some "DataRangeAtom"
  | .kwObjectPropertyAtom => some "ObjectPropertyAtom"
  | .kwDataPropertyAtom => some "DataPropertyAtom"
  | .kwSameIndividualAtom => some "SameIndividualAtom"
  | .kwDifferentIndividualsAtom => some "DifferentIndividualsAtom"
  | .kwBuiltInAtom => some "BuiltInAtom"

/-- Pure string-level keyword recognizer matching `matchKeywordRange`. -/
def stringToKwTag : String → KwTag
  | "Prefix" => .kwPrefix
  | "Ontology" => .kwOntology
  | "Import" => .kwImport
  | "Declaration" => .kwDeclaration
  | "Class" => .kwClass
  | "Datatype" => .kwDatatype
  | "ObjectProperty" => .kwObjectProperty
  | "DataProperty" => .kwDataProperty
  | "AnnotationProperty" => .kwAnnotationProperty
  | "NamedIndividual" => .kwNamedIndividual
  | "Annotation" => .kwAnnotation
  | "AnnotationAssertion" => .kwAnnotationAssertion
  | "SubAnnotationPropertyOf" => .kwSubAnnotationPropertyOf
  | "AnnotationPropertyDomain" => .kwAnnotationPropertyDomain
  | "AnnotationPropertyRange" => .kwAnnotationPropertyRange
  | "ObjectInverseOf" => .kwObjectInverseOf
  | "DataIntersectionOf" => .kwDataIntersectionOf
  | "DataUnionOf" => .kwDataUnionOf
  | "DataComplementOf" => .kwDataComplementOf
  | "DataOneOf" => .kwDataOneOf
  | "DatatypeRestriction" => .kwDatatypeRestriction
  | "ObjectIntersectionOf" => .kwObjectIntersectionOf
  | "ObjectUnionOf" => .kwObjectUnionOf
  | "ObjectComplementOf" => .kwObjectComplementOf
  | "ObjectOneOf" => .kwObjectOneOf
  | "ObjectSomeValuesFrom" => .kwObjectSomeValuesFrom
  | "ObjectAllValuesFrom" => .kwObjectAllValuesFrom
  | "ObjectHasValue" => .kwObjectHasValue
  | "ObjectHasSelf" => .kwObjectHasSelf
  | "ObjectMinCardinality" => .kwObjectMinCardinality
  | "ObjectMaxCardinality" => .kwObjectMaxCardinality
  | "ObjectExactCardinality" => .kwObjectExactCardinality
  | "DataSomeValuesFrom" => .kwDataSomeValuesFrom
  | "DataAllValuesFrom" => .kwDataAllValuesFrom
  | "DataHasValue" => .kwDataHasValue
  | "DataMinCardinality" => .kwDataMinCardinality
  | "DataMaxCardinality" => .kwDataMaxCardinality
  | "DataExactCardinality" => .kwDataExactCardinality
  | "SubClassOf" => .kwSubClassOf
  | "EquivalentClasses" => .kwEquivalentClasses
  | "DisjointClasses" => .kwDisjointClasses
  | "DisjointUnion" => .kwDisjointUnion
  | "SubObjectPropertyOf" => .kwSubObjectPropertyOf
  | "ObjectPropertyChain" => .kwObjectPropertyChain
  | "EquivalentObjectProperties" => .kwEquivalentObjectProperties
  | "DisjointObjectProperties" => .kwDisjointObjectProperties
  | "InverseObjectProperties" => .kwInverseObjectProperties
  | "ObjectPropertyDomain" => .kwObjectPropertyDomain
  | "ObjectPropertyRange" => .kwObjectPropertyRange
  | "FunctionalObjectProperty" => .kwFunctionalObjectProperty
  | "InverseFunctionalObjectProperty" => .kwInverseFunctionalObjectProperty
  | "ReflexiveObjectProperty" => .kwReflexiveObjectProperty
  | "IrreflexiveObjectProperty" => .kwIrreflexiveObjectProperty
  | "SymmetricObjectProperty" => .kwSymmetricObjectProperty
  | "AsymmetricObjectProperty" => .kwAsymmetricObjectProperty
  | "TransitiveObjectProperty" => .kwTransitiveObjectProperty
  | "SubDataPropertyOf" => .kwSubDataPropertyOf
  | "EquivalentDataProperties" => .kwEquivalentDataProperties
  | "DisjointDataProperties" => .kwDisjointDataProperties
  | "DataPropertyDomain" => .kwDataPropertyDomain
  | "DataPropertyRange" => .kwDataPropertyRange
  | "FunctionalDataProperty" => .kwFunctionalDataProperty
  | "DatatypeDefinition" => .kwDatatypeDefinition
  | "HasKey" => .kwHasKey
  | "SameIndividual" => .kwSameIndividual
  | "DifferentIndividuals" => .kwDifferentIndividuals
  | "ClassAssertion" => .kwClassAssertion
  | "ObjectPropertyAssertion" => .kwObjectPropertyAssertion
  | "NegativeObjectPropertyAssertion" => .kwNegativeObjectPropertyAssertion
  | "DataPropertyAssertion" => .kwDataPropertyAssertion
  | "NegativeDataPropertyAssertion" => .kwNegativeDataPropertyAssertion
  | "DLSafeRule" => .kwDLSafeRule
  | "Body" => .kwBody
  | "Head" => .kwHead
  | "Variable" => .kwVariable
  | "ClassAtom" => .kwClassAtom
  | "DataRangeAtom" => .kwDataRangeAtom
  | "ObjectPropertyAtom" => .kwObjectPropertyAtom
  | "DataPropertyAtom" => .kwDataPropertyAtom
  | "SameIndividualAtom" => .kwSameIndividualAtom
  | "DifferentIndividualsAtom" => .kwDifferentIndividualsAtom
  | "BuiltInAtom" => .kwBuiltInAtom
  | _ => .none

/-- `matchKeywordRange` evaluated directly on a standalone string `[0, w.utf8ByteSize)`. -/
def matchKeywordStr (w : String) : KwTag :=
  matchKeywordRange w 0 w.utf8ByteSize

private theorem rangeEqLitFast_self (w lit : String) :
    rangeEqLitFast w 0 w.utf8ByteSize lit = (w == lit) := by
  have hfull := atSlice_full w
  have hfull' : AtSlice w 0 w.utf8ByteSize (w.toList ++ []) := by simpa using hfull
  have hend : AtSlice w w.utf8ByteSize w.utf8ByteSize [] := by
    have := atSlice_append_split hfull'
    simpa [charsBytes_toList] using this
  rw [rangeEqLitFast_iff hfull' hend, String.ofList_toList]

/-- Pure version of `matchKeywordStr` using `w == lit` instead of `rangeEqLitFast`. -/
private def matchKeywordStrPure (w : String) : KwTag :=
  let n := w.utf8ByteSize
  match byteAt w 0 with
  | 0x41 =>
    match n with
    | 10 => if w == "Annotation" then .kwAnnotation else .none
    | 18 => if w == "AnnotationProperty" then .kwAnnotationProperty else .none
    | 19 => if w == "AnnotationAssertion" then .kwAnnotationAssertion else .none
    | 23 => if w == "AnnotationPropertyRange" then .kwAnnotationPropertyRange else .none
    | 24 =>
      if w == "AnnotationPropertyDomain" then .kwAnnotationPropertyDomain
      else if w == "AsymmetricObjectProperty" then .kwAsymmetricObjectProperty
      else .none
    | _ => .none
  | 0x42 =>
    match n with
    | 4 => if w == "Body" then .kwBody else .none
    | 11 => if w == "BuiltInAtom" then .kwBuiltInAtom else .none
    | _ => .none
  | 0x43 =>
    match n with
    | 5 => if w == "Class" then .kwClass else .none
    | 9 => if w == "ClassAtom" then .kwClassAtom else .none
    | 14 => if w == "ClassAssertion" then .kwClassAssertion else .none
    | _ => .none
  | 0x44 =>
    match n with
    | 8 => if w == "Datatype" then .kwDatatype else .none
    | 9 => if w == "DataOneOf" then .kwDataOneOf else .none
    | 10 => if w == "DLSafeRule" then .kwDLSafeRule else .none
    | 11 =>
      if w == "Declaration" then .kwDeclaration
      else if w == "DataUnionOf" then .kwDataUnionOf
      else .none
    | 12 =>
      if w == "DataProperty" then .kwDataProperty
      else if w == "DataHasValue" then .kwDataHasValue
      else .none
    | 13 =>
      if w == "DisjointUnion" then .kwDisjointUnion
      else if w == "DataRangeAtom" then .kwDataRangeAtom
      else .none
    | 15 => if w == "DisjointClasses" then .kwDisjointClasses else .none
    | 16 =>
      if w == "DataComplementOf" then .kwDataComplementOf
      else if w == "DataPropertyAtom" then .kwDataPropertyAtom
      else .none
    | 17 =>
      if w == "DataPropertyRange" then .kwDataPropertyRange
      else if w == "DataAllValuesFrom" then .kwDataAllValuesFrom
      else .none
    | 18 =>
      if w == "DataSomeValuesFrom" then .kwDataSomeValuesFrom
      else if w == "DataPropertyDomain" then .kwDataPropertyDomain
      else if w == "DataIntersectionOf" then .kwDataIntersectionOf
      else if w == "DataMinCardinality" then .kwDataMinCardinality
      else if w == "DataMaxCardinality" then .kwDataMaxCardinality
      else if w == "DatatypeDefinition" then .kwDatatypeDefinition
      else .none
    | 19 => if w == "DatatypeRestriction" then .kwDatatypeRestriction else .none
    | 20 =>
      if w == "DataExactCardinality" then .kwDataExactCardinality
      else if w == "DifferentIndividuals" then .kwDifferentIndividuals
      else .none
    | 21 => if w == "DataPropertyAssertion" then .kwDataPropertyAssertion else .none
    | 22 => if w == "DisjointDataProperties" then .kwDisjointDataProperties else .none
    | 24 =>
      if w == "DisjointObjectProperties" then .kwDisjointObjectProperties
      else if w == "DifferentIndividualsAtom" then .kwDifferentIndividualsAtom
      else .none
    | _ => .none
  | 0x45 =>
    match n with
    | 17 => if w == "EquivalentClasses" then .kwEquivalentClasses else .none
    | 24 => if w == "EquivalentDataProperties" then .kwEquivalentDataProperties else .none
    | 26 => if w == "EquivalentObjectProperties" then .kwEquivalentObjectProperties else .none
    | _ => .none
  | 0x46 =>
    match n with
    | 22 => if w == "FunctionalDataProperty" then .kwFunctionalDataProperty else .none
    | 24 => if w == "FunctionalObjectProperty" then .kwFunctionalObjectProperty else .none
    | _ => .none
  | 0x48 =>
    match n with
    | 4 => if w == "Head" then .kwHead else .none
    | 6 => if w == "HasKey" then .kwHasKey else .none
    | _ => .none
  | 0x49 =>
    match n with
    | 6 => if w == "Import" then .kwImport else .none
    | 23 => if w == "InverseObjectProperties" then .kwInverseObjectProperties else .none
    | 25 => if w == "IrreflexiveObjectProperty" then .kwIrreflexiveObjectProperty else .none
    | 31 => if w == "InverseFunctionalObjectProperty" then .kwInverseFunctionalObjectProperty else .none
    | _ => .none
  | 0x4E =>
    match n with
    | 15 => if w == "NamedIndividual" then .kwNamedIndividual else .none
    | 29 => if w == "NegativeDataPropertyAssertion" then .kwNegativeDataPropertyAssertion else .none
    | 31 => if w == "NegativeObjectPropertyAssertion" then .kwNegativeObjectPropertyAssertion else .none
    | _ => .none
  | 0x4F =>
    match n with
    | 8 => if w == "Ontology" then .kwOntology else .none
    | 11 => if w == "ObjectOneOf" then .kwObjectOneOf else .none
    | 13 =>
      if w == "ObjectUnionOf" then .kwObjectUnionOf
      else if w == "ObjectHasSelf" then .kwObjectHasSelf
      else .none
    | 14 =>
      if w == "ObjectProperty" then .kwObjectProperty
      else if w == "ObjectHasValue" then .kwObjectHasValue
      else .none
    | 15 => if w == "ObjectInverseOf" then .kwObjectInverseOf else .none
    | 18 =>
      if w == "ObjectComplementOf" then .kwObjectComplementOf
      else if w == "ObjectPropertyAtom" then .kwObjectPropertyAtom
      else .none
    | 19 =>
      if w == "ObjectAllValuesFrom" then .kwObjectAllValuesFrom
      else if w == "ObjectPropertyRange" then .kwObjectPropertyRange
      else if w == "ObjectPropertyChain" then .kwObjectPropertyChain
      else .none
    | 20 =>
      if w == "ObjectSomeValuesFrom" then .kwObjectSomeValuesFrom
      else if w == "ObjectIntersectionOf" then .kwObjectIntersectionOf
      else if w == "ObjectPropertyDomain" then .kwObjectPropertyDomain
      else if w == "ObjectMinCardinality" then .kwObjectMinCardinality
      else if w == "ObjectMaxCardinality" then .kwObjectMaxCardinality
      else .none
    | 22 => if w == "ObjectExactCardinality" then .kwObjectExactCardinality else .none
    | 23 => if w == "ObjectPropertyAssertion" then .kwObjectPropertyAssertion else .none
    | _ => .none
  | 0x50 => if n == 6 && (w == "Prefix") then .kwPrefix else .none
  | 0x52 => if n == 23 && (w == "ReflexiveObjectProperty") then .kwReflexiveObjectProperty else .none
  | 0x53 =>
    match n with
    | 10 => if w == "SubClassOf" then .kwSubClassOf else .none
    | 14 => if w == "SameIndividual" then .kwSameIndividual else .none
    | 17 => if w == "SubDataPropertyOf" then .kwSubDataPropertyOf else .none
    | 18 => if w == "SameIndividualAtom" then .kwSameIndividualAtom else .none
    | 19 => if w == "SubObjectPropertyOf" then .kwSubObjectPropertyOf else .none
    | 23 =>
      if w == "SubAnnotationPropertyOf" then .kwSubAnnotationPropertyOf
      else if w == "SymmetricObjectProperty" then .kwSymmetricObjectProperty
      else .none
    | _ => .none
  | 0x54 => if n == 24 && (w == "TransitiveObjectProperty") then .kwTransitiveObjectProperty else .none
  | 0x56 => if n == 8 && (w == "Variable") then .kwVariable else .none
  | _ => .none

private theorem matchKeywordStr_eq_pure (w : String) :
    matchKeywordStr w = matchKeywordStrPure w := by
  unfold matchKeywordStr matchKeywordRange matchKeywordStrPure
  dsimp only
  simp only [Nat.sub_zero, rangeEqLitFast_self]
  rfl

theorem kwTagToString_spec (k : KwTag) (w : String) (h : kwTagToString k = some w) :
    isKeyword w = true ∧ stringToKwTag w = k ∧ matchKeywordStr w = k ∧ k ≠ .none := by
  cases k with
  | none => cases h
  | _ =>
    simp only [kwTagToString, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, ?_, fun hc => by cases hc⟩
    rw [matchKeywordStr_eq_pure]; rfl

theorem isKeyword_iff_exists_kwTag (w : String) :
    isKeyword w = true ↔ ∃ k : KwTag, kwTagToString k = some w := by
  constructor
  · intro h
    refine ⟨stringToKwTag w, ?_⟩
    unfold isKeyword at h
    split at h
    all_goals first | rfl | cases h
  · rintro ⟨k, hk⟩
    exact (kwTagToString_spec k w hk).1

theorem stringToKwTag_eq_of_not_keyword {w : String} (h : isKeyword w = false) :
    stringToKwTag w = .none := by
  unfold stringToKwTag
  split
  all_goals (first | rfl | cases h)

theorem stringToKwTag_ne_none_iff (w : String) :
    (stringToKwTag w != .none) = isKeyword w := by
  cases h : isKeyword w
  · rw [stringToKwTag_eq_of_not_keyword h]; rfl
  · obtain ⟨k, hk⟩ := (isKeyword_iff_exists_kwTag w).mp h
    have ⟨_, hst, _, hne⟩ := kwTagToString_spec k w hk
    rw [hst]
    cases k with
    | none => exact False.elim (hne rfl)
    | _ => rfl

theorem kwTagToString_stringToKwTag (w : String) :
    kwTagToString (stringToKwTag w) = if isKeyword w then some w else none := by
  cases h : isKeyword w
  · rw [stringToKwTag_eq_of_not_keyword h]; rfl
  · obtain ⟨k, hk⟩ := (isKeyword_iff_exists_kwTag w).mp h
    have ⟨_, hst, _, _⟩ := kwTagToString_spec k w hk
    rw [hst, hk]; rfl

private theorem matchKeywordRange_eq_matchKeywordStr {s : String} {p1 p2 len : Nat}
    {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    matchKeywordRange s p1 p2 = matchKeywordStr (String.ofList mid) := by
  have hp2 := atSlice_pos_eq_of_suffix h1 h2
  have hsub : p2 - p1 = (String.ofList mid).utf8ByteSize := by
    change p2 - p1 = charsBytes mid; omega
  have hfull := atSlice_full (String.ofList mid)
  rw [String.toList_ofList] at hfull
  have hre : ∀ lit, rangeEqLitFast s p1 p2 lit =
      rangeEqLitFast (String.ofList mid) 0 (String.ofList mid).utf8ByteSize lit := by
    intro lit
    rw [rangeEqLitFast_iff h1 h2]
    have hfull' : AtSlice (String.ofList mid) 0 (String.ofList mid).utf8ByteSize (mid ++ []) := by
      simpa using hfull
    have hend : AtSlice (String.ofList mid) (String.ofList mid).utf8ByteSize
        (String.ofList mid).utf8ByteSize [] := by
      have := atSlice_append_split hfull'
      simpa [charsBytes] using this
    rw [rangeEqLitFast_iff hfull' hend]
  cases mid with
  | nil =>
    simp only [charsBytes_nil, Nat.add_zero] at hp2
    unfold matchKeywordStr matchKeywordRange
    have h0 : p2 - p1 = 0 := by omega
    have h0' : (String.ofList []).utf8ByteSize - 0 = 0 := by decide
    have hb0 : byteAt (String.ofList []) 0 = 0 := by decide
    simp only [h0, h0', hb0]
    have hnone : ∀ b : UInt8,
        (match b with
         | 0x41 => match (0 : Nat) with
           | 10 => if rangeEqLitFast s p1 p2 "Annotation" then KwTag.kwAnnotation else .none
           | 18 => if rangeEqLitFast s p1 p2 "AnnotationProperty" then .kwAnnotationProperty else .none
           | 19 => if rangeEqLitFast s p1 p2 "AnnotationAssertion" then .kwAnnotationAssertion else .none
           | 23 => if rangeEqLitFast s p1 p2 "AnnotationPropertyRange" then .kwAnnotationPropertyRange else .none
           | 24 =>
             if rangeEqLitFast s p1 p2 "AnnotationPropertyDomain" then .kwAnnotationPropertyDomain
             else if rangeEqLitFast s p1 p2 "AsymmetricObjectProperty" then .kwAsymmetricObjectProperty
             else .none
           | _ => .none
         | 0x42 => match (0 : Nat) with
           | 4 => if rangeEqLitFast s p1 p2 "Body" then .kwBody else .none
           | 11 => if rangeEqLitFast s p1 p2 "BuiltInAtom" then .kwBuiltInAtom else .none
           | _ => .none
         | 0x43 => match (0 : Nat) with
           | 5 => if rangeEqLitFast s p1 p2 "Class" then .kwClass else .none
           | 9 => if rangeEqLitFast s p1 p2 "ClassAtom" then .kwClassAtom else .none
           | 14 => if rangeEqLitFast s p1 p2 "ClassAssertion" then .kwClassAssertion else .none
           | _ => .none
         | 0x44 => match (0 : Nat) with
           | 8 => if rangeEqLitFast s p1 p2 "Datatype" then .kwDatatype else .none
           | 9 => if rangeEqLitFast s p1 p2 "DataOneOf" then .kwDataOneOf else .none
           | 10 => if rangeEqLitFast s p1 p2 "DLSafeRule" then .kwDLSafeRule else .none
           | 11 =>
             if rangeEqLitFast s p1 p2 "Declaration" then .kwDeclaration
             else if rangeEqLitFast s p1 p2 "DataUnionOf" then .kwDataUnionOf
             else .none
           | 12 =>
             if rangeEqLitFast s p1 p2 "DataProperty" then .kwDataProperty
             else if rangeEqLitFast s p1 p2 "DataHasValue" then .kwDataHasValue
             else .none
           | 13 =>
             if rangeEqLitFast s p1 p2 "DisjointUnion" then .kwDisjointUnion
             else if rangeEqLitFast s p1 p2 "DataRangeAtom" then .kwDataRangeAtom
             else .none
           | 15 => if rangeEqLitFast s p1 p2 "DisjointClasses" then .kwDisjointClasses else .none
           | 16 =>
             if rangeEqLitFast s p1 p2 "DataComplementOf" then .kwDataComplementOf
             else if rangeEqLitFast s p1 p2 "DataPropertyAtom" then .kwDataPropertyAtom
             else .none
           | 17 =>
             if rangeEqLitFast s p1 p2 "DataPropertyRange" then .kwDataPropertyRange
             else if rangeEqLitFast s p1 p2 "DataAllValuesFrom" then .kwDataAllValuesFrom
             else .none
           | 18 =>
             if rangeEqLitFast s p1 p2 "DataSomeValuesFrom" then .kwDataSomeValuesFrom
             else if rangeEqLitFast s p1 p2 "DataPropertyDomain" then .kwDataPropertyDomain
             else if rangeEqLitFast s p1 p2 "DataIntersectionOf" then .kwDataIntersectionOf
             else if rangeEqLitFast s p1 p2 "DataMinCardinality" then .kwDataMinCardinality
             else if rangeEqLitFast s p1 p2 "DataMaxCardinality" then .kwDataMaxCardinality
             else if rangeEqLitFast s p1 p2 "DatatypeDefinition" then .kwDatatypeDefinition
             else .none
           | 19 => if rangeEqLitFast s p1 p2 "DatatypeRestriction" then .kwDatatypeRestriction else .none
           | 20 =>
             if rangeEqLitFast s p1 p2 "DataExactCardinality" then .kwDataExactCardinality
             else if rangeEqLitFast s p1 p2 "DifferentIndividuals" then .kwDifferentIndividuals
             else .none
           | 21 => if rangeEqLitFast s p1 p2 "DataPropertyAssertion" then .kwDataPropertyAssertion else .none
           | 22 => if rangeEqLitFast s p1 p2 "DisjointDataProperties" then .kwDisjointDataProperties else .none
           | 24 =>
             if rangeEqLitFast s p1 p2 "DisjointObjectProperties" then .kwDisjointObjectProperties
             else if rangeEqLitFast s p1 p2 "DifferentIndividualsAtom" then .kwDifferentIndividualsAtom
             else .none
           | _ => .none
         | 0x45 => match (0 : Nat) with
           | 17 => if rangeEqLitFast s p1 p2 "EquivalentClasses" then .kwEquivalentClasses else .none
           | 24 => if rangeEqLitFast s p1 p2 "EquivalentDataProperties" then .kwEquivalentDataProperties else .none
           | 26 => if rangeEqLitFast s p1 p2 "EquivalentObjectProperties" then .kwEquivalentObjectProperties else .none
           | _ => .none
         | 0x46 => match (0 : Nat) with
           | 22 => if rangeEqLitFast s p1 p2 "FunctionalDataProperty" then .kwFunctionalDataProperty else .none
           | 24 => if rangeEqLitFast s p1 p2 "FunctionalObjectProperty" then .kwFunctionalObjectProperty else .none
           | _ => .none
         | 0x48 => match (0 : Nat) with
           | 4 => if rangeEqLitFast s p1 p2 "Head" then .kwHead else .none
           | 6 => if rangeEqLitFast s p1 p2 "HasKey" then .kwHasKey else .none
           | _ => .none
         | 0x49 => match (0 : Nat) with
           | 6 => if rangeEqLitFast s p1 p2 "Import" then .kwImport else .none
           | 23 => if rangeEqLitFast s p1 p2 "InverseObjectProperties" then .kwInverseObjectProperties else .none
           | 25 => if rangeEqLitFast s p1 p2 "IrreflexiveObjectProperty" then .kwIrreflexiveObjectProperty else .none
           | 31 => if rangeEqLitFast s p1 p2 "InverseFunctionalObjectProperty" then .kwInverseFunctionalObjectProperty else .none
           | _ => .none
         | 0x4E => match (0 : Nat) with
           | 15 => if rangeEqLitFast s p1 p2 "NamedIndividual" then .kwNamedIndividual else .none
           | 29 => if rangeEqLitFast s p1 p2 "NegativeDataPropertyAssertion" then .kwNegativeDataPropertyAssertion else .none
           | 31 => if rangeEqLitFast s p1 p2 "NegativeObjectPropertyAssertion" then .kwNegativeObjectPropertyAssertion else .none
           | _ => .none
         | 0x4F => match (0 : Nat) with
           | 8 => if rangeEqLitFast s p1 p2 "Ontology" then .kwOntology else .none
           | 11 => if rangeEqLitFast s p1 p2 "ObjectOneOf" then .kwObjectOneOf else .none
           | 13 =>
             if rangeEqLitFast s p1 p2 "ObjectUnionOf" then .kwObjectUnionOf
             else if rangeEqLitFast s p1 p2 "ObjectHasSelf" then .kwObjectHasSelf
             else .none
           | 14 =>
             if rangeEqLitFast s p1 p2 "ObjectProperty" then .kwObjectProperty
             else if rangeEqLitFast s p1 p2 "ObjectHasValue" then .kwObjectHasValue
             else .none
           | 15 => if rangeEqLitFast s p1 p2 "ObjectInverseOf" then .kwObjectInverseOf else .none
           | 18 =>
             if rangeEqLitFast s p1 p2 "ObjectComplementOf" then .kwObjectComplementOf
             else if rangeEqLitFast s p1 p2 "ObjectPropertyAtom" then .kwObjectPropertyAtom
             else .none
           | 19 =>
             if rangeEqLitFast s p1 p2 "ObjectAllValuesFrom" then .kwObjectAllValuesFrom
             else if rangeEqLitFast s p1 p2 "ObjectPropertyRange" then .kwObjectPropertyRange
             else if rangeEqLitFast s p1 p2 "ObjectPropertyChain" then .kwObjectPropertyChain
             else .none
           | 20 =>
             if rangeEqLitFast s p1 p2 "ObjectSomeValuesFrom" then .kwObjectSomeValuesFrom
             else if rangeEqLitFast s p1 p2 "ObjectIntersectionOf" then .kwObjectIntersectionOf
             else if rangeEqLitFast s p1 p2 "ObjectPropertyDomain" then .kwObjectPropertyDomain
             else if rangeEqLitFast s p1 p2 "ObjectMinCardinality" then .kwObjectMinCardinality
             else if rangeEqLitFast s p1 p2 "ObjectMaxCardinality" then .kwObjectMaxCardinality
             else .none
           | 22 => if rangeEqLitFast s p1 p2 "ObjectExactCardinality" then .kwObjectExactCardinality else .none
           | 23 => if rangeEqLitFast s p1 p2 "ObjectPropertyAssertion" then .kwObjectPropertyAssertion else .none
           | _ => .none
         | 0x50 => if (0 : Nat) == 6 && rangeEqLitFast s p1 p2 "Prefix" then .kwPrefix else .none
         | 0x52 => if (0 : Nat) == 23 && rangeEqLitFast s p1 p2 "ReflexiveObjectProperty" then .kwReflexiveObjectProperty else .none
         | 0x53 => match (0 : Nat) with
           | 10 => if rangeEqLitFast s p1 p2 "SubClassOf" then .kwSubClassOf else .none
           | 14 => if rangeEqLitFast s p1 p2 "SameIndividual" then .kwSameIndividual else .none
           | 17 => if rangeEqLitFast s p1 p2 "SubDataPropertyOf" then .kwSubDataPropertyOf else .none
           | 18 => if rangeEqLitFast s p1 p2 "SameIndividualAtom" then .kwSameIndividualAtom else .none
           | 19 => if rangeEqLitFast s p1 p2 "SubObjectPropertyOf" then .kwSubObjectPropertyOf else .none
           | 23 =>
             if rangeEqLitFast s p1 p2 "SubAnnotationPropertyOf" then .kwSubAnnotationPropertyOf
             else if rangeEqLitFast s p1 p2 "SymmetricObjectProperty" then .kwSymmetricObjectProperty
             else .none
           | _ => .none
         | 0x54 => if (0 : Nat) == 24 && rangeEqLitFast s p1 p2 "TransitiveObjectProperty" then .kwTransitiveObjectProperty else .none
         | 0x56 => if (0 : Nat) == 8 && rangeEqLitFast s p1 p2 "Variable" then .kwVariable else .none
         | _ => .none) = .none := by
      intro b; split <;> rfl
    exact hnone (byteAt s p1)
  | cons c rest =>
    have hb0 : byteAt s p1 = byteAt (String.ofList (c :: rest)) 0 := by
      have hsub1 := atSlice_sub h1 h2
      rw [atSlice_cons_byteAt hsub1, atSlice_cons_byteAt hfull,
          atSlice_cons_getUTF8Byte_eq hsub1, atSlice_cons_getUTF8Byte_eq hfull]
    unfold matchKeywordStr matchKeywordRange
    simp only [hsub, Nat.sub_zero, hb0, hre]

private theorem matchKeywordStr_eq_none_of_not_keyword {w : String} (h : isKeyword w = false) :
    matchKeywordStr w = .none := by
  have hne : matchKeywordStr w ≠ .none → False := by
    intro hnn
    unfold matchKeywordStr matchKeywordRange at hnn
    simp only [rangeEqLitFast_self] at hnn
    split at hnn <;>
      (try split at hnn) <;>
      (repeat' split at hnn)
    all_goals first
      | exact hnn rfl
      | (rename_i hc; have heq := beq_iff_eq.mp hc; subst heq; cases h)
      | (rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨_, heq⟩; subst heq; cases h)
  cases hm : matchKeywordStr w with
  | none => rfl
  | _ => exact False.elim (hne (by rw [hm]; intro hc; cases hc))

theorem matchKeywordRange_eq_stringToKwTag {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    matchKeywordRange s p1 p2 = stringToKwTag (String.ofList mid) := by
  rw [matchKeywordRange_eq_matchKeywordStr h1 h2]
  cases h : isKeyword (String.ofList mid)
  · rw [matchKeywordStr_eq_none_of_not_keyword h, stringToKwTag_eq_of_not_keyword h]
  · obtain ⟨k, hk⟩ := (isKeyword_iff_exists_kwTag _).mp h
    have ⟨_, hst, hms, _⟩ := kwTagToString_spec k _ hk
    rw [hst, hms]

theorem allDigitsRangeGo_eq {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    allDigitsRangeGo s p1 p2 = mid.all isAsciiDigit := by
  induction mid generalizing p1 with
  | nil =>
    have hp := atSlice_pos_eq_of_suffix h1 h2
    simp only [charsBytes_nil, Nat.add_zero] at hp
    subst hp
    rw [allDigitsRangeGo, dite_eq_right (by omega)]; rfl
  | cons c rest ih =>
    have hlt : p1 < p2 := atSlice_cons_lt (atSlice_sub h1 h2)
    rw [allDigitsRangeGo, dite_eq_left hlt]
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii h1 ha
      rw [hb, isAsciiDigitByte_eq_isAsciiDigit ha]
      cases hd : isAsciiDigit c
      · simp [List.all_cons, hd]
      · simp [List.all_cons, hd, ih hnext]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byteAt_nonAscii h1 hna
      have hbd : isAsciiDigitByte (byteAt s p1) = false := by
        have h := for_all_u8 (fun x => !(x >= 0x80) || !isAsciiDigitByte x)
          (by decide) (by decide) (byteAt s p1)
        have hge' : byteAt s p1 >= 0x80 := UInt8.le_iff_toNat_le.mpr hge
        simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
        exact h
      have hcd : isAsciiDigit c = false := by
        unfold isAsciiDigit
        apply Bool.eq_false_iff.mpr
        intro hand
        have hle' : c ≤ '9' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hand).2
        have : c.toNat ≤ '9'.toNat := Char.le_def.mp hle'
        have : '9'.toNat = 57 := by decide
        omega
      simp [hbd, hcd]

theorem allDigitsRange_eq {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    allDigitsRange s p1 p2 = (!mid.isEmpty && mid.all isAsciiDigit) := by
  unfold allDigitsRange
  rw [allDigitsRangeGo_eq h1 h2]
  cases mid with
  | nil =>
    have hp := atSlice_pos_eq_of_suffix h1 h2
    simp only [charsBytes_nil, Nat.add_zero] at hp
    subst hp; simp
  | cons c rest =>
    have hlt : p1 < p2 := atSlice_cons_lt (atSlice_sub h1 h2)
    simp [hlt]

theorem parseNatRangeGo_eq {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail)
    (hdig : mid.all isAsciiDigit = true) (acc : Nat) :
    parseNatRangeGo s p2 p1 acc = digitsToNatGo acc mid := by
  induction mid generalizing p1 acc with
  | nil =>
    have hp := atSlice_pos_eq_of_suffix h1 h2
    simp only [charsBytes_nil, Nat.add_zero] at hp
    subst hp
    rw [parseNatRangeGo, dite_eq_right (by omega)]; rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hdig
    have hlt : p1 < p2 := atSlice_cons_lt (atSlice_sub h1 h2)
    have ha : c.toNat < 0x80 := by
      unfold isAsciiDigit at hdig
      have h1' := hdig.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
      change 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 at h1'
      omega
    have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii h1 ha
    rw [parseNatRangeGo, dite_eq_left hlt, hb, ascii_byte_toNat ha]
    exact ih hnext hdig.2 _

theorem parseNatRange_eq {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail)
    (hdig : mid.all isAsciiDigit = true) :
    parseNatRange s p1 p2 = digitsToNat mid :=
  parseNatRangeGo_eq h1 h2 hdig 0

private theorem isPNPrefixRange_go_eq {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) (lastDot : Bool) :
    isPNPrefixRange.go s p2 p1 lastDot =
      match mid with
      | [] => !lastDot
      | _ => isPNPrefixTail mid := by
  induction mid generalizing p1 lastDot with
  | nil =>
    have hp := atSlice_pos_eq_of_suffix h1 h2
    simp only [charsBytes_nil, Nat.add_zero] at hp
    subst hp
    rw [isPNPrefixRange.go, dite_eq_right (by omega)]
  | cons c rest ih =>
    have hlt : p1 < p2 := atSlice_cons_lt (atSlice_sub h1 h2)
    rw [isPNPrefixRange.go, dite_eq_left hlt]
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii h1 ha
      dsimp only
      rw [hb]
      have hblt : UInt8.ofNat c.toNat < 0x80 :=
        UInt8.lt_iff_toNat_lt.mpr (by rw [ascii_byte_toNat ha]; exact ha)
      rw [ite_eq_left hblt]
      have hdot : (UInt8.ofNat c.toNat == 0x2E) = (c == '.') :=
        beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x2E) == (x == '.'))
          (by decide) c ha)
      rw [hdot, isAsciiPNCharsByte_eq_isPNChars ha]
      by_cases hcd : (c == '.') = true
      · rw [ite_eq_left hcd, ih hnext true]
        cases rest with
        | nil =>
          have hce : c = '.' := beq_iff_eq.mp hcd
          subst hce; rfl
        | cons d ds =>
          simp [isPNPrefixTail, hcd]
      · rw [ite_eq_right (fun hc => False.elim (hcd hc))]
        by_cases hpn : isPNChars c = true
        · rw [ite_eq_left hpn, ih hnext false]
          cases rest <;> simp [isPNPrefixTail, hpn]
        · rw [ite_eq_right (fun hc => False.elim (hpn hc))]
          have hpnf : isPNChars c = false := Bool.eq_false_iff.mpr hpn
          have hcdf : (c == '.') = false := Bool.eq_false_iff.mpr hcd
          cases rest <;> simp [isPNPrefixTail, hpnf, hcdf]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byteAt_nonAscii h1 hna
      have hblt : ¬ byteAt s p1 < 0x80 := fun hc => by
        have hlt' : (byteAt s p1).toNat < (0x80 : UInt8).toNat := UInt8.lt_iff_toNat_lt.mp hc
        have : (0x80 : UInt8).toNat = 128 := by decide
        omega
      dsimp only
      rw [ite_eq_right (fun hc => False.elim (hblt hc))]
      have hget := atSlice_cons_get h1
      have ⟨hnextIdx, hnext⟩ := atSlice_cons_next h1
      rw [hget, hnextIdx]
      have hndot : (c == '.') = false :=
        beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
      by_cases hpn : isPNChars c = true
      · rw [ite_eq_left hpn, ih hnext false]
        cases rest <;> simp [isPNPrefixTail, hpn]
      · rw [ite_eq_right (fun hc => False.elim (hpn hc))]
        have hpnf : isPNChars c = false := Bool.eq_false_iff.mpr hpn
        cases rest <;> simp [isPNPrefixTail, hpnf, hndot]

theorem isPNPrefixRange_eq {s : String} {p1 p2 len : Nat} {mid tail : List Char}
    (h1 : AtSlice s p1 len (mid ++ tail)) (h2 : AtSlice s p2 len tail) :
    isPNPrefixRange s p1 p2 = isPNPrefixChars mid := by
  unfold isPNPrefixRange
  cases mid with
  | nil =>
    have hp := atSlice_pos_eq_of_suffix h1 h2
    simp only [charsBytes_nil, Nat.add_zero] at hp
    subst hp; simp [isPNPrefixChars]
  | cons c rest =>
    have hlt : p1 < p2 := atSlice_cons_lt (atSlice_sub h1 h2)
    rw [ite_eq_right (by omega)]
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii h1 ha
      dsimp only
      rw [hb]
      have hblt : UInt8.ofNat c.toNat < 0x80 :=
        UInt8.lt_iff_toNat_lt.mpr (by rw [ascii_byte_toNat ha]; exact ha)
      rw [ite_eq_left hblt, isAsciiAlphaByte_eq_isAsciiAlpha ha, isPNPrefixChars,
          isPNCharsBase_ascii ha]
      by_cases hal : isAsciiAlpha c = true
      · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        rw [isPNPrefixRange_go_eq hnext h2 false]
        cases rest <;> simp [isPNPrefixTail]
      · simp [hal]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byteAt_nonAscii h1 hna
      have hblt : ¬ byteAt s p1 < 0x80 := fun hc => by
        have hlt' : (byteAt s p1).toNat < (0x80 : UInt8).toNat := UInt8.lt_iff_toNat_lt.mp hc
        have : (0x80 : UInt8).toNat = 128 := by decide
        omega
      dsimp only
      rw [ite_eq_right (fun hc => False.elim (hblt hc))]
      rw [atSlice_cons_get h1, (atSlice_cons_next h1).1, isPNPrefixChars]
      by_cases hpb : isPNCharsBase c = true
      · simp only [hpb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        rw [isPNPrefixRange_go_eq (atSlice_cons_next h1).2 h2 false]
        cases rest <;> simp [isPNPrefixTail]
      · simp [hpb]

/-- Character-level specification of string escape decoding (dropping `\` before `\"` and `\\`). -/
def decodeEscChars : List Char → List Char
  | [] => []
  | '\\' :: '"' :: rest => '"' :: decodeEscChars rest
  | '\\' :: '\\' :: rest => '\\' :: decodeEscChars rest
  | c :: rest => c :: decodeEscChars rest

/-- Validated string body: every `\` is immediately followed by `"` or `\`, and no unescaped `"`. -/
inductive ValidStrBody : Bool → List Char → Prop where
  | nil : ValidStrBody false []
  | escQuote {b cs} : ValidStrBody b cs → ValidStrBody true ('\\' :: '"' :: cs)
  | escSlash {b cs} : ValidStrBody b cs → ValidStrBody true ('\\' :: '\\' :: cs)
  | char {b c cs} : c ≠ '"' → c ≠ '\\' → ValidStrBody b cs → ValidStrBody b (c :: cs)

private theorem decodeEscChars_cons_ne {c : Char} {cs : List Char} (h : c ≠ '\\') :
    decodeEscChars (c :: cs) = c :: decodeEscChars cs := by
  conv => lhs; unfold decodeEscChars
  split
  · rename_i heq; cases heq
  · rename_i rest heq; injection heq with h1; exact False.elim (h h1)
  · rename_i rest heq; injection heq with h1; exact False.elim (h h1)
  · rename_i c' rest' _ _ heq; injection heq with h1 h2; subst h1; subst h2; rfl

private theorem decodeStrGo_eq_of_valid {s : String} {stop len : Nat}
    {pre mid tail : List Char} {p segStart : Nat} {hasEsc : Bool}
    (hseg : AtSlice s segStart len ((pre ++ mid) ++ tail))
    (hp : AtSlice s p len (mid ++ tail))
    (hstop : AtSlice s stop len tail)
    (hpre_no_bs : ∀ c ∈ pre, c ≠ '\\')
    (hmid : ValidStrBody hasEsc mid)
    (out : String) :
    decodeStrGo s stop p segStart out =
      out ++ String.ofList pre ++ String.ofList (decodeEscChars mid) := by
  induction hmid generalizing pre p segStart out with
  | nil =>
    have hp_eq := atSlice_pos_eq_of_suffix hp hstop
    simp only [charsBytes_nil, Nat.add_zero] at hp_eq
    subst stop
    rw [decodeStrGo, dite_eq_right (by omega)]
    cases pre with
    | nil =>
      have hseg_eq := atSlice_pos_eq_of_suffix (mid := []) (by simpa using hseg) hstop
      simp only [charsBytes_nil, Nat.add_zero] at hseg_eq
      subst hseg_eq
      simp [decodeEscChars]
    | cons a as =>
      have hlt : segStart < p := by
        have hseg' : AtSlice s segStart len ((a :: as) ++ tail) := by simpa using hseg
        exact atSlice_cons_lt (atSlice_sub hseg' hstop)
      rw [ite_eq_left hlt]
      have hex : rawExtract s segStart p = String.ofList (a :: as) :=
        atSlice_rawExtract (by simpa using hseg) hstop
      simp [hex, decodeEscChars]
  | @escQuote b cs hcs ih =>
    have hlt : p < stop := atSlice_cons_lt (atSlice_sub hp hstop)
    have ⟨hbs, _, hp1⟩ := atSlice_cons_byteAt_ascii hp (by decide)
    have hlt2 : p + 1 < stop := atSlice_cons_lt (atSlice_sub hp1 hstop)
    have ⟨_, _, hp2⟩ := atSlice_cons_byteAt_ascii hp1 (by decide)
    rw [decodeStrGo, dite_eq_left hlt, hbs]
    have hcond : ((UInt8.ofNat '\\'.toNat == 0x5C) && decide (p + 1 < stop)) = true := by
      simp [hlt2]
    rw [ite_eq_left hcond]
    dsimp only
    have hseg_raw : (if p > segStart then out ++ rawExtract s segStart p else out) =
                    out ++ String.ofList pre := by
      cases pre with
      | nil =>
        have hpeq := atSlice_pos_eq_of_suffix (mid := []) hseg hp
        simp only [charsBytes_nil, Nat.add_zero] at hpeq
        subst hpeq; simp
      | cons a as =>
        have hseg' : AtSlice s segStart len ((a :: as) ++ ('\\' :: '"' :: cs ++ tail)) := by
          simpa [List.append_assoc] using hseg
        have hlt_sp : segStart < p := atSlice_cons_lt (atSlice_sub hseg' hp)
        rw [ite_eq_left hlt_sp, atSlice_rawExtract hseg' hp]
    have hq_raw : rawExtract s (p + 1) (p + 2) = String.ofList ['"'] := by
      have hp1' : AtSlice s (p + 1) len (['"'] ++ (cs ++ tail)) := by simpa using hp1
      exact atSlice_rawExtract hp1' hp2
    rw [hseg_raw, hq_raw]
    have hih := ih (pre := []) (p := p + 2) (segStart := p + 2)
      (by simpa using hp2) hp2 (by simp) (out ++ String.ofList pre ++ String.ofList ['"'])
    rw [hih]
    have hcat : String.ofList ['"'] ++ String.ofList (decodeEscChars cs) =
                String.ofList ('"' :: decodeEscChars cs) := by
      rw [← String.ofList_append]; rfl
    have hdec : decodeEscChars ('\\' :: '"' :: cs) = '"' :: decodeEscChars cs := rfl
    rw [hdec, ← hcat]
    simp only [String.ofList_nil, String.append_empty, String.append_assoc]
  | @escSlash b cs hcs ih =>
    have hlt : p < stop := atSlice_cons_lt (atSlice_sub hp hstop)
    have ⟨hbs, _, hp1⟩ := atSlice_cons_byteAt_ascii hp (by decide)
    have hlt2 : p + 1 < stop := atSlice_cons_lt (atSlice_sub hp1 hstop)
    have ⟨_, _, hp2⟩ := atSlice_cons_byteAt_ascii hp1 (by decide)
    rw [decodeStrGo, dite_eq_left hlt, hbs]
    have hcond : ((UInt8.ofNat '\\'.toNat == 0x5C) && decide (p + 1 < stop)) = true := by
      simp [hlt2]
    rw [ite_eq_left hcond]
    dsimp only
    have hseg_raw : (if p > segStart then out ++ rawExtract s segStart p else out) =
                    out ++ String.ofList pre := by
      cases pre with
      | nil =>
        have hpeq := atSlice_pos_eq_of_suffix (mid := []) hseg hp
        simp only [charsBytes_nil, Nat.add_zero] at hpeq
        subst hpeq; simp
      | cons a as =>
        have hseg' : AtSlice s segStart len ((a :: as) ++ ('\\' :: '\\' :: cs ++ tail)) := by
          simpa [List.append_assoc] using hseg
        have hlt_sp : segStart < p := atSlice_cons_lt (atSlice_sub hseg' hp)
        rw [ite_eq_left hlt_sp, atSlice_rawExtract hseg' hp]
    have hq_raw : rawExtract s (p + 1) (p + 2) = String.ofList ['\\'] := by
      have hp1' : AtSlice s (p + 1) len (['\\'] ++ (cs ++ tail)) := by simpa using hp1
      exact atSlice_rawExtract hp1' hp2
    rw [hseg_raw, hq_raw]
    have hih := ih (pre := []) (p := p + 2) (segStart := p + 2)
      (by simpa using hp2) hp2 (by simp) (out ++ String.ofList pre ++ String.ofList ['\\'])
    rw [hih]
    have hcat : String.ofList ['\\'] ++ String.ofList (decodeEscChars cs) =
                String.ofList ('\\' :: decodeEscChars cs) := by
      rw [← String.ofList_append]; rfl
    have hdec : decodeEscChars ('\\' :: '\\' :: cs) = '\\' :: decodeEscChars cs := rfl
    rw [hdec, ← hcat]
    simp only [String.ofList_nil, String.append_empty, String.append_assoc]
  | @char b c cs hnq hnbs hcs ih =>
    have hseg' : AtSlice s segStart len (((pre ++ [c]) ++ cs) ++ tail) := by
      simpa [List.append_assoc] using hseg
    have hpre' : ∀ x ∈ pre ++ [c], x ≠ '\\' := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hpre_no_bs x hx
      · exact hnbs
    have hstep_multi : ∀ (k : Nat) (hk : k ≤ c.utf8Size),
        decodeStrGo s stop (p + (c.utf8Size - k)) segStart out =
        decodeStrGo s stop (p + c.utf8Size) segStart out := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k' ihk =>
        intro hk
        have hlt_p : p + (c.utf8Size - (k' + 1)) < stop := by
          have hb1 := atSlice_bounds (atSlice_sub hp hstop)
          simp only [charsBytes_cons] at hb1
          omega
        have hlt_bs : p + (c.utf8Size - (k' + 1)) < s.utf8ByteSize := by
          have ⟨_, hstop_le, hlen_le⟩ := atSlice_bounds hstop
          omega
        have hnot5c : byteAt s (p + (c.utf8Size - (k' + 1))) ≠ 0x5C := by
          unfold byteAt; rw [dite_eq_left hlt_bs]
          by_cases ha : c.toNat < 0x80
          · have ⟨hb, hsz, _⟩ := atSlice_cons_byte_ascii hp (atSlice_cons_lt_byteSize hp) ha
            have hk0 : c.utf8Size - (k' + 1) = 0 := by omega
            simp only [hk0, Nat.add_zero]
            rw [hb]
            intro heq
            have htn := congrArg UInt8.toNat heq
            rw [ascii_byte_toNat ha] at htn
            exact hnbs (Char.ext (by
              apply UInt32.toNat_inj.mp
              change c.toNat = '\\'.toNat
              rw [htn]; decide))
          · have hna : 0x80 ≤ c.toNat := by omega
            have hge : 128 ≤ (s.getUTF8Byte ⟨p + (c.utf8Size - (k' + 1))⟩ hlt_bs).toNat := by
              rcases hp with ⟨pref, suf, hs, hpref, _⟩
              rw [String.getUTF8Byte_eq_getElem]
              have hba : s.toByteArray =
                  pref.utf8Encode ++ ([c].utf8Encode ++ (cs ++ tail ++ suf).utf8Encode) := by
                have hlist : s.toList = pref ++ c :: (cs ++ tail ++ suf) := by
                  simpa [List.append_assoc] using hs
                have hof := congrArg String.toByteArray (String.ofList_toList (s := s))
                rw [String.toByteArray_ofList, hlist] at hof
                rw [← hof, List.utf8Encode_append, List.utf8Encode_cons]
              have hps : pref.utf8Encode.size = p := by
                rw [← charsBytes_eq_utf8Encode_size, hpref]
              have hcsz : [c].utf8Encode.size = c.utf8Size := by
                rw [List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]
              have hget : ∀ (a b : ByteArray) (heq : a = b) (i : Nat)
                  (h1 : i < a.size) (h2 : i < b.size), a[i]'h1 = b[i]'h2 :=
                fun _ _ heq _ _ _ => by cases heq; rfl
              rw [hget _ _ hba (p + (c.utf8Size - (k' + 1)))
                  (by rw [String.size_toByteArray]; exact hlt_bs)
                  (by rw [← hba, String.size_toByteArray]; exact hlt_bs)]
              rw [ByteArray.getElem_append_right (by omega)]
              have hidx : p + (c.utf8Size - (k' + 1)) - pref.utf8Encode.size =
                          c.utf8Size - (k' + 1) := by omega
              simp only [hidx]
              rw [ByteArray.getElem_append_left (by omega)]
              have hmem : ([c].utf8Encode)[c.utf8Size - (k' + 1)]'(by omega) ∈
                          String.utf8EncodeChar c := by
                simp only [List.utf8Encode_singleton, List.getElem_toByteArray]
                exact List.getElem_mem _
              exact utf8EncodeChar_all_ge_128 hna _ hmem
            intro heq
            have htn := congrArg UInt8.toNat heq
            have h92 : (0x5C : UInt8).toNat = 92 := by decide
            omega
        rw [decodeStrGo, dite_eq_left hlt_p]
        have hcond : (byteAt s (p + (c.utf8Size - (k' + 1))) == 0x5C &&
                      decide (p + (c.utf8Size - (k' + 1)) + 1 < stop)) = false := by
          simp [hnot5c]
        rw [ite_eq_right (by simp [hcond])]
        have hstep1 : p + (c.utf8Size - (k' + 1)) + 1 = p + (c.utf8Size - k') := by omega
        rw [hstep1]
        exact ihk (by omega)
    have hskip := hstep_multi c.utf8Size (Nat.le_refl _)
    simp only [Nat.sub_self, Nat.add_zero] at hskip
    rw [hskip]
    have hnext := (atSlice_cons_next hp).2
    rw [ih hseg' hnext hpre' out, decodeEscChars_cons_ne hnbs]
    have hcat : String.ofList (pre ++ [c]) ++ String.ofList (decodeEscChars cs) =
                String.ofList pre ++ String.ofList (c :: decodeEscChars cs) := by
      rw [← String.ofList_append, ← String.ofList_append, List.append_assoc]; rfl
    rw [String.append_assoc, String.append_assoc, hcat]

theorem decodeEscChars_of_noEsc {cs : List Char} (h : ValidStrBody false cs) :
    decodeEscChars cs = cs := by
  generalize hb : false = b at h
  induction h with
  | nil => rfl
  | escQuote _ _ => cases hb
  | escSlash _ _ => cases hb
  | @char b' c cs' _ hnbs _ ih =>
    rw [decodeEscChars_cons_ne hnbs, ih hb]

theorem decodeStr_eq_of_valid {s : String} {len : Nat} {mid tail : List Char}
    {tok : TokSlice}
    (h1 : AtSlice s tok.start len (mid ++ tail)) (h2 : AtSlice s tok.stop len tail)
    (hval : ValidStrBody tok.hasEsc mid) :
    decodeStr s tok = String.ofList (decodeEscChars mid) := by
  unfold decodeStr
  cases he : tok.hasEsc
  · simp only [Bool.not_false, ↓reduceIte]
    rw [he] at hval
    rw [atSlice_rawExtract h1 h2, decodeEscChars_of_noEsc hval]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [he] at hval
    have hgo := decodeStrGo_eq_of_valid (pre := []) (by simpa using h1) h1 h2 (by simp) hval ""
    simpa using hgo

/-! ### 3.1 `splitPrefixFast` ↔ `splitFirstColon` -/

private theorem splitFirstColon_cons_ne {acc : List Char} {c : Char} {rest : List Char}
    (h : c ≠ ':') :
    splitFirstColon acc (c :: rest) = splitFirstColon (c :: acc) rest := by
  conv => lhs; unfold splitFirstColon
  split
  · rename_i heq; cases heq
  · rename_i _ heq; injection heq with h1; exact False.elim (h h1)
  · rename_i c' rest' _ heq; injection heq with h1 h2; subst h1; subst h2; rfl

private theorem splitFirstColon_acc (acc cs : List Char) :
    splitFirstColon acc cs =
      (splitFirstColon [] cs).map (fun (a, b) => (acc.reverse ++ a, b)) := by
  induction cs generalizing acc with
  | nil => simp [splitFirstColon]
  | cons c rest ih =>
    by_cases hc : c = ':'
    · subst hc; simp [splitFirstColon]
    · rw [splitFirstColon_cons_ne hc, splitFirstColon_cons_ne hc, ih (c :: acc), ih [c]]
      cases splitFirstColon [] rest <;> simp [List.append_assoc]

private theorem splitPrefixFastGo_eq {s : String} {p : Nat} {pre rest : List Char}
    (hs : AtSlice s 0 s.utf8ByteSize (pre ++ rest))
    (hp : AtSlice s p s.utf8ByteSize rest)
    (hpre : ∀ c ∈ pre, c ≠ ':') :
    splitPrefixFastGo s s.utf8ByteSize p =
      (splitFirstColon [] rest).map (fun (a, b) =>
        (String.ofList (pre ++ a), String.ofList b)) := by
  induction rest generalizing pre p with
  | nil =>
    have hp_eq := (atSlice_nil_iff hp).mp rfl
    subst hp_eq
    rw [splitPrefixFastGo, dite_eq_right (by omega)]
    rfl
  | cons c tl ih =>
    by_cases hcol : c = ':'
    · subst hcol
      have hlt : p < s.utf8ByteSize := atSlice_cons_lt hp
      have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii hp (by decide)
      rw [splitPrefixFastGo, dite_eq_left hlt, hb]
      have hcond : (UInt8.ofNat ':'.toNat == 0x3A) = true := by decide
      rw [ite_eq_left hcond]
      have hs1 : AtSlice s 0 s.utf8ByteSize (pre ++ (':' :: tl)) := hs
      have hraw1 : rawExtract s 0 p = String.ofList pre := atSlice_rawExtract hs1 hp
      have hraw2 : rawExtract s (p + 1) s.utf8ByteSize = String.ofList tl := by
        have hnext' : AtSlice s (p + 1) s.utf8ByteSize (tl ++ []) := by simpa using hnext
        have hend : AtSlice s s.utf8ByteSize s.utf8ByteSize [] := by
          have := atSlice_append_split hnext'
          have ⟨hbnd, _, _⟩ := atSlice_bounds hnext
          simpa [hbnd] using this
        exact atSlice_rawExtract hnext' hend
      rw [hraw1, hraw2]
      simp [splitFirstColon]
    · have hstep_multi : ∀ (k : Nat) (hk : k ≤ c.utf8Size),
          splitPrefixFastGo s s.utf8ByteSize (p + (c.utf8Size - k)) =
          splitPrefixFastGo s s.utf8ByteSize (p + c.utf8Size) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k' ihk =>
          intro hk
          have hlt_bs : p + (c.utf8Size - (k' + 1)) < s.utf8ByteSize := by
            have ⟨hbnd, _, _⟩ := atSlice_bounds hp
            simp only [charsBytes_cons] at hbnd
            omega
          have hnot3a : byteAt s (p + (c.utf8Size - (k' + 1))) ≠ 0x3A := by
            unfold byteAt; rw [dite_eq_left hlt_bs]
            by_cases ha : c.toNat < 0x80
            · have ⟨hb, hsz, _⟩ := atSlice_cons_byte_ascii hp (atSlice_cons_lt_byteSize hp) ha
              have hk0 : c.utf8Size - (k' + 1) = 0 := by omega
              simp only [hk0, Nat.add_zero]
              rw [hb]
              intro heq
              have htn := congrArg UInt8.toNat heq
              rw [ascii_byte_toNat ha] at htn
              exact hcol (Char.ext (by
                apply UInt32.toNat_inj.mp
                change c.toNat = ':'.toNat
                rw [htn]; decide))
            · have hna : 0x80 ≤ c.toNat := by omega
              have hge : 128 ≤ (s.getUTF8Byte ⟨p + (c.utf8Size - (k' + 1))⟩ hlt_bs).toNat := by
                rcases hp with ⟨pref, suf, hs', hpref, _⟩
                rw [String.getUTF8Byte_eq_getElem]
                have hba : s.toByteArray =
                    pref.utf8Encode ++ ([c].utf8Encode ++ (tl ++ suf).utf8Encode) := by
                  have hlist : s.toList = pref ++ c :: (tl ++ suf) := by
                    simpa [List.append_assoc] using hs'
                  have hof := congrArg String.toByteArray (String.ofList_toList (s := s))
                  rw [String.toByteArray_ofList, hlist] at hof
                  rw [← hof, List.utf8Encode_append, List.utf8Encode_cons]
                have hps : pref.utf8Encode.size = p := by
                  rw [← charsBytes_eq_utf8Encode_size, hpref]
                have hcsz : [c].utf8Encode.size = c.utf8Size := by
                  rw [List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]
                have hget : ∀ (a b : ByteArray) (heq : a = b) (i : Nat)
                    (h1 : i < a.size) (h2 : i < b.size), a[i]'h1 = b[i]'h2 :=
                  fun _ _ heq _ _ _ => by cases heq; rfl
                rw [hget _ _ hba (p + (c.utf8Size - (k' + 1)))
                    (by rw [String.size_toByteArray]; exact hlt_bs)
                    (by rw [← hba, String.size_toByteArray]; exact hlt_bs)]
                rw [ByteArray.getElem_append_right (by omega)]
                have hidx : p + (c.utf8Size - (k' + 1)) - pref.utf8Encode.size =
                            c.utf8Size - (k' + 1) := by omega
                simp only [hidx]
                rw [ByteArray.getElem_append_left (by omega)]
                have hmem : ([c].utf8Encode)[c.utf8Size - (k' + 1)]'(by omega) ∈
                            String.utf8EncodeChar c := by
                  simp only [List.utf8Encode_singleton, List.getElem_toByteArray]
                  exact List.getElem_mem _
                exact utf8EncodeChar_all_ge_128 hna _ hmem
              intro heq
              have htn := congrArg UInt8.toNat heq
              have h58 : (0x3A : UInt8).toNat = 58 := by decide
              omega
          rw [splitPrefixFastGo, dite_eq_left hlt_bs]
          rw [ite_eq_right (by simp [hnot3a])]
          have hstep1 : p + (c.utf8Size - (k' + 1)) + 1 = p + (c.utf8Size - k') := by omega
          rw [hstep1]
          exact ihk (by omega)
      have hskip := hstep_multi c.utf8Size (Nat.le_refl _)
      simp only [Nat.sub_self, Nat.add_zero] at hskip
      rw [hskip]
      have hs' : AtSlice s 0 s.utf8ByteSize ((pre ++ [c]) ++ tl) := by
        simpa [List.append_assoc] using hs
      have hnext := (atSlice_cons_next hp).2
      have hpre' : ∀ x ∈ pre ++ [c], x ≠ ':' := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hpre x hx
        · exact hcol
      rw [ih hs' hnext hpre', splitFirstColon_cons_ne hcol, splitFirstColon_acc [c] tl]
      cases splitFirstColon [] tl <;> simp [List.append_assoc]

theorem splitPrefixFast_eq_splitFirstColon (cs : List Char) :
    splitPrefixFast (String.ofList cs) =
      (splitFirstColon [] cs).map (fun (a, b) => (String.ofList a, String.ofList b)) := by
  unfold splitPrefixFast
  have hfull := atSlice_full (String.ofList cs)
  rw [String.toList_ofList] at hfull
  have h := splitPrefixFastGo_eq (pre := []) (by simpa using hfull) hfull (by simp)
  simpa using h

/-! ### 4. Single-Step Scanner Equivalence (`scanNext` ↔ `refScanNext`) -/

private theorem dropWhileWS_len_le (cs : List Char) : (dropWhileWS cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
    unfold dropWhileWS; split
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

private theorem skipCommentChars_len_le {cs rem : List Char}
    (h : skipCommentChars cs = .ok rem) : rem.length ≤ cs.length := by
  induction cs with
  | nil => simp [skipCommentChars] at h; subst h; exact Nat.le_refl 0
  | cons c rest ih =>
    unfold skipCommentChars at h
    split at h
    · injection h with heq; subst heq; exact Nat.le_refl _
    · split at h
      · exact Nat.le_succ_of_le (ih h)
      · cases h

private theorem scanIRIChars_len_lt {acc cs iri rest : List Char}
    (h : scanIRIChars acc cs = .ok (iri, rest)) : rest.length < cs.length := by
  induction cs generalizing acc with
  | nil => simp [scanIRIChars] at h
  | cons c tl ih =>
    unfold scanIRIChars at h
    split at h
    · injection h with h'; injection h' with _ hr; subst hr; simp
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_self _)

private theorem scanQuotedChars_len_lt {acc cs val rest : List Char}
    (h : scanQuotedChars acc cs = .ok (val, rest)) : rest.length < cs.length := by
  suffices ∀ n acc cs, cs.length ≤ n → scanQuotedChars acc cs = .ok (val, rest) →
      rest.length < cs.length from this cs.length acc cs (Nat.le_refl _) h
  intro n; induction n with
  | zero => intro acc cs hlen h; cases cs with | nil => simp [scanQuotedChars] at h | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc cs hlen h; cases cs with
    | nil => simp [scanQuotedChars] at h
    | cons c tl =>
      unfold scanQuotedChars at h
      split at h
      · injection h with h'; injection h' with _ hr; subst hr; simp
      · split at h
        · cases tl with
          | nil => simp at h
          | cons d tl2 =>
            dsimp only at h; split at h
            · have := ih _ tl2 (by simp at hlen; omega) h; simp; omega
            · split at h
              · have := ih _ tl2 (by simp at hlen; omega) h; simp; omega
              · cases h
        · split at h
          · exact Nat.lt_trans (ih _ tl (by simp at hlen; omega) h) (Nat.lt_succ_self _)
          · cases h

private theorem spanLangChars_len_le (acc cs : List Char) :
    (spanLangChars acc cs).2.length ≤ cs.length := by
  induction cs generalizing acc with
  | nil => simp [spanLangChars]
  | cons c rest ih =>
    unfold spanLangChars; split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.le_refl _

private theorem spanE2Chars_len_le (acc cs : List Char) :
    (spanE2Chars acc cs).2.length ≤ cs.length := by
  induction cs generalizing acc with
  | nil => simp [spanE2Chars]
  | cons c rest ih =>
    unfold spanE2Chars; split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.le_refl _

/-- Reference whitespace and `# ...` comment skipper matching `tokenizeCharsGo`. -/
def refSkipWSAndComments (cs : List Char) : Except String (List Char) :=
  match cs with
  | [] => .ok []
  | c :: rest =>
    if isWSChar c then
      have : (dropWhileWS rest).length < (c :: rest).length := by
        have h := dropWhileWS_len_le rest; simp only [List.length_cons]; omega
      refSkipWSAndComments (dropWhileWS rest)
    else if c == '#' then
      match hc : skipCommentChars rest with
      | .error e => .error e
      | .ok rest' =>
        have : rest'.length < (c :: rest).length := by
          have h := skipCommentChars_len_le hc; simp only [List.length_cons]; omega
        refSkipWSAndComments rest'
    else .ok (c :: rest)
termination_by cs.length

private theorem refSkipWSAndComments_length_le {cs cs' : List Char}
    (h : refSkipWSAndComments cs = .ok cs') : cs'.length ≤ cs.length := by
  suffices ∀ n cs, cs.length ≤ n → refSkipWSAndComments cs = .ok cs' → cs'.length ≤ cs.length from
    this cs.length cs (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro cs hlen h
    cases cs with
    | nil => rw [refSkipWSAndComments] at h; cases h; exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs hlen h
    cases cs with
    | nil => rw [refSkipWSAndComments] at h; cases h; exact Nat.le_refl 0
    | cons c rest =>
      rw [refSkipWSAndComments] at h
      split at h
      · have hdw := dropWhileWS_len_le rest
        have hrec := ih (dropWhileWS rest) (by simp only [List.length_cons] at hlen; omega) h
        simp only [List.length_cons]; omega
      · split at h
        · split at h
          · cases h
          · rename_i rest' hsc
            have hlt := skipCommentChars_len_le hsc
            have hrec := ih rest' (by simp only [List.length_cons] at hlen; omega) h
            simp only [List.length_cons]; omega
        · cases h; exact Nat.le_refl _

private theorem refSkipWSAndComments_step_ws {c : Char} {rest : List Char}
    (hws : isWSChar c = true) :
    refSkipWSAndComments (c :: rest) = refSkipWSAndComments rest := by
  rw [refSkipWSAndComments, ite_eq_left hws]
  cases rest with
  | nil => simp [dropWhileWS]
  | cons d ds =>
    unfold dropWhileWS
    by_cases hdw : isWSChar d = true
    · rw [ite_eq_left hdw]
      conv => rhs; rw [refSkipWSAndComments]
      rw [ite_eq_left hdw]
    · rw [ite_eq_right (fun hc => False.elim (hdw hc))]

private theorem skipCommentOFNLoop_equiv {s : String} {len : Nat} :
    ∀ {p : Nat} {cs : List Char}, AtSlice s p len cs →
      (∀ e, skipCommentChars cs = .error e → skipCommentOFNLoop s len p = len + 1) ∧
      (∀ cs', skipCommentChars cs = .ok cs' →
        ∃ p', AtSlice s p' len cs' ∧
          skipCommentOFNLoop s len p = skipWSAndCommentsOFNLoop s len p') := by
  intro p cs
  induction cs generalizing p with
  | nil =>
    intro h
    have hp := (atSlice_nil_iff h).mp rfl
    subst p
    constructor
    · intro e hc; simp [skipCommentChars] at hc
    · intro cs' hc
      simp only [skipCommentChars, Except.ok.injEq] at hc
      subst hc
      refine ⟨len, h, ?_⟩
      rw [skipCommentOFNLoop, dite_eq_right (by omega),
          skipWSAndCommentsOFNLoop, dite_eq_right (by omega)]
  | cons c rest ih =>
    intro h
    have hlt := atSlice_cons_lt h
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii h ha
      have hblt : UInt8.ofNat c.toNat < 0x80 :=
        UInt8.lt_iff_toNat_lt.mpr (by rw [ascii_byte_toNat ha]; exact ha)
      have hnl : (UInt8.ofNat c.toNat == 0x0A || UInt8.ofNat c.toNat == 0x0D) =
                 (c == '\n' || c == '\r') :=
        beq_iff_eq.mp (for_all_ascii (fun x =>
          (UInt8.ofNat x.toNat == 0x0A || UInt8.ofNat x.toNat == 0x0D) ==
          (x == '\n' || x == '\r')) (by decide) c ha)
      have hxml := isXMLChar_ascii ha
      have hok_non_nl : (c == '\n' || c == '\r') = false →
          (UInt8.ofNat c.toNat >= 0x20 || UInt8.ofNat c.toNat == 0x09) = isXMLChar c := by
        intro hnnl
        rw [hxml]
        rw [← hnl] at hnnl
        simp only [Bool.or_eq_false_iff] at hnnl
        simp [hnnl.1, hnnl.2]
      by_cases hcr : (c == '\n' || c == '\r') = true
      · constructor
        · intro e hc; unfold skipCommentChars at hc; rw [ite_eq_left hcr] at hc; cases hc
        · intro cs' hc
          unfold skipCommentChars at hc; rw [ite_eq_left hcr] at hc
          injection hc with heq; subst heq
          refine ⟨p, h, ?_⟩
          rw [skipCommentOFNLoop, dite_eq_left hlt]
          dsimp only; rw [hb, ite_eq_left hblt, hnl, ite_eq_left hcr]
          conv => rhs; rw [skipWSAndCommentsOFNLoop, dite_eq_left hlt]
          dsimp only; rw [hb, isAsciiWS_eq_isWSChar ha]
          have hws : isWSChar c = true := by
            have := for_all_ascii (fun x => !(x == '\n' || x == '\r') || isWSChar x) (by decide) c ha
            simp [hcr] at this; exact this
          rw [ite_eq_left hws]
      · have hcrf : (c == '\n' || c == '\r') = false := Bool.eq_false_iff.mpr hcr
        by_cases hx : isXMLChar c = true
        · have hx' : (UInt8.ofNat c.toNat >= 0x20 || UInt8.ofNat c.toNat == 0x09) = true := by
            rw [hok_non_nl hcrf]; exact hx
          have ⟨ih_err, ih_ok⟩ := ih hnext
          constructor
          · intro e hc
            unfold skipCommentChars at hc
            rw [ite_eq_right (fun hc' => False.elim (hcr hc')), ite_eq_left hx] at hc
            rw [skipCommentOFNLoop, dite_eq_left hlt]
            dsimp only; rw [hb, ite_eq_left hblt, hnl,
              ite_eq_right (fun hc' => False.elim (hcr hc')), ite_eq_left hx']
            exact ih_err e hc
          · intro cs' hc
            unfold skipCommentChars at hc
            rw [ite_eq_right (fun hc' => False.elim (hcr hc')), ite_eq_left hx] at hc
            obtain ⟨p', hp', heq⟩ := ih_ok cs' hc
            refine ⟨p', hp', ?_⟩
            rw [skipCommentOFNLoop, dite_eq_left hlt]
            dsimp only; rw [hb, ite_eq_left hblt, hnl,
              ite_eq_right (fun hc' => False.elim (hcr hc')), ite_eq_left hx']
            exact heq
        · have hxf : (UInt8.ofNat c.toNat >= 0x20 || UInt8.ofNat c.toNat == 0x09) = false := by
            rw [hok_non_nl hcrf]; exact Bool.eq_false_iff.mpr hx
          constructor
          · intro e _
            rw [skipCommentOFNLoop, dite_eq_left hlt]
            dsimp only; rw [hb, ite_eq_left hblt, hnl,
              ite_eq_right (fun hc' => False.elim (hcr hc')),
              ite_eq_right (by simp [hxf])]
          · intro cs' hc
            unfold skipCommentChars at hc
            rw [ite_eq_right (fun hc' => False.elim (hcr hc')),
                ite_eq_right (fun hc' => False.elim (hx hc'))] at hc
            cases hc
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byteAt_nonAscii h hna
      have hblt : ¬ byteAt s p < 0x80 := fun hc => by
        have hlt' : (byteAt s p).toNat < (0x80 : UInt8).toNat := UInt8.lt_iff_toNat_lt.mp hc
        have : (0x80 : UInt8).toNat = 128 := by decide
        omega
      have hncr : (c == '\n' || c == '\r') = false := by
        have h1 : (c == '\n') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
        have h2 : (c == '\r') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
        simp [h1, h2]
      have hget := atSlice_cons_get h
      have ⟨hnextIdx, hnext⟩ := atSlice_cons_next h
      by_cases hx : isXMLChar c = true
      · have ⟨ih_err, ih_ok⟩ := ih hnext
        constructor
        · intro e hc
          unfold skipCommentChars at hc
          rw [ite_eq_right (by simp [hncr]), ite_eq_left hx] at hc
          rw [skipCommentOFNLoop, dite_eq_left hlt]
          dsimp only; rw [ite_eq_right (fun hc' => False.elim (hblt hc')),
            hget, ite_eq_left hx, hnextIdx]
          exact ih_err e hc
        · intro cs' hc
          unfold skipCommentChars at hc
          rw [ite_eq_right (by simp [hncr]), ite_eq_left hx] at hc
          obtain ⟨p', hp', heq⟩ := ih_ok cs' hc
          refine ⟨p', hp', ?_⟩
          rw [skipCommentOFNLoop, dite_eq_left hlt]
          dsimp only; rw [ite_eq_right (fun hc' => False.elim (hblt hc')),
            hget, ite_eq_left hx, hnextIdx]
          exact heq
      · constructor
        · intro e _
          rw [skipCommentOFNLoop, dite_eq_left hlt]
          dsimp only; rw [ite_eq_right (fun hc' => False.elim (hblt hc')),
            hget, ite_eq_right (fun hc' => False.elim (hx hc'))]
        · intro cs' hc
          unfold skipCommentChars at hc
          rw [ite_eq_right (by simp [hncr]), ite_eq_right (fun hc' => False.elim (hx hc'))] at hc
          cases hc

theorem skipWSAndCommentsOFN_equiv {s : String} {len : Nat} :
    ∀ {p : Nat} {cs : List Char}, AtSlice s p len cs →
      (∀ e, refSkipWSAndComments cs = .error e → skipWSAndCommentsOFN s len p = len + 1) ∧
      (∀ cs', refSkipWSAndComments cs = .ok cs' →
        AtSlice s (skipWSAndCommentsOFN s len p) len cs' ∧
        ∀ c rest, cs' = c :: rest → isWSChar c = false ∧ c ≠ '#') := by
  intro p cs h
  rw [skipWSAndCommentsOFN_eq_loop]
  suffices ∀ n p cs, cs.length ≤ n → AtSlice s p len cs →
      (∀ e, refSkipWSAndComments cs = .error e → skipWSAndCommentsOFNLoop s len p = len + 1) ∧
      (∀ cs', refSkipWSAndComments cs = .ok cs' →
        AtSlice s (skipWSAndCommentsOFNLoop s len p) len cs' ∧
        ∀ c rest, cs' = c :: rest → isWSChar c = false ∧ c ≠ '#') from
    this cs.length p cs (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro p cs hlen h
    cases cs with
    | nil =>
      have hp := (atSlice_nil_iff h).mp rfl; subst p
      rw [skipWSAndCommentsOFNLoop, dite_eq_right (by omega), refSkipWSAndComments]
      exact ⟨fun _ hc => (by cases hc),
             fun _ hc => (by cases hc; exact ⟨h, fun _ _ hc2 => by cases hc2⟩)⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p cs hlen h
    cases cs with
    | nil =>
      have hp := (atSlice_nil_iff h).mp rfl; subst p
      rw [skipWSAndCommentsOFNLoop, dite_eq_right (by omega), refSkipWSAndComments]
      exact ⟨fun _ hc => (by cases hc),
             fun _ hc => (by cases hc; exact ⟨h, fun _ _ hc2 => by cases hc2⟩)⟩
    | cons c rest =>
      have hlt := atSlice_cons_lt h
      by_cases ha : c.toNat < 0x80
      · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii h ha
        have hhash : (UInt8.ofNat c.toNat == 0x23) = (c == '#') :=
          beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x23) == (x == '#'))
            (by decide) c ha)
        by_cases hws : isWSChar c = true
        · rw [refSkipWSAndComments_step_ws hws]
          rw [skipWSAndCommentsOFNLoop, dite_eq_left hlt]
          dsimp only; rw [hb, isAsciiWS_eq_isWSChar ha, ite_eq_left hws]
          exact ih (p + 1) rest (by simp only [List.length_cons] at hlen; omega) hnext
        · by_cases hch : (c == '#') = true
          · rw [skipWSAndCommentsOFNLoop, dite_eq_left hlt]
            dsimp only; rw [hb, isAsciiWS_eq_isWSChar ha,
              ite_eq_right (fun hc => False.elim (hws hc)), hhash, ite_eq_left hch]
            have ⟨hc_err, hc_ok⟩ := skipCommentOFNLoop_equiv hnext
            cases hsc : skipCommentChars rest with
            | error e =>
              constructor
              · intro _ _; exact hc_err e hsc
              · intro cs' hok
                rw [refSkipWSAndComments, ite_eq_right (fun hc => False.elim (hws hc)),
                    ite_eq_left hch] at hok
                split at hok
                · cases hok
                · rename_i _ hsc2; rw [hsc] at hsc2; cases hsc2
            | ok rest' =>
              obtain ⟨p', hp', hloop⟩ := hc_ok rest' hsc
              rw [hloop]
              have hle' := skipCommentChars_len_le hsc
              have hrec := ih p' rest' (by simp only [List.length_cons] at hlen; omega) hp'
              constructor
              · intro e herr
                rw [refSkipWSAndComments, ite_eq_right (fun hc => False.elim (hws hc)),
                    ite_eq_left hch] at herr
                split at herr
                · rename_i _ hsc2; rw [hsc] at hsc2; cases hsc2
                · rename_i r2 hsc2; rw [hsc] at hsc2; injection hsc2 with heq; subst heq
                  exact hrec.1 e herr
              · intro cs' hok
                rw [refSkipWSAndComments, ite_eq_right (fun hc => False.elim (hws hc)),
                    ite_eq_left hch] at hok
                split at hok
                · rename_i _ hsc2; rw [hsc] at hsc2; cases hsc2
                · rename_i r2 hsc2; rw [hsc] at hsc2; injection hsc2 with heq; subst heq
                  exact hrec.2 cs' hok
          · rw [skipWSAndCommentsOFNLoop, dite_eq_left hlt]
            dsimp only; rw [hb, isAsciiWS_eq_isWSChar ha,
              ite_eq_right (fun hc => False.elim (hws hc)), hhash,
              ite_eq_right (fun hc => False.elim (hch hc))]
            rw [refSkipWSAndComments, ite_eq_right (fun hc => False.elim (hws hc)),
                ite_eq_right (fun hc => False.elim (hch hc))]
            refine ⟨fun _ hc => (by cases hc), fun cs' hok => ?_⟩
            injection hok with heq; subst heq
            refine ⟨h, fun c' r' heq' => ?_⟩
            injection heq' with hc' _; subst hc'
            exact ⟨Bool.eq_false_iff.mpr hws, fun he => hch (beq_iff_eq.mpr he)⟩
      · have hna : 0x80 ≤ c.toNat := by omega
        have hge := atSlice_cons_byteAt_nonAscii h hna
        have hws_b : isAsciiWS (byteAt s p) = false := by
          have h1 := for_all_u8 (fun x => !(x >= 0x80) || !isAsciiWS x)
            (by decide) (by decide) (byteAt s p)
          have hge' : byteAt s p >= 0x80 := UInt8.le_iff_toNat_le.mpr hge
          simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
          exact h1
        have hws_c : isWSChar c = false := by
          unfold isWSChar
          have hne : ∀ d : Char, d.toNat < 0x80 → (c == d) = false := fun d hd =>
            beq_false_of_ne (char_ne_of_nonAscii hna hd)
          simp [hne ' ' (by decide), hne '\t' (by decide), hne '\n' (by decide), hne '\r' (by decide)]
        have hhash_b : (byteAt s p == 0x23) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have htn := congrArg UInt8.toNat (beq_iff_eq.mp heq)
          have h35 : (0x23 : UInt8).toNat = 35 := by decide
          omega
        have hhash_c : (c == '#') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
        rw [skipWSAndCommentsOFNLoop, dite_eq_left hlt]
        dsimp only; rw [hws_b, ite_eq_right (by simp), hhash_b, ite_eq_right (by simp)]
        rw [refSkipWSAndComments, hws_c, ite_eq_right (by simp), hhash_c, ite_eq_right (by simp)]
        refine ⟨fun _ hc => (by cases hc), fun cs' hok => ?_⟩
        injection hok with heq; subst heq
        refine ⟨h, fun c' r' heq' => ?_⟩
        injection heq' with hc' _; subst hc'
        exact ⟨hws_c, char_ne_of_nonAscii hna (by decide)⟩

/-! ### 4.1 Token Well-Formedness and Decoding `tokToRef` -/

/-- Map a fast `TokSlice` back to its corresponding `FunctionalSyntax.Token`. -/
def tokToRef (s : String) (tok : TokSlice) : Token :=
  match tok.kind with
  | .lparen => .lparen
  | .rparen => .rparen
  | .eq => .eq
  | .caret2 => .caret2
  | .iri => .fullIRI (rawExtract s tok.start tok.stop)
  | .str => .quotedStr (decodeStr s tok)
  | .langTag => .langTag (rawExtract s tok.start tok.stop)
  | .keyword => .keyword (rawExtract s tok.start tok.stop)
  | .nat => .nat (parseNatRange s tok.start tok.stop)
  | .prefixName => .prefixName (rawExtract s tok.start (tok.stop - 1))
  | .abbrevIRI =>
    match splitPrefixFast (rawExtract s tok.start tok.stop) with
    | some (pfx, loc) => .abbrevIRI pfx loc
    | none => .abbrevIRI "" ""
  | .nodeID => .nodeID (rawExtract s (tok.start + 2) tok.stop)

/-- Structural invariants satisfied by every `TokSlice` emitted by `scanNext`. -/
structure TokSliceWF (s : String) (len : Nat) (tok : TokSlice) : Prop where
  bounds : tok.start ≤ tok.stop ∧ tok.stop ≤ tok.nextPos ∧ tok.nextPos ≤ len
  kw_eq : tok.kind = .keyword → kwTagToString tok.kw = some (rawExtract s tok.start tok.stop)
  kw_none : tok.kind ≠ .keyword → tok.kw = .none
  stop_pos : (tok.kind = .iri ∨ tok.kind = .abbrevIRI ∨ tok.kind = .prefixName) → 0 < tok.stop
  prefixName_eq : tok.kind = .prefixName →
    ∃ pfx, tokToRef s tok = .prefixName pfx ∧
      rawExtract s tok.start tok.stop = pfx ++ ":" ∧
      rawExtract s tok.start (tok.stop - 1) = pfx ∧
      splitPrefixFast (rawExtract s tok.start tok.stop) = some (pfx, "")
  abbrevIRI_eq : tok.kind = .abbrevIRI →
    ∃ pfx loc, tokToRef s tok = .abbrevIRI pfx loc ∧
      rawExtract s tok.start tok.stop = pfx ++ ":" ++ loc ∧
      splitPrefixFast (rawExtract s tok.start tok.stop) = some (pfx, loc)
  nodeID_eq : tok.kind = .nodeID →
    ∃ lid, tokToRef s tok = .nodeID lid ∧ rawExtract s (tok.start + 2) tok.stop = lid
  slice_at : (tok.kind = .iri ∨ tok.kind = .abbrevIRI ∨ tok.kind = .prefixName) →
    ∃ mid, AtSlice s tok.start tok.stop mid

/-- Single-step reference tokenizer matching one non-whitespace/comment step of `tokenizeCharsGo`. -/
def refScanNextAt (cs : List Char) : Except String (Option (Token × List Char)) :=
  match cs with
  | [] => .ok none
  | c :: rest =>
    if c == '(' then .ok (some (.lparen, rest))
    else if c == ')' then .ok (some (.rparen, rest))
    else if c == '=' then .ok (some (.eq, rest))
    else if c == '^' then
      match rest with
      | '^' :: rest' => .ok (some (.caret2, rest'))
      | _ => .error "unexpected single '^' in Functional Syntax"
    else if c == '<' then
      match scanIRIChars [] rest with
      | .error e => .error e
      | .ok (iriChars, rest') =>
        if isAbsoluteIRIChars iriChars then
          .ok (some (.fullIRI (String.ofList iriChars), rest'))
        else
          .error s!"invalid or relative <IRI>: <{String.ofList iriChars}>"
    else if c == '"' then
      match scanQuotedChars [] rest with
      | .error e => .error e
      | .ok (valChars, rest') =>
        if isBoundaryHead rest' then
          .ok (some (.quotedStr (String.ofList valChars), rest'))
        else
          .error "missing whitespace or delimiter after string literal"
    else if c == '@' then
      let pair := spanLangChars [] rest
      if pair.1.isEmpty then
        .error "invalid language tag after '@' (no whitespace allowed after '@')"
      else if !isBCP47LanguageTagChars pair.1 then
        .error s!"invalid BCP 47 language tag '@{String.ofList pair.1}'"
      else if !isBoundaryHead pair.2 then
        .error s!"missing whitespace or delimiter after language tag '@{String.ofList pair.1}'"
      else
        .ok (some (.langTag (String.ofList pair.1), pair.2))
    else if isE2LocalChar c then
      let pair := spanE2Chars [c] rest
      if !isBoundaryHead pair.2 then
        .error s!"missing whitespace or delimiter after '{String.ofList pair.1}'"
      else
        match classifyWord pair.1 with
        | .error e => .error e
        | .ok tok => .ok (some (tok, pair.2))
    else
      .error s!"unexpected character '{c}' in Functional Syntax"

/-- Single-step reference tokenizer including leading whitespace and `#` comments. -/
def refScanNext (cs : List Char) : Except String (Option (Token × List Char)) :=
  match refSkipWSAndComments cs with
  | .error e => .error e
  | .ok cs' => refScanNextAt cs'

/-- Result-equivalence predicate comparing a fast `scanNext` result against a reference
    `refScanNext` result (error messages may differ). -/
def ScanStepMatch (s : String) (len : Nat)
    (fastRes : Except String (Option TokSlice))
    (refRes : Except String (Option (Token × List Char))) : Prop :=
  match fastRes, refRes with
  | .error _, .error _ => True
  | .ok none, .ok none => True
  | .ok (some tok), .ok (some (t, rest)) =>
    tokToRef s tok = t ∧ AtSlice s tok.nextPos len rest ∧ TokSliceWF s len tok
  | _, _ => False

private theorem scanStepMatch_of_ok_iff {s : String} {len : Nat}
    {f : Except String (Option TokSlice)}
    {r1 r2 : Except String (Option (Token × List Char))}
    (hm : ScanStepMatch s len f r1)
    (heq : ∀ x, r1 = .ok x ↔ r2 = .ok x) :
    ScanStepMatch s len f r2 := by
  cases hf : f with
  | error ef =>
    rw [hf] at hm
    cases hr1 : r1 with
    | error _ =>
      cases hr2 : r2 with
      | error _ => trivial
      | ok x => have := (heq x).mpr hr2; rw [hr1] at this; cases this
    | ok _ => rw [hr1] at hm; exact False.elim hm
  | ok optf =>
    rw [hf] at hm
    cases hr1 : r1 with
    | error _ => rw [hr1] at hm; cases optf <;> exact False.elim hm
    | ok x =>
      rw [hr1] at hm
      have hr2 := (heq x).mp hr1
      rw [hr2]; exact hm

/-! ### 4.2 Per-Token-Kind Scanner Equivalence Lemmas -/

private theorem scanIRIChars_acc (acc cs : List Char) :
    scanIRIChars acc cs =
      (scanIRIChars [] cs).map (fun (iri, rest) => (acc.reverse ++ iri, rest)) := by
  induction cs generalizing acc with
  | nil => simp [scanIRIChars, Except.map]
  | cons c tl ih =>
    unfold scanIRIChars
    by_cases hgt : (c == '>') = true
    · simp [hgt, Except.map]
    · rw [ite_eq_right (fun hc => False.elim (hgt hc)),
          ite_eq_right (fun hc => False.elim (hgt hc)), ih (c :: acc), ih [c]]
      cases scanIRIChars [] tl <;> simp [Except.map, List.append_assoc]

private theorem scanIRIBadScheme_is_error {s : String} {len start p : Nat}
    {hstop : len ≤ s.utf8ByteSize} :
    ∃ e, scanIRIBadScheme s len start p hstop = .error e := by
  suffices ∀ n p, len - p ≤ n → ∃ e, scanIRIBadScheme s len start p hstop = .error e from
    this (len - p) p (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro p hp; rw [scanIRIBadScheme, dite_eq_right (by omega)]; exact ⟨_, rfl⟩
  | succ n ih =>
    intro p hp; rw [scanIRIBadScheme]
    by_cases hlt : p < len
    · rw [dite_eq_left hlt]
      dsimp only
      generalize iriByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) = cls
      by_cases h1 : (cls == 1) = true
      · rw [ite_eq_left h1]; exact ih (p + 1) (by omega)
      rw [ite_eq_right (fun hc => False.elim (h1 hc))]
      by_cases h2 : (cls == 2) = true
      · rw [ite_eq_left h2]; exact ⟨_, rfl⟩
      rw [ite_eq_right (fun hc => False.elim (h2 hc))]
      by_cases h3 : (cls == 3) = true
      · rw [ite_eq_left h3]
        by_cases hx : isXMLChar (String.Pos.Raw.get s ⟨p⟩) = true
        · rw [ite_eq_left hx]
          have hgt : p < (String.Pos.Raw.next s ⟨p⟩).byteIdx := String.Pos.Raw.lt_next s ⟨p⟩
          exact ih _ (by omega)
        · rw [ite_eq_right (fun hc => False.elim (hx hc))]; exact ⟨_, rfl⟩
      · rw [ite_eq_right (fun hc => False.elim (h3 hc))]; exact ⟨_, rfl⟩
    · rw [dite_eq_right hlt]; exact ⟨_, rfl⟩

private theorem scanIRIBody_equiv {s : String} {len start : Nat}
    (hstop : len ≤ s.utf8ByteSize) (hstart_pos : 0 < start)
    {pre : List Char} :
    ∀ {p : Nat} {cs : List Char},
      AtSlice s start len (pre ++ cs) →
      AtSlice s p len cs →
      ScanStepMatch s len
        (scanIRIBody s len start p hstop)
        (match scanIRIChars [] cs with
         | .error e => .error e
         | .ok (iriTail, rest') =>
           if iriTail.all isIRIChar then
             .ok (some (.fullIRI (String.ofList (pre ++ iriTail)), rest'))
           else .error "invalid iri") := by
  intro p cs
  induction cs generalizing pre p with
  | nil =>
    intro _ hp
    have heq := (atSlice_nil_iff hp).mp rfl; subst p
    rw [scanIRIBody, dite_eq_right (by omega)]
    simp [scanIRIChars, ScanStepMatch]
  | cons c tl ih =>
    intro hpre hp
    have hlt := atSlice_cons_lt hp
    rw [scanIRIBody, dite_eq_left hlt]
    dsimp only
    generalize hcv : iriByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) = cls
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byte_ascii hp (Nat.lt_of_lt_of_le hlt hstop) ha
      have hcls : cls = if c == '>' then 2 else if isIRIChar c then 1 else 0 := by
        rw [← hcv, hb, iriByteClass_eq]
        have hnge : ¬ (UInt8.ofNat c.toNat >= 0x80) := by
          intro hge
          have hge_nat := UInt8.le_iff_toNat_le.mp hge
          have h128 : (0x80 : UInt8).toNat = 128 := by decide
          rw [ascii_byte_toNat ha] at hge_nat; omega
        rw [ite_eq_right hnge]
        have hgt_eq : (UInt8.ofNat c.toNat == 0x3E) = (c == '>') :=
          beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x3E) == (x == '>'))
            (by decide) c ha)
        rw [hgt_eq, isAsciiIRICharByte_eq_isIRIChar ha]
      by_cases hgt : (c == '>') = true
      · have hcls2 : cls = 2 := by rw [hcls, ite_eq_left hgt]
        subst hcls2
        simp only [show ((2 : UInt8) == 1) = false by decide,
                   show ((2 : UInt8) == 2) = true by decide,
                   Bool.false_eq_true, ↓reduceIte]
        unfold scanIRIChars
        rw [ite_eq_left hgt]
        simp only [List.reverse_nil, List.all_nil, ↓reduceIte, List.append_nil, ScanStepMatch]
        have hraw : rawExtract s start p = String.ofList pre := atSlice_rawExtract hpre hp
        have hsp := atSlice_pos_eq_of_suffix hpre hp
        have ⟨_, hle_p1, _⟩ := atSlice_bounds hnext
        refine ⟨by simp [tokToRef, hraw], hnext, ?_⟩
        exact ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
               fun h => (by cases h), fun _ => rfl,
               fun _ => (by dsimp only; omega), fun h => (by cases h), fun h => (by cases h),
               fun h => (by cases h), fun _ => ⟨pre, atSlice_sub hpre hp⟩⟩
      · by_cases hiri : isIRIChar c = true
        · have hcls1 : cls = 1 := by
            rw [hcls, ite_eq_right (fun hc => False.elim (hgt hc)), ite_eq_left hiri]
          subst hcls1
          simp only [show ((1 : UInt8) == 1) = true by decide, ↓reduceIte]
          have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
            simpa [List.append_assoc] using hpre
          have hrec := ih (pre := pre ++ [c]) hpre' hnext
          unfold scanIRIChars
          rw [ite_eq_right (fun hc => False.elim (hgt hc)), scanIRIChars_acc]
          cases hsc : scanIRIChars [] tl with
          | error e => simpa [hsc, Except.map] using hrec
          | ok pr =>
            rcases pr with ⟨tailChars, rest'⟩
            have happ : pre ++ [c] ++ tailChars = pre ++ c :: tailChars := by simp
            simpa only [hsc, Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.all_cons, hiri, Bool.true_and, happ] using hrec
        · have hcls0 : cls = 0 := by
            rw [hcls, ite_eq_right (fun hc => False.elim (hgt hc)),
                ite_eq_right (fun hc => False.elim (hiri hc))]
          subst hcls0
          simp only [show ((0 : UInt8) == 1) = false by decide,
                     show ((0 : UInt8) == 2) = false by decide,
                     show ((0 : UInt8) == 3) = false by decide,
                     Bool.false_eq_true, ↓reduceIte]
          unfold scanIRIChars
          rw [ite_eq_right (fun hc => False.elim (hgt hc)), scanIRIChars_acc]
          cases hsc : scanIRIChars [] tl with
          | error e => simp [Except.map, ScanStepMatch]
          | ok pr =>
            rcases pr with ⟨tailChars, rest'⟩
            have hirif : isIRIChar c = false := Bool.eq_false_iff.mpr hiri
            simp [Except.map, hirif, ScanStepMatch]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byte_nonAscii hp (Nat.lt_of_lt_of_le hlt hstop) hna
      have hge' : s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) >= 0x80 :=
        UInt8.le_iff_toNat_le.mpr hge
      have hcls3 : cls = 3 := by
        rw [← hcv, iriByteClass_eq, ite_eq_left hge']
      subst hcls3
      simp only [show ((3 : UInt8) == 1) = false by decide,
                 show ((3 : UInt8) == 2) = false by decide,
                 show ((3 : UInt8) == 3) = true by decide,
                 Bool.false_eq_true, ↓reduceIte]
      have hget := atSlice_cons_get hp
      have ⟨hnextIdx, hnext⟩ := atSlice_cons_next hp
      have hngt : (c == '>') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
      rw [hget]
      by_cases hx : isXMLChar c = true
      · rw [ite_eq_left hx, hnextIdx]
        have hiri : isIRIChar c = true := by rw [isIRIChar_nonAscii hna]; exact hx
        have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
          simpa [List.append_assoc] using hpre
        have hrec := ih (pre := pre ++ [c]) hpre' hnext
        unfold scanIRIChars
        rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
        cases hsc : scanIRIChars [] tl with
        | error e => simpa [hsc, Except.map] using hrec
        | ok pr =>
          rcases pr with ⟨tailChars, rest'⟩
          have happ : pre ++ [c] ++ tailChars = pre ++ c :: tailChars := by simp
          simpa only [hsc, Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, List.all_cons, hiri, Bool.true_and, happ] using hrec
      · rw [ite_eq_right (fun hc => False.elim (hx hc))]
        have hirif : isIRIChar c = false := by
          rw [isIRIChar_nonAscii hna]; exact Bool.eq_false_iff.mpr hx
        unfold scanIRIChars
        rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
        cases hsc : scanIRIChars [] tl with
        | error e => simp [Except.map, ScanStepMatch]
        | ok pr =>
          rcases pr with ⟨tailChars, rest'⟩
          simp [Except.map, hirif, ScanStepMatch]

private theorem scanIRIScheme_equiv {s : String} {len start : Nat}
    (hstop : len ≤ s.utf8ByteSize) (hstart_pos : 0 < start)
    {pre : List Char} :
    ∀ {p : Nat} {cs : List Char},
      AtSlice s start len (pre ++ cs) →
      AtSlice s p len cs →
      ScanStepMatch s len
        (scanIRIScheme s len start p hstop)
        (match scanIRIChars [] cs with
         | .error e => .error e
         | .ok (schTail, rest') =>
           if isAbsoluteIRIScheme schTail then
             .ok (some (.fullIRI (String.ofList (pre ++ schTail)), rest'))
           else .error "invalid iri") := by
  intro p cs
  induction cs generalizing pre p with
  | nil =>
    intro _ hp
    have heq := (atSlice_nil_iff hp).mp rfl; subst p
    rw [scanIRIScheme, dite_eq_right (by omega)]
    simp [scanIRIChars, ScanStepMatch]
  | cons c tl ih =>
    intro hpre hp
    have hlt := atSlice_cons_lt hp
    rw [scanIRIScheme, dite_eq_left hlt]
    dsimp only
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byte_ascii hp (Nat.lt_of_lt_of_le hlt hstop) ha
      rw [hb]
      have hcol : (UInt8.ofNat c.toNat == 0x3A) = (c == ':') :=
        beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x3A) == (x == ':'))
          (by decide) c ha)
      rw [hcol, isSchemeContByte_eq_isSchemeContChar ha]
      by_cases hc : (c == ':') = true
      · have hceq : c = ':' := beq_iff_eq.mp hc
        subst hceq
        rw [ite_eq_left (by decide)]
        have hpre' : AtSlice s start len ((pre ++ [':']) ++ tl) := by
          simpa [List.append_assoc] using hpre
        have hbody := scanIRIBody_equiv hstop hstart_pos hpre' hnext
        unfold scanIRIChars
        have hngt : (':' == '>') = false := by decide
        rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
        cases hsc : scanIRIChars [] tl with
        | error e => simpa [hsc, Except.map] using hbody
        | ok pr =>
          rcases pr with ⟨tailChars, rest'⟩
          have happ : pre ++ [':'] ++ tailChars = pre ++ ':' :: tailChars := by simp
          simpa only [hsc, Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, isAbsoluteIRIScheme, happ] using hbody
      · rw [ite_eq_right (fun hc' => False.elim (hc hc'))]
        have hne_col : c ≠ ':' := fun he => hc (beq_iff_eq.mpr he)
        by_cases hsc_c : isSchemeContChar c = true
        · rw [ite_eq_left hsc_c]
          have hngt : (c == '>') = false := by
            have h1 := for_all_ascii (fun x => !isSchemeContChar x || !(x == '>')) (by decide) c ha
            simp only [hsc_c, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1; exact h1
          have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
            simpa [List.append_assoc] using hpre
          have hrec := ih (pre := pre ++ [c]) hpre' hnext
          unfold scanIRIChars
          rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
          cases hsc : scanIRIChars [] tl with
          | error e => simpa [hsc, Except.map] using hrec
          | ok pr =>
            rcases pr with ⟨tailChars, rest'⟩
            have hsch : isAbsoluteIRIScheme (c :: tailChars) = isAbsoluteIRIScheme tailChars := by
              conv => lhs; unfold isAbsoluteIRIScheme
              split
              · rename_i heq; cases heq
              · rename_i _ heq; injection heq with h1; exact False.elim (hne_col h1)
              · rename_i c' rest'' _ heq
                injection heq with h1 h2; subst h1; subst h2
                simp [hsc_c]
            have happ : pre ++ [c] ++ tailChars = pre ++ c :: tailChars := by simp
            simpa only [hsc, Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, hsch, happ] using hrec
        · rw [ite_eq_right (fun hc' => False.elim (hsc_c hc'))]
          obtain ⟨e, herr⟩ := scanIRIBadScheme_is_error (s := s) (len := len)
            (start := start) (p := p) (hstop := hstop)
          rw [herr]
          unfold scanIRIChars
          by_cases hgt : (c == '>') = true
          · rw [ite_eq_left hgt]; simp [isAbsoluteIRIScheme, ScanStepMatch]
          · rw [ite_eq_right (fun hc' => False.elim (hgt hc')), scanIRIChars_acc]
            cases hsc : scanIRIChars [] tl with
            | error e => simp [Except.map, ScanStepMatch]
            | ok pr =>
              rcases pr with ⟨tailChars, rest'⟩
              have hsch : isAbsoluteIRIScheme (c :: tailChars) = false := by
                unfold isAbsoluteIRIScheme
                split
                · rename_i heq; cases heq
                · rename_i _ heq; injection heq with h1; exact False.elim (hne_col h1)
                · rename_i c' rest'' _ heq
                  injection heq with h1 h2; subst h1; subst h2
                  simp [Bool.eq_false_iff.mpr hsc_c]
              simp [Except.map, hsch, ScanStepMatch]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byte_nonAscii hp (Nat.lt_of_lt_of_le hlt hstop) hna
      have hne_col_b : (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x3A) = false := by
        apply Bool.eq_false_iff.mpr; intro heq
        have htn := congrArg UInt8.toNat (beq_iff_eq.mp heq)
        have h58 : (0x3A : UInt8).toNat = 58 := by decide
        omega
      have hsc_b : isSchemeContByte (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) = false := by
        have h1 := for_all_u8 (fun x => !(x >= 0x80) || !isSchemeContByte x)
          (by decide) (by decide) (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop))
        have hge' : s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) >= 0x80 :=
          UInt8.le_iff_toNat_le.mpr hge
        simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
        exact h1
      rw [hne_col_b, ite_eq_right (by simp), hsc_b, ite_eq_right (by simp)]
      obtain ⟨e, herr⟩ := scanIRIBadScheme_is_error (s := s) (len := len)
        (start := start) (p := p) (hstop := hstop)
      rw [herr]
      have hngt : (c == '>') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
      have hne_col : c ≠ ':' := char_ne_of_nonAscii hna (by decide)
      have hsc_c : isSchemeContChar c = false := by
        unfold isSchemeContChar isAsciiAlphanum isAsciiAlpha isAsciiDigit
        have hle : ∀ a b : Char, b.toNat < 0x80 → (a ≤ c && c ≤ b) = false := by
          intro a b hb
          apply Bool.eq_false_iff.mpr; intro hand
          have hle' : c ≤ b := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hand).2
          have : c.toNat ≤ b.toNat := Char.le_def.mp hle'
          omega
        have hne : ∀ d : Char, d.toNat < 0x80 → (c == d) = false := fun d hd =>
          beq_false_of_ne (char_ne_of_nonAscii hna hd)
        simp [hle 'A' 'Z' (by decide), hle 'a' 'z' (by decide), hle '0' '9' (by decide),
              hne '+' (by decide), hne '-' (by decide), hne '.' (by decide)]
      unfold scanIRIChars
      rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
      cases hsc : scanIRIChars [] tl with
      | error e => simp [Except.map, ScanStepMatch]
      | ok pr =>
        rcases pr with ⟨tailChars, rest'⟩
        have hsch : isAbsoluteIRIScheme (c :: tailChars) = false := by
          unfold isAbsoluteIRIScheme
          split
          · rename_i heq; cases heq
          · rename_i _ heq; injection heq with h1; exact False.elim (hne_col h1)
          · rename_i c' rest'' _ heq
            injection heq with h1 h2; subst h1; subst h2
            simp [hsc_c]
        simp [Except.map, hsch, ScanStepMatch]

private theorem scanIRITail_equiv {s : String} {len start : Nat} {cs : List Char}
    (hstop : len ≤ s.utf8ByteSize) (hstart_pos : 0 < start)
    (h : AtSlice s start len cs) :
    ScanStepMatch s len
      (scanIRITail s len start hstop)
      (match scanIRIChars [] cs with
       | .error e => .error e
       | .ok (iriChars, rest') =>
         if isAbsoluteIRIChars iriChars then
           .ok (some (.fullIRI (String.ofList iriChars), rest'))
         else .error "invalid iri") := by
  unfold scanIRITail
  cases cs with
  | nil =>
    have heq := (atSlice_nil_iff h).mp rfl; subst start
    rw [dite_eq_right (by omega)]
    simp [scanIRIChars, ScanStepMatch]
  | cons c tl =>
    have hlt := atSlice_cons_lt h
    rw [dite_eq_left hlt]
    dsimp only
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byte_ascii h (Nat.lt_of_lt_of_le hlt hstop) ha
      rw [hb, isAsciiAlphaByte_eq_isAsciiAlpha ha]
      by_cases hal : isAsciiAlpha c = true
      · rw [ite_eq_left hal]
        have hngt : (c == '>') = false := by
          have h1 := for_all_ascii (fun x => !isAsciiAlpha x || !(x == '>')) (by decide) c ha
          simp only [hal, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1; exact h1
        have hpre : AtSlice s start len ([c] ++ tl) := by simpa using h
        have hsch := scanIRIScheme_equiv hstop hstart_pos hpre hnext
        unfold scanIRIChars
        rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
        cases hsc : scanIRIChars [] tl with
        | error e => simpa [hsc, Except.map] using hsch
        | ok pr =>
          rcases pr with ⟨tailChars, rest'⟩
          simpa only [hsc, Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append, isAbsoluteIRIChars, hal, Bool.true_and] using hsch
      · rw [ite_eq_right (fun hc => False.elim (hal hc))]
        obtain ⟨e, herr⟩ := scanIRIBadScheme_is_error (s := s) (len := len)
          (start := start) (p := start) (hstop := hstop)
        rw [herr]
        unfold scanIRIChars
        by_cases hgt : (c == '>') = true
        · rw [ite_eq_left hgt]; simp [isAbsoluteIRIChars, ScanStepMatch]
        · rw [ite_eq_right (fun hc => False.elim (hgt hc)), scanIRIChars_acc]
          cases hsc : scanIRIChars [] tl with
          | error e => simp [Except.map, ScanStepMatch]
          | ok pr =>
            rcases pr with ⟨tailChars, rest'⟩
            simp [Except.map, isAbsoluteIRIChars, Bool.eq_false_iff.mpr hal, ScanStepMatch]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byte_nonAscii h (Nat.lt_of_lt_of_le hlt hstop) hna
      have hal_b : isAsciiAlphaByte (s.getUTF8Byte ⟨start⟩ (Nat.lt_of_lt_of_le hlt hstop)) = false := by
        have h1 := for_all_u8 (fun x => !(x >= 0x80) || !isAsciiAlphaByte x)
          (by decide) (by decide) (s.getUTF8Byte ⟨start⟩ (Nat.lt_of_lt_of_le hlt hstop))
        have hge' : s.getUTF8Byte ⟨start⟩ (Nat.lt_of_lt_of_le hlt hstop) >= 0x80 :=
          UInt8.le_iff_toNat_le.mpr hge
        simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
        exact h1
      rw [hal_b, ite_eq_right (by simp)]
      obtain ⟨e, herr⟩ := scanIRIBadScheme_is_error (s := s) (len := len)
        (start := start) (p := start) (hstop := hstop)
      rw [herr]
      have hngt : (c == '>') = false := beq_false_of_ne (char_ne_of_nonAscii hna (by decide))
      have hal_c : isAsciiAlpha c = false := by
        unfold isAsciiAlpha
        have hle : ∀ a b : Char, b.toNat < 0x80 → (a ≤ c && c ≤ b) = false := by
          intro a b hb
          apply Bool.eq_false_iff.mpr; intro hand
          have hle' : c ≤ b := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hand).2
          have : c.toNat ≤ b.toNat := Char.le_def.mp hle'
          omega
        simp [hle 'A' 'Z' (by decide), hle 'a' 'z' (by decide)]
      unfold scanIRIChars
      rw [ite_eq_right (by simp [hngt]), scanIRIChars_acc]
      cases hsc : scanIRIChars [] tl with
      | error e => simp [Except.map, ScanStepMatch]
      | ok pr =>
        rcases pr with ⟨tailChars, rest'⟩
        simp [Except.map, isAbsoluteIRIChars, hal_c, ScanStepMatch]

private theorem validStrBody_append_char {b : Bool} {pre : List Char} {c : Char}
    (hpre : ValidStrBody b pre) (hnq : c ≠ '"') (hnbs : c ≠ '\\') :
    ValidStrBody b (pre ++ [c]) := by
  induction hpre with
  | nil => exact .char hnq hnbs .nil
  | escQuote _ ih => exact .escQuote ih
  | escSlash _ ih => exact .escSlash ih
  | char h1 h2 _ ih => exact .char h1 h2 ih

private theorem validStrBody_append_escQuote {b : Bool} {pre : List Char}
    (hpre : ValidStrBody b pre) :
    ValidStrBody true (pre ++ ['\\', '"']) := by
  induction hpre with
  | nil => exact .escQuote .nil
  | escQuote _ ih => exact .escQuote ih
  | escSlash _ ih => exact .escSlash ih
  | char h1 h2 _ ih => exact .char h1 h2 ih

private theorem validStrBody_append_escSlash {b : Bool} {pre : List Char}
    (hpre : ValidStrBody b pre) :
    ValidStrBody true (pre ++ ['\\', '\\']) := by
  induction hpre with
  | nil => exact .escSlash .nil
  | escQuote _ ih => exact .escQuote ih
  | escSlash _ ih => exact .escSlash ih
  | char h1 h2 _ ih => exact .char h1 h2 ih

private theorem decodeEscChars_append_of_valid {b : Bool} {pre suf : List Char}
    (hpre : ValidStrBody b pre) :
    decodeEscChars (pre ++ suf) = decodeEscChars pre ++ decodeEscChars suf := by
  induction hpre with
  | nil => rfl
  | escQuote _ ih => simp [decodeEscChars, ih]
  | escSlash _ ih => simp [decodeEscChars, ih]
  | char _ hnbs _ ih =>
    simp only [List.cons_append, decodeEscChars_cons_ne hnbs, ih]

private theorem scanQuotedChars_acc (acc cs : List Char) :
    scanQuotedChars acc cs =
      (scanQuotedChars [] cs).map (fun (v, rest) => (acc.reverse ++ v, rest)) := by
  suffices ∀ n cs acc, cs.length ≤ n →
      scanQuotedChars acc cs =
        (scanQuotedChars [] cs).map (fun (v, rest) => (acc.reverse ++ v, rest)) from
    this cs.length cs acc (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro cs acc hlen
    cases cs with
    | nil => simp [scanQuotedChars, Except.map]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs acc hlen
    cases cs with
    | nil => simp [scanQuotedChars, Except.map]
    | cons c tl =>
      unfold scanQuotedChars
      by_cases hq : (c == '"') = true
      · simp [hq, Except.map]
      · rw [ite_eq_right (fun hc => False.elim (hq hc)),
            ite_eq_right (fun hc => False.elim (hq hc))]
        by_cases hbs : (c == '\\') = true
        · rw [ite_eq_left hbs, ite_eq_left hbs]
          cases tl with
          | nil => rfl
          | cons d tl2 =>
            dsimp only
            by_cases hdq : (d == '"') = true
            · rw [ite_eq_left hdq, ite_eq_left hdq,
                  ih tl2 ('"' :: acc) (by simp at hlen; omega),
                  ih tl2 ['"'] (by simp at hlen; omega)]
              cases scanQuotedChars [] tl2 <;> simp [Except.map, List.append_assoc]
            · rw [ite_eq_right (fun hc => False.elim (hdq hc)),
                  ite_eq_right (fun hc => False.elim (hdq hc))]
              by_cases hds : (d == '\\') = true
              · rw [ite_eq_left hds, ite_eq_left hds,
                    ih tl2 ('\\' :: acc) (by simp at hlen; omega),
                    ih tl2 ['\\'] (by simp at hlen; omega)]
                cases scanQuotedChars [] tl2 <;> simp [Except.map, List.append_assoc]
              · rw [ite_eq_right (fun hc => False.elim (hds hc)),
                    ite_eq_right (fun hc => False.elim (hds hc))]; rfl
        · rw [ite_eq_right (fun hc => False.elim (hbs hc)),
              ite_eq_right (fun hc => False.elim (hbs hc))]
          by_cases hx : isXMLChar c = true
          · rw [ite_eq_left hx, ite_eq_left hx,
                ih tl (c :: acc) (by simp at hlen; omega),
                ih tl [c] (by simp at hlen; omega)]
            cases scanQuotedChars [] tl <;> simp [Except.map, List.append_assoc]
          · rw [ite_eq_right (fun hc => False.elim (hx hc)),
                ite_eq_right (fun hc => False.elim (hx hc))]; rfl

private theorem scanStrTail_equiv {s : String} {len start : Nat} :
    ∀ {n p : Nat} {pre cs : List Char} {hasEsc : Bool},
      cs.length ≤ n →
      AtSlice s start len (pre ++ cs) →
      AtSlice s p len cs →
      ValidStrBody hasEsc pre →
      ScanStepMatch s len
        (scanStrTail s len start p hasEsc)
        (match scanQuotedChars [] cs with
         | .error e => .error e
         | .ok (valTail, rest') =>
           if isBoundaryHead rest' then
             .ok (some (.quotedStr (String.ofList (decodeEscChars pre ++ valTail)), rest'))
           else .error "missing boundary") := by
  intro n; induction n with
  | zero =>
    intro p pre cs hasEsc hlen _ hp _
    cases cs with
    | nil =>
      have heq := (atSlice_nil_iff hp).mp rfl; subst heq
      rw [scanStrTail, dite_eq_right (by omega)]
      simp [scanQuotedChars, ScanStepMatch]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p pre cs hasEsc hlen hpre hp hval
    cases cs with
    | nil =>
      have heq := (atSlice_nil_iff hp).mp rfl; subst heq
      rw [scanStrTail, dite_eq_right (by omega)]
      simp [scanQuotedChars, ScanStepMatch]
    | cons c tl =>
      have hlt := atSlice_cons_lt hp
      rw [scanStrTail, dite_eq_left hlt]
      dsimp only
      by_cases ha : c.toNat < 0x80
      · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii hp ha
        rw [hb]
        have hq_eq : (UInt8.ofNat c.toNat == 0x22) = (c == '"') :=
          beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x22) == (x == '"'))
            (by decide) c ha)
        have hbs_eq : (UInt8.ofNat c.toNat == 0x5C) = (c == '\\') :=
          beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x5C) == (x == '\\'))
            (by decide) c ha)
        rw [hq_eq, hbs_eq]
        by_cases hq : (c == '"') = true
        · rw [ite_eq_left hq]
          unfold scanQuotedChars
          rw [ite_eq_left hq]
          simp only [List.reverse_nil, List.append_nil]
          rw [isBoundaryAt_eq_isBoundaryHead hnext]
          by_cases hbnd : isBoundaryHead tl = true
          · rw [ite_eq_left hbnd, ite_eq_left hbnd]
            simp only [ScanStepMatch, tokToRef]
            have hdec := decodeStr_eq_of_valid (tok := ⟨.str, .none, start, p, hasEsc, p + 1⟩)
              hpre hp hval
            have hsp := atSlice_pos_eq_of_suffix hpre hp
            have ⟨_, hp1_le, _⟩ := atSlice_bounds hnext
            refine ⟨congrArg Token.quotedStr hdec, hnext, ?_⟩
            exact ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
                   fun h => (by cases h), fun _ => rfl,
                   fun h => (by rcases h with h | h | h <;> cases h),
                   fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                   fun h => (by rcases h with h | h | h <;> cases h)⟩
          · rw [ite_eq_right (fun hc => False.elim (hbnd hc)),
                ite_eq_right (fun hc => False.elim (hbnd hc))]
            trivial
        · rw [ite_eq_right (fun hc => False.elim (hq hc))]
          by_cases hbs : (c == '\\') = true
          · have hceq : c = '\\' := beq_iff_eq.mp hbs
            subst hceq
            rw [ite_eq_left (by decide)]
            cases tl with
            | nil =>
              have heq := (atSlice_nil_iff hnext).mp rfl
              rw [ite_eq_right (by omega)]
              unfold scanQuotedChars
              simp [ScanStepMatch]
            | cons d tl2 =>
              have hlt2 := atSlice_cons_lt hnext
              rw [ite_eq_left hlt2]
              by_cases had : d.toNat < 0x80
              · have ⟨hbd, _, hnext2⟩ := atSlice_cons_byteAt_ascii hnext had
                rw [hbd]
                have hd_eq : (UInt8.ofNat d.toNat == 0x22 || UInt8.ofNat d.toNat == 0x5C) =
                             (d == '"' || d == '\\') :=
                  beq_iff_eq.mp (for_all_ascii (fun x =>
                    (UInt8.ofNat x.toNat == 0x22 || UInt8.ofNat x.toNat == 0x5C) ==
                    (x == '"' || x == '\\')) (by decide) d had)
                rw [hd_eq]
                by_cases hdq : (d == '"') = true
                · have hdeq : d = '"' := beq_iff_eq.mp hdq; subst hdeq
                  rw [ite_eq_left (by decide)]
                  have hpre' : AtSlice s start len ((pre ++ ['\\', '"']) ++ tl2) := by
                    simpa [List.append_assoc] using hpre
                  have hval' := validStrBody_append_escQuote hval
                  have hrec := ih (by simp at hlen; omega) hpre' hnext2 hval'
                  have hdec_eq : decodeEscChars (pre ++ ['\\', '"']) = decodeEscChars pre ++ ['"'] := by
                    rw [decodeEscChars_append_of_valid hval]; rfl
                  unfold scanQuotedChars
                  simp only [show ('\\' == '"') = false by decide,
                             show ('\\' == '\\') = true by decide,
                             show ('"' == '"') = true by decide,
                             Bool.false_eq_true, ↓reduceIte]
                  rw [scanQuotedChars_acc]
                  cases hsq : scanQuotedChars [] tl2 with
                  | error e => simpa [hsq, Except.map] using hrec
                  | ok pr =>
                    rcases pr with ⟨vtail, rest'⟩
                    have happ : decodeEscChars (pre ++ ['\\', '"']) ++ vtail =
                                decodeEscChars pre ++ '"' :: vtail := by
                      rw [hdec_eq]; simp
                    simpa only [hsq, Except.map, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.singleton_append, happ] using hrec
                · by_cases hds : (d == '\\') = true
                  · have hdeq : d = '\\' := beq_iff_eq.mp hds; subst hdeq
                    rw [ite_eq_left (by decide)]
                    have hpre' : AtSlice s start len ((pre ++ ['\\', '\\']) ++ tl2) := by
                      simpa [List.append_assoc] using hpre
                    have hval' := validStrBody_append_escSlash hval
                    have hrec := ih (by simp at hlen; omega) hpre' hnext2 hval'
                    have hdec_eq : decodeEscChars (pre ++ ['\\', '\\']) = decodeEscChars pre ++ ['\\'] := by
                      rw [decodeEscChars_append_of_valid hval]; rfl
                    unfold scanQuotedChars
                    simp only [show ('\\' == '"') = false by decide,
                               show ('\\' == '\\') = true by decide,
                               Bool.false_eq_true, ↓reduceIte]
                    rw [scanQuotedChars_acc]
                    cases hsq : scanQuotedChars [] tl2 with
                    | error e => simpa [hsq, Except.map] using hrec
                    | ok pr =>
                      rcases pr with ⟨vtail, rest'⟩
                      have happ : decodeEscChars (pre ++ ['\\', '\\']) ++ vtail =
                                  decodeEscChars pre ++ '\\' :: vtail := by
                        rw [hdec_eq]; simp
                      simpa only [hsq, Except.map, List.reverse_cons, List.reverse_nil,
                        List.nil_append, List.singleton_append, happ] using hrec
                  · have hboth : (d == '"' || d == '\\') = false := by
                      simp [Bool.eq_false_iff.mpr hdq, Bool.eq_false_iff.mpr hds]
                    rw [ite_eq_right (by simp [hboth])]
                    unfold scanQuotedChars
                    simp [Bool.eq_false_iff.mpr hdq, Bool.eq_false_iff.mpr hds, ScanStepMatch]
              · have hnad : 0x80 ≤ d.toNat := by omega
                have hged := atSlice_cons_byteAt_nonAscii hnext hnad
                have hbd_f : (byteAt s (p + 1) == 0x22 || byteAt s (p + 1) == 0x5C) = false := by
                  have h1 := for_all_u8 (fun x => !(x >= 0x80) || !(x == 0x22 || x == 0x5C))
                    (by decide) (by decide) (byteAt s (p + 1))
                  have hge' : byteAt s (p + 1) >= 0x80 := UInt8.le_iff_toNat_le.mpr hged
                  simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
                  exact h1
                rw [ite_eq_right (by simp [hbd_f])]
                have hdq : (d == '"') = false := beq_false_of_ne (char_ne_of_nonAscii hnad (by decide))
                have hds : (d == '\\') = false := beq_false_of_ne (char_ne_of_nonAscii hnad (by decide))
                unfold scanQuotedChars
                simp [hdq, hds, ScanStepMatch]
          · rw [ite_eq_right (fun hc => False.elim (hbs hc))]
            have hblt : UInt8.ofNat c.toNat < 0x80 :=
              UInt8.lt_iff_toNat_lt.mpr (by rw [ascii_byte_toNat ha]; exact ha)
            rw [ite_eq_left hblt, ← isXMLChar_ascii ha]
            have hnq : c ≠ '"' := fun he => hq (beq_iff_eq.mpr he)
            have hnbs : c ≠ '\\' := fun he => hbs (beq_iff_eq.mpr he)
            by_cases hx : isXMLChar c = true
            · rw [ite_eq_left hx]
              have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
                simpa [List.append_assoc] using hpre
              have hval' := validStrBody_append_char hval hnq hnbs
              have hrec := ih (by simp at hlen; omega) hpre' hnext hval'
              have hdec_eq : decodeEscChars (pre ++ [c]) = decodeEscChars pre ++ [c] := by
                rw [decodeEscChars_append_of_valid hval, decodeEscChars_cons_ne hnbs]; rfl
              unfold scanQuotedChars
              rw [ite_eq_right (fun hc => False.elim (hq hc)),
                  ite_eq_right (fun hc => False.elim (hbs hc)),
                  ite_eq_left hx, scanQuotedChars_acc]
              cases hsq : scanQuotedChars [] tl with
              | error e => simpa [hsq, Except.map] using hrec
              | ok pr =>
                rcases pr with ⟨vtail, rest'⟩
                have happ : decodeEscChars (pre ++ [c]) ++ vtail =
                            decodeEscChars pre ++ c :: vtail := by
                  rw [hdec_eq]; simp
                simpa only [hsq, Except.map, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.singleton_append, happ] using hrec
            · rw [ite_eq_right (fun hc => False.elim (hx hc))]
              unfold scanQuotedChars
              rw [ite_eq_right (fun hc => False.elim (hq hc)),
                  ite_eq_right (fun hc => False.elim (hbs hc)),
                  ite_eq_right (fun hc => False.elim (hx hc))]
              trivial
      · have hna : 0x80 ≤ c.toNat := by omega
        have hge := atSlice_cons_byteAt_nonAscii hp hna
        have hq_b : (byteAt s p == 0x22) = false := by
          apply Bool.eq_false_iff.mpr; intro heq
          have htn := congrArg UInt8.toNat (beq_iff_eq.mp heq)
          have : (0x22 : UInt8).toNat = 34 := by decide
          omega
        have hbs_b : (byteAt s p == 0x5C) = false := by
          apply Bool.eq_false_iff.mpr; intro heq
          have htn := congrArg UInt8.toNat (beq_iff_eq.mp heq)
          have : (0x5C : UInt8).toNat = 92 := by decide
          omega
        have hblt : ¬ byteAt s p < 0x80 := fun hc => by
          have hlt' : (byteAt s p).toNat < (0x80 : UInt8).toNat := UInt8.lt_iff_toNat_lt.mp hc
          have : (0x80 : UInt8).toNat = 128 := by decide
          omega
        rw [hq_b, ite_eq_right (by simp), hbs_b, ite_eq_right (by simp),
            ite_eq_right (fun hc => False.elim (hblt hc))]
        have hget := atSlice_cons_get hp
        have ⟨hnextIdx, hnext⟩ := atSlice_cons_next hp
        rw [hget]
        have hnq : c ≠ '"' := char_ne_of_nonAscii hna (by decide)
        have hnbs : c ≠ '\\' := char_ne_of_nonAscii hna (by decide)
        have hq_c : (c == '"') = false := beq_false_of_ne hnq
        have hbs_c : (c == '\\') = false := beq_false_of_ne hnbs
        by_cases hx : isXMLChar c = true
        · rw [ite_eq_left hx, hnextIdx]
          have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
            simpa [List.append_assoc] using hpre
          have hval' := validStrBody_append_char hval hnq hnbs
          have hrec := ih (by simp at hlen; omega) hpre' hnext hval'
          have hdec_eq : decodeEscChars (pre ++ [c]) = decodeEscChars pre ++ [c] := by
            rw [decodeEscChars_append_of_valid hval, decodeEscChars_cons_ne hnbs]; rfl
          unfold scanQuotedChars
          rw [ite_eq_right (by simp [hq_c]), ite_eq_right (by simp [hbs_c]),
              ite_eq_left hx, scanQuotedChars_acc]
          cases hsq : scanQuotedChars [] tl with
          | error e => simpa [hsq, Except.map] using hrec
          | ok pr =>
            rcases pr with ⟨vtail, rest'⟩
            have happ : decodeEscChars (pre ++ [c]) ++ vtail =
                        decodeEscChars pre ++ c :: vtail := by
              rw [hdec_eq]; simp
            simpa only [hsq, Except.map, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.singleton_append, happ] using hrec
        · rw [ite_eq_right (fun hc => False.elim (hx hc))]
          unfold scanQuotedChars
          rw [ite_eq_right (by simp [hq_c]), ite_eq_right (by simp [hbs_c]),
              ite_eq_right (fun hc => False.elim (hx hc))]
          trivial

private theorem spanLangChars_acc (acc cs : List Char) :
    spanLangChars acc cs =
      let pr := spanLangChars [] cs
      (acc.reverse ++ pr.1, pr.2) := by
  induction cs generalizing acc with
  | nil => simp [spanLangChars]
  | cons c tl ih =>
    unfold spanLangChars
    by_cases hl : isLangTagChar c = true
    · rw [ite_eq_left hl, ite_eq_left hl, ih (c :: acc), ih [c]]
      simp [List.append_assoc]
    · rw [ite_eq_right (fun hc => False.elim (hl hc)),
          ite_eq_right (fun hc => False.elim (hl hc))]
      simp

private theorem isBCP47LanguageTagChars_nil : isBCP47LanguageTagChars [] = false := by
  decide

private theorem scanLangTail_equiv {s : String} {len start : Nat} {pre : List Char} :
    ∀ {p : Nat} {cs : List Char},
      AtSlice s start len (pre ++ cs) →
      AtSlice s p len cs →
      ScanStepMatch s len
        (scanLangTail s len start p)
        (let pair := spanLangChars [] cs
         let full := pre ++ pair.1
         if full.isEmpty then .error "empty lang"
         else if !isBCP47LanguageTagChars full then .error "bad lang"
         else if !isBoundaryHead pair.2 then .error "bad bnd"
         else .ok (some (.langTag (String.ofList full), pair.2))) := by
  intro p cs
  induction cs generalizing pre p with
  | nil =>
    intro hpre hp
    have heq := (atSlice_nil_iff hp).mp rfl; subst p
    rw [scanLangTail, dite_eq_right (by omega), isBoundaryAt_eq_isBoundaryHead hp]
    simp only [spanLangChars, List.reverse_nil, List.append_nil, isBoundaryHead, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte]
    have hraw : rawExtract s start len = String.ofList pre := atSlice_rawExtract hpre hp
    rw [hraw]
    unfold isBCP47LanguageTag
    rw [String.toList_ofList]
    cases pre with
    | nil =>
      rw [isBCP47LanguageTagChars_nil]; simp [ScanStepMatch]
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases htag : isBCP47LanguageTagChars (a :: as) = true
      · rw [ite_eq_left htag]
        simp only [htag, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ScanStepMatch, tokToRef,
                   hraw]
        have hsp := atSlice_pos_eq_of_suffix hpre hp
        refine ⟨trivial, hp, ?_⟩
        exact ⟨⟨by dsimp only; omega, Nat.le_refl _, Nat.le_refl _⟩, fun h => (by cases h), fun _ => rfl,
               fun h => (by rcases h with h | h | h <;> cases h),
               fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
               fun h => (by rcases h with h | h | h <;> cases h)⟩
      · rw [ite_eq_right (fun hc => False.elim (htag hc))]
        have htagf : isBCP47LanguageTagChars (a :: as) = false := Bool.eq_false_iff.mpr htag
        simp [htagf, ScanStepMatch]
  | cons c tl ih =>
    intro hpre hp
    have hlt := atSlice_cons_lt hp
    rw [scanLangTail, dite_eq_left hlt]
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byteAt_ascii hp ha
      rw [hb, isLangTagByte_eq_isLangTagChar ha]
      by_cases hl : isLangTagChar c = true
      · rw [ite_eq_left hl]
        have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
          simpa [List.append_assoc] using hpre
        have hrec := ih (pre := pre ++ [c]) hpre' hnext
        unfold spanLangChars
        rw [ite_eq_left hl, spanLangChars_acc]
        simpa [List.append_assoc] using hrec
      · rw [ite_eq_right (fun hc => False.elim (hl hc)), isBoundaryAt_eq_isBoundaryHead hp]
        unfold spanLangChars
        rw [ite_eq_right (fun hc => False.elim (hl hc))]
        simp only [List.reverse_nil, List.append_nil]
        by_cases hbnd : isBoundaryHead (c :: tl) = true
        · simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hraw : rawExtract s start p = String.ofList pre := atSlice_rawExtract hpre hp
          rw [hraw]
          unfold isBCP47LanguageTag
          rw [String.toList_ofList]
          cases pre with
          | nil =>
            rw [isBCP47LanguageTagChars_nil]; simp [ScanStepMatch]
          | cons a as =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            by_cases htag : isBCP47LanguageTagChars (a :: as) = true
            · rw [ite_eq_left htag]
              simp only [htag, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ScanStepMatch,
                         tokToRef, hraw]
              have hsp := atSlice_pos_eq_of_suffix hpre hp
              have ⟨_, hp_le, _⟩ := atSlice_bounds hp
              refine ⟨trivial, hp, ?_⟩
              exact ⟨⟨by dsimp only; omega, Nat.le_refl _, hp_le⟩, fun h => (by cases h), fun _ => rfl,
                     fun h => (by rcases h with h | h | h <;> cases h),
                     fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                     fun h => (by rcases h with h | h | h <;> cases h)⟩
            · rw [ite_eq_right (fun hc => False.elim (htag hc))]
              simp [Bool.eq_false_iff.mpr htag, ScanStepMatch]
        · have hbndf : isBoundaryHead (c :: tl) = false := Bool.eq_false_iff.mpr hbnd
          simp only [hbndf, Bool.not_false, ↓reduceIte]
          cases pre with
          | nil => simp [ScanStepMatch]
          | cons a as =>
            by_cases htag : isBCP47LanguageTagChars (a :: as) = true <;> simp [htag, ScanStepMatch]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byteAt_nonAscii hp hna
      have hl_b : isLangTagByte (byteAt s p) = false := by
        have h1 := for_all_u8 (fun x => !(x >= 0x80) || !isLangTagByte x)
          (by decide) (by decide) (byteAt s p)
        have hge' : byteAt s p >= 0x80 := UInt8.le_iff_toNat_le.mpr hge
        simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
        exact h1
      have hl_c : isLangTagChar c = false := isLangTagChar_nonAscii hna
      have hbndf : isBoundaryHead (c :: tl) = false := isBoundaryHead_nonAscii hna
      rw [hl_b, ite_eq_right (by simp), isBoundaryAt_eq_isBoundaryHead hp, hbndf]
      simp only [Bool.not_false, ↓reduceIte]
      rw [show spanLangChars [] (c :: tl) = ([], c :: tl) by simp [spanLangChars, hl_c]]
      simp only [List.append_nil, hbndf, Bool.not_false, ↓reduceIte]
      cases pre with
      | nil => simp [ScanStepMatch]
      | cons a as =>
        by_cases htag : isBCP47LanguageTagChars (a :: as) = true <;> simp [htag, ScanStepMatch]

private theorem spanE2Chars_acc (acc cs : List Char) :
    spanE2Chars acc cs =
      let pr := spanE2Chars [] cs
      (acc.reverse ++ pr.1, pr.2) := by
  induction cs generalizing acc with
  | nil => simp [spanE2Chars]
  | cons c tl ih =>
    unfold spanE2Chars
    by_cases he : isE2LocalChar c = true
    · rw [ite_eq_left he, ite_eq_left he, ih (c :: acc), ih [c]]
      simp [List.append_assoc]
    · rw [ite_eq_right (fun hc => False.elim (he hc)),
          ite_eq_right (fun hc => False.elim (he hc))]
      simp

/-- Invariant tracking the first colon offset `colonPos` during `scanWordTail`. -/
def ColonInv (s : String) (len start _p colonPos : Nat) (pre : List Char) (tail : List Char) :
    Prop :=
  match splitFirstColon [] pre with
  | none => colonPos = len
  | some (before, after) =>
    colonPos < len ∧
    AtSlice s start len (before ++ (':' :: after ++ tail)) ∧
    AtSlice s colonPos len (':' :: after ++ tail)

private theorem splitFirstColon_append_noColon {pre suf : List Char}
    (hpre : splitFirstColon [] pre = none) :
    splitFirstColon [] (pre ++ suf) =
      (splitFirstColon [] suf).map (fun (a, b) => (pre ++ a, b)) := by
  induction pre with
  | nil => simp
  | cons c tl ih =>
    by_cases hc : c = ':'
    · subst hc; simp [splitFirstColon] at hpre
    · rw [splitFirstColon_cons_ne hc, splitFirstColon_acc] at hpre
      have htl : splitFirstColon [] tl = none := by
        cases h : splitFirstColon [] tl <;> simp [h] at hpre; rfl
      rw [List.cons_append, splitFirstColon_cons_ne hc, splitFirstColon_acc, ih htl]
      cases splitFirstColon [] suf <;> simp

private theorem splitFirstColon_append_some {pre suf before after : List Char}
    (hpre : splitFirstColon [] pre = some (before, after)) :
    splitFirstColon [] (pre ++ suf) = some (before, after ++ suf) := by
  induction pre generalizing before after with
  | nil => simp [splitFirstColon] at hpre
  | cons c tl ih =>
    by_cases hc : c = ':'
    · subst hc
      simp only [splitFirstColon, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at hpre
      rcases hpre with ⟨rfl, rfl⟩
      simp [splitFirstColon]
    · rw [splitFirstColon_cons_ne hc, splitFirstColon_acc] at hpre
      cases h : splitFirstColon [] tl with
      | none => simp [h] at hpre
      | some pr =>
        rcases pr with ⟨b', a'⟩
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append] at hpre
        rcases hpre with ⟨rfl, rfl⟩
        rw [List.cons_append, splitFirstColon_cons_ne hc, splitFirstColon_acc, ih h]
        simp

private theorem classifyWordRange_equiv {s : String} {len start stop colonPos : Nat}
    {w tail : List Char} (hne : w ≠ [])
    (hstart : AtSlice s start len (w ++ tail))
    (hstop : AtSlice s stop len tail)
    (hcol : ColonInv s len start stop colonPos w tail) :
    ScanStepMatch s len
      (classifyWordRange s len start stop colonPos)
      (if !isBoundaryHead tail then .error "missing boundary"
       else
         match classifyWord w with
         | .error e => .error e
         | .ok tok => .ok (some (tok, tail))) := by
  have hstop_pos : 0 < stop := by
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons c cs =>
      have := atSlice_pos_eq_of_suffix hstart hstop
      simp only [charsBytes_cons] at this
      have := Char.utf8Size_pos c
      omega
  have ⟨_, hstop_le, _⟩ := atSlice_bounds hstop
  have hss_le : start ≤ stop := by
    have := atSlice_pos_eq_of_suffix hstart hstop; omega
  unfold classifyWordRange
  rw [isBoundaryAt_eq_isBoundaryHead hstop]
  by_cases hbnd : isBoundaryHead tail = true
  · simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold ColonInv at hcol
    unfold classifyWord
    cases hsc : splitFirstColon [] w with
    | some pr =>
      rcases pr with ⟨before, after⟩
      rw [hsc] at hcol
      rcases hcol with ⟨hcol_lt, hpre_col, hcol_at⟩
      have hcol_next : AtSlice s (colonPos + 1) len (after ++ tail) :=
        (atSlice_cons_byteAt_ascii hcol_at (by decide)).2.2
      have hcol_pos_eq := atSlice_pos_eq_of_suffix hpre_col hcol_at
      have hafter_pos_eq := atSlice_pos_eq_of_suffix hcol_next hstop
      have hw_eq : w = before ++ (':' :: after) := by
        have h1 := atSlice_rawExtract hstart hstop
        have h2 := atSlice_rawExtract (mid := before ++ ':' :: after)
          (by simpa [List.append_assoc] using hpre_col) hstop
        rw [h1] at h2
        have h3 := congrArg String.toList h2
        simpa [String.toList_ofList] using h3
      have hraw_w : rawExtract s start stop = String.ofList w := atSlice_rawExtract hstart hstop
      have hsplit_w : splitPrefixFast (rawExtract s start stop) =
          some (String.ofList before, String.ofList after) := by
        rw [hraw_w, splitPrefixFast_eq_splitFirstColon, hsc]; rfl
      rw [ite_eq_left hcol_lt]
      by_cases hbefore_nil : before = []
      · subst hbefore_nil
        have hcol_eq_start : colonPos = start := by simpa using hcol_pos_eq
        rw [ite_eq_left (beq_iff_eq.mpr hcol_eq_start)]
        simp only [show (([] : List Char) == ['_']) = false by decide,
                   List.isEmpty_nil, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        cases after with
        | nil =>
          have hstop_eq : colonPos + 1 = stop := by simpa using hafter_pos_eq.symm
          rw [ite_eq_left (beq_iff_eq.mpr hstop_eq)]
          simp only [List.isEmpty_nil, ↓reduceIte, ScanStepMatch]
          have hsub1 : stop - 1 = start := by omega
          have hraw_pfx : rawExtract s start (stop - 1) = String.ofList [] := by
            rw [hsub1]; unfold rawExtract String.Pos.Raw.extract; simp
          refine ⟨by simp [tokToRef, hraw_pfx], hstop, ?_⟩
          refine ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, fun h => (by cases h), fun _ => rfl,
                  fun _ => hstop_pos, ?_, fun h => (by cases h), fun h => (by cases h),
                  fun _ => ⟨w, atSlice_sub hstart hstop⟩⟩
          intro _
          refine ⟨"", by simp [tokToRef, hraw_pfx], ?_, hraw_pfx, by simpa using hsplit_w⟩
          rw [hraw_w, hw_eq]; rfl
        | cons a as =>
          have hstop_ne : colonPos + 1 ≠ stop := by
            have := Char.utf8Size_pos a
            simp only [charsBytes_cons] at hafter_pos_eq; omega
          rw [ite_eq_right (by simp [hstop_ne])]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ScanStepMatch]
          refine ⟨by simp [tokToRef, hsplit_w], hstop, ?_⟩
          refine ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, fun h => (by cases h), fun _ => rfl,
                  fun _ => hstop_pos, fun h => (by cases h), ?_, fun h => (by cases h),
                  fun _ => ⟨w, atSlice_sub hstart hstop⟩⟩
          intro _
          refine ⟨"", String.ofList (a :: as), by simp [tokToRef, hsplit_w], ?_,
                  by simpa using hsplit_w⟩
          rw [hraw_w, hw_eq]; simp
      · have hcol_ne_start : colonPos ≠ start := by
          cases before with
          | nil => exact False.elim (hbefore_nil rfl)
          | cons b bs =>
            simp only [charsBytes_cons] at hcol_pos_eq
            have := Char.utf8Size_pos b; omega
        rw [ite_eq_right (by simp [hcol_ne_start])]
        by_cases hunder : before = ['_']
        · subst hunder
          have hcol_eq : colonPos = start + 1 := by
            have hsz : charsBytes ['_'] = 1 := by decide
            rw [hsz] at hcol_pos_eq; exact hcol_pos_eq
          have hb0 : byteAt s start = 0x5F := by
            have ⟨hb, _, _⟩ := atSlice_cons_byteAt_ascii hpre_col (by decide)
            rw [hb]; decide
          have hcond : ((colonPos == start + 1) && (byteAt s start == 0x5F)) = true := by
            simp [hcol_eq, hb0]
          rw [ite_eq_left hcond]
          simp only [show ((['_'] : List Char) == ['_']) = true by decide, ↓reduceIte]
          cases after with
          | nil =>
            have hstop_eq : colonPos + 1 = stop := by simpa using hafter_pos_eq.symm
            rw [ite_eq_left (beq_iff_eq.mpr hstop_eq)]
            simp [ScanStepMatch]
          | cons a as =>
            have hstop_ne : colonPos + 1 ≠ stop := by
              have := Char.utf8Size_pos a
              simp only [charsBytes_cons] at hafter_pos_eq; omega
            rw [ite_eq_right (by simp [hstop_ne])]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ScanStepMatch]
            have hraw_lid : rawExtract s (start + 2) stop = String.ofList (a :: as) := by
              have h2 : start + 2 = colonPos + 1 := by omega
              rw [h2]; exact atSlice_rawExtract hcol_next hstop
            refine ⟨by simp [tokToRef, hraw_lid], hstop, ?_⟩
            refine ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, fun h => (by cases h), fun _ => rfl,
                    fun h => (by rcases h with h | h | h <;> cases h),
                    fun h => (by cases h), fun h => (by cases h), ?_,
                    fun h => (by rcases h with h | h | h <;> cases h)⟩
            intro _
            exact ⟨String.ofList (a :: as), by simp [tokToRef, hraw_lid], hraw_lid⟩
        · have hcond_f : ((colonPos == start + 1) && (byteAt s start == 0x5F)) = false := by
            apply Bool.eq_false_iff.mpr
            intro hand
            simp only [Bool.and_eq_true, beq_iff_eq] at hand
            rcases hand with ⟨hce, hb0⟩
            cases before with
            | nil => exact hbefore_nil rfl
            | cons b bs =>
              simp only [charsBytes_cons] at hcol_pos_eq
              have hpos_b := Char.utf8Size_pos b
              have hsz1 : b.utf8Size = 1 := by omega
              have hba : b.toNat < 0x80 := by
                have := Char.utf8Size_eq_one_iff.mp hsz1
                change b.toNat ≤ 127 at this; omega
              have ⟨hb_eq, _, _⟩ := atSlice_cons_byteAt_ascii hpre_col hba
              rw [hb_eq] at hb0
              have htn := congrArg UInt8.toNat hb0
              rw [ascii_byte_toNat hba] at htn
              have hbeq : b = '_' := Char.ext (by
                apply UInt32.toNat_inj.mp; change b.toNat = '_'.toNat; rw [htn]; decide)
              cases bs with
              | nil => exact hunder (by subst hbeq; rfl)
              | cons b2 bs2 =>
                simp only [charsBytes_cons] at hcol_pos_eq
                have := Char.utf8Size_pos b2; omega
          rw [ite_eq_right (by simp [hcond_f])]
          have hunder_f : (before == ['_']) = false := beq_false_of_ne hunder
          have hnil_f : before.isEmpty = false := by
            cases before with
            | nil => exact False.elim (hbefore_nil rfl)
            | cons _ _ => rfl
          simp only [hunder_f, hnil_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [isPNPrefixRange_eq hpre_col hcol_at]
          by_cases hpn : isPNPrefixChars before = true
          · rw [ite_eq_left hpn, ite_eq_left hpn]
            cases after with
            | nil =>
              have hstop_eq : colonPos + 1 = stop := by simpa using hafter_pos_eq.symm
              rw [ite_eq_left (beq_iff_eq.mpr hstop_eq)]
              simp only [List.isEmpty_nil, ↓reduceIte, ScanStepMatch]
              have hsub1 : stop - 1 = colonPos := by omega
              have hraw_pfx : rawExtract s start (stop - 1) = String.ofList before := by
                rw [hsub1]; exact atSlice_rawExtract hpre_col hcol_at
              refine ⟨by simp [tokToRef, hraw_pfx], hstop, ?_⟩
              refine ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, fun h => (by cases h), fun _ => rfl,
                      fun _ => hstop_pos, ?_, fun h => (by cases h), fun h => (by cases h),
                      fun _ => ⟨w, atSlice_sub hstart hstop⟩⟩
              intro _
              refine ⟨String.ofList before, by simp [tokToRef, hraw_pfx], ?_, hraw_pfx,
                      by simpa using hsplit_w⟩
              rw [hraw_w, hw_eq, String.ofList_append]
            | cons a as =>
              have hstop_ne : colonPos + 1 ≠ stop := by
                have := Char.utf8Size_pos a
                simp only [charsBytes_cons] at hafter_pos_eq; omega
              rw [ite_eq_right (by simp [hstop_ne])]
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ScanStepMatch]
              refine ⟨by simp [tokToRef, hsplit_w], hstop, ?_⟩
              refine ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, fun h => (by cases h), fun _ => rfl,
                      fun _ => hstop_pos, fun h => (by cases h), ?_, fun h => (by cases h),
                      fun _ => ⟨w, atSlice_sub hstart hstop⟩⟩
              intro _
              refine ⟨String.ofList before, String.ofList (a :: as),
                      by simp [tokToRef, hsplit_w], ?_, hsplit_w⟩
              rw [hraw_w, hw_eq, String.ofList_append]
              change String.ofList before ++ String.ofList (':' :: a :: as) =
                String.ofList before ++ ":" ++ String.ofList (a :: as)
              rw [show (':' :: a :: as) = [':'] ++ (a :: as) from rfl, String.ofList_append,
                  String.append_assoc]
          · rw [ite_eq_right (fun hc => False.elim (hpn hc)),
                ite_eq_right (fun hc => False.elim (hpn hc))]
            trivial
    | none =>
      rw [hsc] at hcol
      rw [ite_eq_right (by omega)]
      cases w with
      | nil => exact False.elim (hne rfl)
      | cons c cs =>
        dsimp only
        have hraw_w : rawExtract s start stop = String.ofList (c :: cs) :=
          atSlice_rawExtract hstart hstop
        have hbd0_eq : isAsciiDigitByte (byteAt s start) = isAsciiDigit c := by
          by_cases ha : c.toNat < 0x80
          · have ⟨hb, _, _⟩ := atSlice_cons_byteAt_ascii hstart ha
            rw [hb, isAsciiDigitByte_eq_isAsciiDigit ha]
          · have hna : 0x80 ≤ c.toNat := by omega
            have hge := atSlice_cons_byteAt_nonAscii hstart hna
            have h1 := for_all_u8 (fun x => !(x >= 0x80) || !isAsciiDigitByte x)
              (by decide) (by decide) (byteAt s start)
            have hge' : byteAt s start >= 0x80 := UInt8.le_iff_toNat_le.mpr hge
            simp only [decide_eq_true hge', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
            have h2 : isAsciiDigit c = false := by
              unfold isAsciiDigit; apply Bool.eq_false_iff.mpr; intro hand
              have hle' : c ≤ '9' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hand).2
              have : c.toNat ≤ '9'.toNat := Char.le_def.mp hle'
              have : '9'.toNat = 57 := by decide
              omega
            rw [h1, h2]
        rw [hbd0_eq]
        by_cases hd0 : isAsciiDigit c = true
        · rw [ite_eq_left hd0, allDigitsRange_eq hstart hstop]
          simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and]
          by_cases hall : (c :: cs).all isAsciiDigit = true
          · rw [ite_eq_left hall, ite_eq_left hall]
            simp only [ScanStepMatch, tokToRef]
            refine ⟨congrArg Token.nat (parseNatRange_eq hstart hstop hall), hstop, ?_⟩
            exact ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, fun h => (by cases h), fun _ => rfl,
                   fun h => (by rcases h with h | h | h <;> cases h),
                   fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                   fun h => (by rcases h with h | h | h <;> cases h)⟩
          · rw [ite_eq_right (fun hc => False.elim (hall hc)),
                ite_eq_right (fun hc => False.elim (hall hc))]
            have hnkw : isKeyword (String.ofList (c :: cs)) = false := by
              cases hkw : isKeyword (String.ofList (c :: cs))
              · rfl
              · obtain ⟨k, hk⟩ := (isKeyword_iff_exists_kwTag _).mp hkw
                have hd_f : ∀ k : KwTag, ∀ str, kwTagToString k = some str →
                    isAsciiDigit (str.toList.headD ' ') = false := by
                  intro k' str' hk'
                  cases k' with
                  | none => cases hk'
                  | _ => simp only [kwTagToString, Option.some.injEq] at hk'; subst hk'; decide
                have hbad := hd_f k (String.ofList (c :: cs)) hk
                rw [String.toList_ofList] at hbad
                simp [hd0] at hbad
            rw [hnkw]; trivial
        · rw [ite_eq_right (fun hc => False.elim (hd0 hc))]
          have hall_f : (c :: cs).all isAsciiDigit = false := by
            simp [List.all_cons, Bool.eq_false_iff.mpr hd0]
          rw [matchKeywordRange_eq_stringToKwTag hstart hstop, stringToKwTag_ne_none_iff]
          simp only [hall_f, Bool.false_eq_true, ↓reduceIte]
          by_cases hkw : isKeyword (String.ofList (c :: cs)) = true
          · rw [ite_eq_left hkw, ite_eq_left hkw]
            simp only [ScanStepMatch, tokToRef, hraw_w]
            refine ⟨trivial, hstop, ?_⟩
            refine ⟨⟨hss_le, Nat.le_refl _, hstop_le⟩, ?_, fun h => False.elim (h rfl),
                    fun h => (by rcases h with h | h | h <;> cases h),
                    fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                    fun h => (by rcases h with h | h | h <;> cases h)⟩
            intro _
            dsimp only
            rw [hraw_w, kwTagToString_stringToKwTag, ite_eq_left hkw]
          · rw [ite_eq_right (fun hc => False.elim (hkw hc)),
                ite_eq_right (fun hc => False.elim (hkw hc))]
            trivial
  · have hbndf : isBoundaryHead tail = false := Bool.eq_false_iff.mpr hbnd
    simp [hbndf, ScanStepMatch]

private theorem scanWordTail_equiv {s : String} {len start : Nat}
    (hstop : len ≤ s.utf8ByteSize) :
    ∀ {p colonPos : Nat} {pre cs : List Char},
      pre ≠ [] →
      AtSlice s start len (pre ++ cs) →
      AtSlice s p len cs →
      ColonInv s len start p colonPos pre cs →
      ScanStepMatch s len
        (scanWordTail s len start p colonPos hstop)
        (let pair := spanE2Chars [] cs
         if !isBoundaryHead pair.2 then .error "missing boundary"
         else
           match classifyWord (pre ++ pair.1) with
           | .error e => .error e
           | .ok tok => .ok (some (tok, pair.2))) := by
  intro p colonPos pre cs
  induction cs generalizing p colonPos pre with
  | nil =>
    intro hne hpre hp hcol
    have heq := (atSlice_nil_iff hp).mp rfl; subst p
    rw [scanWordTail, dite_eq_right (by omega)]
    simpa [spanE2Chars] using classifyWordRange_equiv hne hpre hp hcol
  | cons c tl ih =>
    intro hne hpre hp hcol
    have hlt := atSlice_cons_lt hp
    rw [scanWordTail, dite_eq_left hlt]
    dsimp only
    generalize hcv : wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) = cls
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byte_ascii hp (Nat.lt_of_lt_of_le hlt hstop) ha
      have hnge : ¬ (UInt8.ofNat c.toNat >= 0x80) := by
        intro hge
        have hge_nat := UInt8.le_iff_toNat_le.mp hge
        have h128 : (0x80 : UInt8).toNat = 128 := by decide
        rw [ascii_byte_toNat ha] at hge_nat; omega
      have hcol_eq : (UInt8.ofNat c.toNat == 0x3A) = (c == ':') :=
        beq_iff_eq.mp (for_all_ascii (fun x => (UInt8.ofNat x.toNat == 0x3A) == (x == ':'))
          (by decide) c ha)
      have hcls : cls = (if c == ':' then 2 else if isE2LocalChar c then 1 else 0) := by
        rw [← hcv, hb, wordByteClass_eq, ite_eq_right hnge, hcol_eq,
            isAsciiE2LocalByte_eq_isE2LocalChar ha]
      by_cases hc : (c == ':') = true
      · have hceq : c = ':' := beq_iff_eq.mp hc; subst hceq
        have hcls2 : cls = 2 := by rw [hcls]; decide
        subst hcls2
        simp only [show ((2 : UInt8) == 1) = false by decide,
                   show ((2 : UInt8) == 2) = true by decide,
                   Bool.false_eq_true, ↓reduceIte]
        have he2 : isE2LocalChar ':' = true := by decide
        have hpre' : AtSlice s start len ((pre ++ [':']) ++ tl) := by
          simpa [List.append_assoc] using hpre
        have hcol' : ColonInv s len start (p + 1) (if colonPos == len then p else colonPos)
            (pre ++ [':']) tl := by
          unfold ColonInv at hcol ⊢
          cases hsc : splitFirstColon [] pre with
          | none =>
            rw [hsc] at hcol; subst colonPos
            rw [splitFirstColon_append_noColon hsc]
            simp only [splitFirstColon, List.reverse_nil, Option.map_some, List.append_nil,
                       beq_self_eq_true, ↓reduceIte]
            exact ⟨hlt, by simpa using hpre, by simpa using hp⟩
          | some pr =>
            rcases pr with ⟨b, a⟩
            rw [hsc] at hcol
            rcases hcol with ⟨hclt, h1, h2⟩
            rw [splitFirstColon_append_some hsc]
            have hne_len : (colonPos == len) = false := beq_false_of_ne (by omega)
            rw [ite_eq_right (by simp [hne_len])]
            exact ⟨hclt, by simpa [List.append_assoc] using h1,
                   by simpa [List.append_assoc] using h2⟩
        have hrec := ih (by simp) hpre' hnext hcol'
        unfold spanE2Chars
        rw [ite_eq_left he2, spanE2Chars_acc]
        simpa [List.append_assoc] using hrec
      · have hne_col : c ≠ ':' := fun he => hc (beq_iff_eq.mpr he)
        by_cases he2 : isE2LocalChar c = true
        · have hcls1 : cls = 1 := by
            rw [hcls, ite_eq_right (fun hc' => False.elim (hc hc')), ite_eq_left he2]
          subst hcls1
          simp only [show ((1 : UInt8) == 1) = true by decide, ↓reduceIte]
          have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
            simpa [List.append_assoc] using hpre
          have hcol' : ColonInv s len start (p + 1) colonPos (pre ++ [c]) tl := by
            unfold ColonInv at hcol ⊢
            cases hsc : splitFirstColon [] pre with
            | none =>
              rw [hsc] at hcol
              rw [splitFirstColon_append_noColon hsc, splitFirstColon_cons_ne hne_col]
              exact hcol
            | some pr =>
              rcases pr with ⟨b, a⟩
              rw [hsc] at hcol
              rcases hcol with ⟨hclt, h1, h2⟩
              rw [splitFirstColon_append_some hsc]
              exact ⟨hclt, by simpa [List.append_assoc] using h1,
                     by simpa [List.append_assoc] using h2⟩
          have hrec := ih (by simp) hpre' hnext hcol'
          unfold spanE2Chars
          rw [ite_eq_left he2, spanE2Chars_acc]
          simpa [List.append_assoc] using hrec
        · have hcls0 : cls = 0 := by
            rw [hcls, ite_eq_right (fun hc' => False.elim (hc hc')),
                ite_eq_right (fun hc' => False.elim (he2 hc'))]
          subst hcls0
          simp only [show ((0 : UInt8) == 1) = false by decide,
                     show ((0 : UInt8) == 2) = false by decide,
                     show ((0 : UInt8) == 0) = true by decide,
                     Bool.false_eq_true, ↓reduceIte]
          unfold spanE2Chars
          rw [ite_eq_right (fun hc' => False.elim (he2 hc'))]
          simpa using classifyWordRange_equiv hne hpre hp hcol
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byte_nonAscii hp (Nat.lt_of_lt_of_le hlt hstop) hna
      have hge' : s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) >= 0x80 :=
        UInt8.le_iff_toNat_le.mpr hge
      have hcls3 : cls = 3 := by
        rw [← hcv, wordByteClass_eq, ite_eq_left hge']
      subst hcls3
      simp only [show ((3 : UInt8) == 1) = false by decide,
                 show ((3 : UInt8) == 2) = false by decide,
                 show ((3 : UInt8) == 0) = false by decide,
                 Bool.false_eq_true, ↓reduceIte]
      have hget := atSlice_cons_get hp
      have ⟨hnextIdx, hnext⟩ := atSlice_cons_next hp
      have hne_col : c ≠ ':' := char_ne_of_nonAscii hna (by decide)
      rw [hget]
      by_cases hx : isXMLChar c = true
      · rw [ite_eq_left hx, hnextIdx]
        have he2 : isE2LocalChar c = true := by rw [isE2LocalChar_nonAscii hna]; exact hx
        have hpre' : AtSlice s start len ((pre ++ [c]) ++ tl) := by
          simpa [List.append_assoc] using hpre
        have hcol' : ColonInv s len start (p + c.utf8Size) colonPos (pre ++ [c]) tl := by
          unfold ColonInv at hcol ⊢
          cases hsc : splitFirstColon [] pre with
          | none =>
            rw [hsc] at hcol
            rw [splitFirstColon_append_noColon hsc, splitFirstColon_cons_ne hne_col]
            exact hcol
          | some pr =>
            rcases pr with ⟨b, a⟩
            rw [hsc] at hcol
            rcases hcol with ⟨hclt, h1, h2⟩
            rw [splitFirstColon_append_some hsc]
            exact ⟨hclt, by simpa [List.append_assoc] using h1,
                   by simpa [List.append_assoc] using h2⟩
        have hrec := ih (by simp) hpre' hnext hcol'
        unfold spanE2Chars
        rw [ite_eq_left he2, spanE2Chars_acc]
        simpa [List.append_assoc] using hrec
      · rw [ite_eq_right (fun hc => False.elim (hx hc))]
        have he2f : isE2LocalChar c = false := by
          rw [isE2LocalChar_nonAscii hna]; exact Bool.eq_false_iff.mpr hx
        rw [show spanE2Chars [] (c :: tl) = ([], c :: tl) by simp [spanE2Chars, he2f]]
        simpa using classifyWordRange_equiv hne hpre hp hcol

/-! ### 4.3 Main Single-Step Theorem (`scanNext` ↔ `refScanNext`) -/

private theorem scanNextAt_equiv {s : String} {p len : Nat} {cs : List Char}
    (h : AtSlice s p len cs)
    (hhead : ∀ c rest, cs = c :: rest → isWSChar c = false ∧ c ≠ '#') :
    ScanStepMatch s len (scanNextAt s len p) (refScanNextAt cs) := by
  have hstop := atSlice_le_byteSize h
  unfold scanNextAt refScanNextAt
  cases cs with
  | nil =>
    have heq := (atSlice_nil_iff h).mp rfl; subst p
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    trivial
  | cons c rest =>
    have hlt := atSlice_cons_lt h
    rw [dite_eq_left hlt, dite_eq_left hstop]
    by_cases ha : c.toNat < 0x80
    · have ⟨hb, _, hnext⟩ := atSlice_cons_byte_ascii h (Nat.lt_of_lt_of_le hlt hstop) ha
      simp only [hb]
      have hbeq : ∀ (d : Char), d.toNat < 0x80 →
          (UInt8.ofNat c.toNat == UInt8.ofNat d.toNat) = (c == d) := fun d hd => by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, ← UInt8.toNat_inj, ascii_byte_toNat ha, ascii_byte_toNat hd]
        exact ⟨fun h => Char.ext (UInt32.toNat_inj.mp h), fun h => by subst h; rfl⟩
      have hlt_b : (UInt8.ofNat c.toNat == 0x3C) = (c == '<') := hbeq '<' (by decide)
      have hlp_b : (UInt8.ofNat c.toNat == 0x28) = (c == '(') := hbeq '(' (by decide)
      have hrp_b : (UInt8.ofNat c.toNat == 0x29) = (c == ')') := hbeq ')' (by decide)
      have hq_b : (UInt8.ofNat c.toNat == 0x22) = (c == '"') := hbeq '"' (by decide)
      have heq_b : (UInt8.ofNat c.toNat == 0x3D) = (c == '=') := hbeq '=' (by decide)
      have hat_b : (UInt8.ofNat c.toNat == 0x40) = (c == '@') := hbeq '@' (by decide)
      have hcar_b : (UInt8.ofNat c.toNat == 0x5E) = (c == '^') := hbeq '^' (by decide)
      rw [hlt_b, hlp_b, hrp_b, hq_b, heq_b, hat_b, hcar_b]
      by_cases h1 : (c == '<') = true
      · have hceq : c = '<' := beq_iff_eq.mp h1; subst hceq
        simp only [show ('<' == '<') = true by decide,
                   show ('<' == '(') = false by decide, show ('<' == ')') = false by decide,
                   show ('<' == '=') = false by decide, show ('<' == '^') = false by decide,
                   Bool.false_eq_true, ↓reduceIte]
        apply scanStepMatch_of_ok_iff (scanIRITail_equiv hstop (by omega) hnext)
        intro x
        cases scanIRIChars [] rest with
        | error _ => simp
        | ok pr => rcases pr with ⟨iri, r⟩; cases h : isAbsoluteIRIChars iri <;> simp [h]
      · rw [ite_eq_right (fun hc => False.elim (h1 hc))]
        by_cases h2 : (c == '(') = true
        · have hceq : c = '(' := beq_iff_eq.mp h2; subst hceq
          simp only [show ('(' == '(') = true by decide, ↓reduceIte, ScanStepMatch, tokToRef]
          have ⟨_, hp1_le, _⟩ := atSlice_bounds hnext
          refine ⟨trivial, hnext, ?_⟩
          exact ⟨⟨by dsimp only; omega, Nat.le_refl _, hp1_le⟩, fun h => (by cases h), fun _ => rfl,
                 fun h => (by rcases h with h | h | h <;> cases h),
                 fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                 fun h => (by rcases h with h | h | h <;> cases h)⟩
        · rw [ite_eq_right (fun hc => False.elim (h2 hc)),
              ite_eq_right (fun hc => False.elim (h2 hc))]
          by_cases h3 : (c == ')') = true
          · have hceq : c = ')' := beq_iff_eq.mp h3; subst hceq
            simp only [show (')' == ')') = true by decide, ↓reduceIte, ScanStepMatch, tokToRef]
            have ⟨_, hp1_le, _⟩ := atSlice_bounds hnext
            refine ⟨trivial, hnext, ?_⟩
            exact ⟨⟨by dsimp only; omega, Nat.le_refl _, hp1_le⟩, fun h => (by cases h), fun _ => rfl,
                   fun h => (by rcases h with h | h | h <;> cases h),
                   fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                   fun h => (by rcases h with h | h | h <;> cases h)⟩
          · rw [ite_eq_right (fun hc => False.elim (h3 hc)),
                ite_eq_right (fun hc => False.elim (h3 hc))]
            by_cases h4 : (c == '"') = true
            · have hceq : c = '"' := beq_iff_eq.mp h4; subst hceq
              simp only [show ('"' == '"') = true by decide,
                         show ('"' == '=') = false by decide, show ('"' == '^') = false by decide,
                         show ('"' == '<') = false by decide, Bool.false_eq_true, ↓reduceIte]
              have hst := scanStrTail_equiv (s := s) (len := len) (start := p + 1) (pre := [])
                (Nat.le_refl rest.length) (by simpa using hnext) hnext .nil
              apply scanStepMatch_of_ok_iff (by simpa [decodeEscChars] using hst)
              intro x
              cases scanQuotedChars [] rest with
              | error _ => simp
              | ok pr => rcases pr with ⟨val, r⟩; cases h : isBoundaryHead r <;> simp [h]
            · rw [ite_eq_right (fun hc => False.elim (h4 hc))]
              by_cases h5 : (c == '=') = true
              · have hceq : c = '=' := beq_iff_eq.mp h5; subst hceq
                simp only [show ('=' == '=') = true by decide, ↓reduceIte, ScanStepMatch, tokToRef]
                have ⟨_, hp1_le, _⟩ := atSlice_bounds hnext
                refine ⟨trivial, hnext, ?_⟩
                exact ⟨⟨by dsimp only; omega, Nat.le_refl _, hp1_le⟩, fun h => (by cases h), fun _ => rfl,
                       fun h => (by rcases h with h | h | h <;> cases h),
                       fun h => (by cases h), fun h => (by cases h), fun h => (by cases h),
                       fun h => (by rcases h with h | h | h <;> cases h)⟩
              · rw [ite_eq_right (fun hc => False.elim (h5 hc)),
                    ite_eq_right (fun hc => False.elim (h5 hc))]
                by_cases h6 : (c == '@') = true
                · have hceq : c = '@' := beq_iff_eq.mp h6; subst hceq
                  simp only [show ('@' == '@') = true by decide,
                             show ('@' == '^') = false by decide, show ('@' == '<') = false by decide,
                             show ('@' == '"') = false by decide, Bool.false_eq_true, ↓reduceIte]
                  have hlt_eq := scanLangTail_equiv (s := s) (len := len) (start := p + 1)
                    (pre := []) (by simpa using hnext) hnext
                  apply scanStepMatch_of_ok_iff (by simpa using hlt_eq)
                  intro x
                  cases hlist : (spanLangChars [] rest).1 with
                  | nil => simp
                  | cons a as =>
                    by_cases hv : isBCP47LanguageTagChars (a :: as) = true <;>
                      by_cases hb' : isBoundaryHead (spanLangChars [] rest).2 = true <;>
                      simp [hv, hb']
                · rw [ite_eq_right (fun hc => False.elim (h6 hc))]
                  by_cases h7 : (c == '^') = true
                  · have hceq : c = '^' := beq_iff_eq.mp h7; subst hceq
                    simp only [show ('^' == '^') = true by decide, ↓reduceIte]
                    cases rest with
                    | nil =>
                      have heq := (atSlice_nil_iff hnext).mp rfl
                      rw [ite_eq_right (by simp; omega)]
                      trivial
                    | cons d rest' =>
                      have hlt2 := atSlice_cons_lt hnext
                      by_cases had : d.toNat < 0x80
                      · have ⟨hbd, _, hnext2⟩ := atSlice_cons_byteAt_ascii hnext had
                        rw [hbd]
                        have hd_eq : (UInt8.ofNat d.toNat == 0x5E) = (d == '^') :=
                          beq_iff_eq.mp (for_all_ascii (fun x =>
                            (UInt8.ofNat x.toNat == 0x5E) == (x == '^')) (by decide) d had)
                        rw [hd_eq]
                        by_cases hdc : (d == '^') = true
                        · have hdeq : d = '^' := beq_iff_eq.mp hdc; subst hdeq
                          rw [ite_eq_left (by simp [hlt2])]
                          simp only [ScanStepMatch, tokToRef]
                          have ⟨_, hp2_le, _⟩ := atSlice_bounds hnext2
                          refine ⟨trivial, hnext2, ?_⟩
                          exact ⟨⟨by dsimp only; omega, Nat.le_refl _, hp2_le⟩,
                                 fun h => (by cases h),
                                 fun _ => rfl, fun h => (by rcases h with h | h | h <;> cases h),
                                 fun h => (by cases h), fun h => (by cases h),
                                 fun h => (by cases h),
                                 fun h => (by rcases h with h | h | h <;> cases h)⟩
                        · rw [ite_eq_right (by simp [Bool.eq_false_iff.mpr hdc])]
                          have hne : d ≠ '^' := fun he => hdc (beq_iff_eq.mpr he)
                          split <;> simp_all [ScanStepMatch]
                      · have hnad : 0x80 ≤ d.toNat := by omega
                        have hged := atSlice_cons_byteAt_nonAscii hnext hnad
                        have hbd_f : (byteAt s (p + 1) == 0x5E) = false := by
                          apply Bool.eq_false_iff.mpr; intro heq
                          have htn := congrArg UInt8.toNat (beq_iff_eq.mp heq)
                          have : (0x5E : UInt8).toNat = 94 := by decide
                          omega
                        rw [ite_eq_right (by simp [hbd_f])]
                        have hne : d ≠ '^' := char_ne_of_nonAscii hnad (by decide)
                        split <;> simp_all [ScanStepMatch]
                  · rw [ite_eq_right (fun hc => False.elim (h7 hc)),
                        ite_eq_right (fun hc => False.elim (h7 hc)),
                        ite_eq_right (fun hc => False.elim (h1 hc)),
                        ite_eq_right (fun hc => False.elim (h4 hc)),
                        ite_eq_right (fun hc => False.elim (h6 hc))]
                    have hnge : ¬ (UInt8.ofNat c.toNat >= 0x80) := by
                      intro hge
                      have hge_nat := UInt8.le_iff_toNat_le.mp hge
                      have h128 : (0x80 : UInt8).toNat = 128 := by decide
                      rw [ascii_byte_toNat ha] at hge_nat; omega
                    have hcol_eq : (UInt8.ofNat c.toNat == 0x3A) = (c == ':') := hbeq ':' (by decide)
                    have hcls : wordByteClass (UInt8.ofNat c.toNat) =
                        (if c == ':' then 2 else if isE2LocalChar c then 1 else 0) := by
                      rw [wordByteClass_eq, ite_eq_right hnge, hcol_eq,
                          isAsciiE2LocalByte_eq_isE2LocalChar ha]
                    rw [hcls]
                    by_cases hcol : (c == ':') = true
                    · have hceq : c = ':' := beq_iff_eq.mp hcol; subst hceq
                      simp only [beq_self_eq_true, ↓reduceIte,
                                 show ((2 : UInt8) == 1) = false by decide,
                                 show isE2LocalChar ':' = true by decide,
                                 Bool.false_eq_true]
                      have hpre : AtSlice s p len ([':'] ++ rest) := by simpa using h
                      have hci : ColonInv s len p (p + 1) p [':'] rest := by
                        simp only [ColonInv, splitFirstColon, List.reverse_nil]
                        exact ⟨hlt, h, h⟩
                      have hrec := scanWordTail_equiv hstop (by simp) hpre hnext hci
                      rw [spanE2Chars_acc]
                      apply scanStepMatch_of_ok_iff (by simpa using hrec)
                      intro x; dsimp only
                      cases isBoundaryHead (spanE2Chars [] rest).2 <;> simp
                    · rw [ite_eq_right (fun hc => False.elim (hcol hc))]
                      have hne_col : c ≠ ':' := fun he => hcol (beq_iff_eq.mpr he)
                      by_cases he2 : isE2LocalChar c = true
                      · rw [ite_eq_left he2, ite_eq_left he2]
                        simp only [show ((1 : UInt8) == 1) = true by decide, ↓reduceIte]
                        have hpre : AtSlice s p len ([c] ++ rest) := by simpa using h
                        have hci : ColonInv s len p (p + 1) len [c] rest := by
                          unfold ColonInv
                          rw [splitFirstColon_cons_ne hne_col]; rfl
                        have hrec := scanWordTail_equiv hstop (by simp) hpre hnext hci
                        rw [spanE2Chars_acc]
                        apply scanStepMatch_of_ok_iff (by simpa using hrec)
                        intro x; dsimp only
                        cases isBoundaryHead (spanE2Chars [] rest).2 <;> simp
                      · rw [ite_eq_right (fun hc => False.elim (he2 hc)),
                            ite_eq_right (fun hc => False.elim (he2 hc))]
                        simp [ScanStepMatch]
    · have hna : 0x80 ≤ c.toNat := by omega
      have hge := atSlice_cons_byte_nonAscii h (Nat.lt_of_lt_of_le hlt hstop) hna
      have hne_b : ∀ k : UInt8, k.toNat < 128 →
          (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == k) = false := fun k hk => by
        apply Bool.eq_false_iff.mpr; intro heq
        have htn := congrArg UInt8.toNat (beq_iff_eq.mp heq); omega
      have hne_c : ∀ d : Char, d.toNat < 0x80 → (c == d) = false := fun d hd =>
        beq_false_of_ne (char_ne_of_nonAscii hna hd)
      simp only [hne_b 0x3C (by decide), hne_b 0x28 (by decide), hne_b 0x29 (by decide),
                 hne_b 0x22 (by decide), hne_b 0x3D (by decide), hne_b 0x40 (by decide),
                 hne_b 0x5E (by decide),
                 hne_c '(' (by decide), hne_c ')' (by decide), hne_c '=' (by decide),
                 hne_c '^' (by decide), hne_c '<' (by decide), hne_c '"' (by decide),
                 hne_c '@' (by decide), Bool.false_eq_true, ↓reduceIte]
      have hge' : s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) >= 0x80 :=
        UInt8.le_iff_toNat_le.mpr hge
      have hcls3 : wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) = 3 := by
        rw [wordByteClass_eq, ite_eq_left hge']
      rw [hcls3]
      simp only [show ((3 : UInt8) == 1) = false by decide,
                 show ((3 : UInt8) == 2) = false by decide,
                 show ((3 : UInt8) == 3) = true by decide,
                 Bool.false_eq_true, ↓reduceIte]
      have hget := atSlice_cons_get h
      have ⟨hnextIdx, hnext⟩ := atSlice_cons_next h
      rw [hget, isE2LocalChar_nonAscii hna]
      by_cases hx : isXMLChar c = true
      · rw [ite_eq_left hx, ite_eq_left hx, hnextIdx]
        have hne_col : c ≠ ':' := char_ne_of_nonAscii hna (by decide)
        have hpre : AtSlice s p len ([c] ++ rest) := by simpa using h
        have hci : ColonInv s len p (p + c.utf8Size) len [c] rest := by
          unfold ColonInv
          rw [splitFirstColon_cons_ne hne_col]; rfl
        have hrec := scanWordTail_equiv hstop (by simp) hpre hnext hci
        rw [spanE2Chars_acc]
        apply scanStepMatch_of_ok_iff (by simpa using hrec)
        intro x; dsimp only
        cases isBoundaryHead (spanE2Chars [] rest).2 <;> simp
      · rw [ite_eq_right (fun hc => False.elim (hx hc)),
            ite_eq_right (fun hc => False.elim (hx hc))]
        trivial

theorem scanNext_equiv {s : String} {p len : Nat} {cs : List Char}
    (h : AtSlice s p len cs) :
    ScanStepMatch s len (scanNext s len p) (refScanNext cs) := by
  unfold scanNext refScanNext
  have ⟨hws_err, hws_ok⟩ := skipWSAndCommentsOFN_equiv h
  cases hskip : refSkipWSAndComments cs with
  | error e =>
    have hgt := hws_err e hskip
    rw [hgt]
    unfold scanNextAt
    rw [dite_eq_right (by omega), ite_eq_left (by omega)]
    trivial
  | ok cs' =>
    have ⟨hat', hhead⟩ := hws_ok cs' hskip
    exact scanNextAt_equiv hat' hhead

/-! ### 5. Whole-Stream Equivalence (`scanAll` ↔ `tokenizeCharsGo` ↔ `tokenize`) -/

/-- Iterate `scanNext` over `[pos, len)` to produce the full token stream as `List Token`. -/
def scanAll (s : String) (len pos : Nat) : Except String (List Token) :=
  match h : scanNext s len pos with
  | .error e => .error e
  | .ok none => .ok []
  | .ok (some tok) =>
    have _ : len - tok.nextPos < len - pos := by
      have ⟨h1, h2⟩ := scanNext_pos_lt h; omega
    match scanAll s len tok.nextPos with
    | .error e => .error e
    | .ok rest => .ok (tokToRef s tok :: rest)
termination_by len - pos

private theorem refScanNext_nil : refScanNext [] = .ok none := by
  unfold refScanNext; rw [refSkipWSAndComments]; rfl

private theorem refSkipWSAndComments_hash (rest : List Char) :
    refSkipWSAndComments ('#' :: rest) =
      match skipCommentChars rest with
      | .error e => .error e
      | .ok r => refSkipWSAndComments r := by
  rw [refSkipWSAndComments]
  have h1 : isWSChar '#' = false := by decide
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split
  · rename_i e h; simp [h]
  · rename_i r h; simp [h]

/-- Iterate `refScanNext` over `cs : List Char`. -/
private theorem refScanNextAt_length_lt {cs rest : List Char} {t : Token}
    (h : refScanNextAt cs = .ok (some (t, rest))) : rest.length < cs.length := by
  cases cs with
  | nil => simp [refScanNextAt] at h
  | cons c tl =>
    dsimp only [refScanNextAt] at h
    by_cases h1 : (c == '(') = true
    · rw [ite_eq_left h1] at h
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
    rw [ite_eq_right (fun hc => False.elim (h1 hc))] at h
    by_cases h2 : (c == ')') = true
    · rw [ite_eq_left h2] at h
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
    rw [ite_eq_right (fun hc => False.elim (h2 hc))] at h
    by_cases h3 : (c == '=') = true
    · rw [ite_eq_left h3] at h
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
    rw [ite_eq_right (fun hc => False.elim (h3 hc))] at h
    by_cases h4 : (c == '^') = true
    · rw [ite_eq_left h4] at h
      cases tl with
      | nil => cases h
      | cons d tl2 =>
        by_cases hd : d = '^'
        · subst hd
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; simp only [List.length_cons]; omega
        · split at h
          · rename_i _ heq; exact False.elim (hd (List.cons.inj heq).1)
          · cases h
    rw [ite_eq_right (fun hc => False.elim (h4 hc))] at h
    by_cases h5 : (c == '<') = true
    · rw [ite_eq_left h5] at h
      cases hiri : scanIRIChars [] tl with
      | error _ => rw [hiri] at h; cases h
      | ok pr =>
        rcases pr with ⟨iriChars, rest'⟩
        rw [hiri] at h; dsimp only at h
        by_cases habs : isAbsoluteIRIChars iriChars = true
        · rw [ite_eq_left habs] at h
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have := scanIRIChars_len_lt hiri; simp only [List.length_cons]; omega
        · rw [ite_eq_right (fun hc => False.elim (habs hc))] at h; cases h
    rw [ite_eq_right (fun hc => False.elim (h5 hc))] at h
    by_cases h6 : (c == '"') = true
    · rw [ite_eq_left h6] at h
      cases hq : scanQuotedChars [] tl with
      | error _ => rw [hq] at h; cases h
      | ok pr =>
        rcases pr with ⟨valChars, rest'⟩
        rw [hq] at h; dsimp only at h
        by_cases hbnd : isBoundaryHead rest' = true
        · rw [ite_eq_left hbnd] at h
          simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have := scanQuotedChars_len_lt hq; simp only [List.length_cons]; omega
        · rw [ite_eq_right (fun hc => False.elim (hbnd hc))] at h; cases h
    rw [ite_eq_right (fun hc => False.elim (h6 hc))] at h
    by_cases h7 : (c == '@') = true
    · rw [ite_eq_left h7] at h
      by_cases he : (spanLangChars [] tl).1.isEmpty = true
      · rw [ite_eq_left he] at h; cases h
      rw [ite_eq_right (fun hc => False.elim (he hc))] at h
      by_cases hv : (!isBCP47LanguageTagChars (spanLangChars [] tl).1) = true
      · rw [ite_eq_left hv] at h; cases h
      rw [ite_eq_right (fun hc => False.elim (hv hc))] at h
      by_cases hbnd : (!isBoundaryHead (spanLangChars [] tl).2) = true
      · rw [ite_eq_left hbnd] at h; cases h
      rw [ite_eq_right (fun hc => False.elim (hbnd hc))] at h
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have := spanLangChars_len_le [] tl; simp only [List.length_cons]; omega
    rw [ite_eq_right (fun hc => False.elim (h7 hc))] at h
    by_cases h8 : isE2LocalChar c = true
    · rw [ite_eq_left h8] at h
      by_cases hbnd : (!isBoundaryHead (spanE2Chars [c] tl).2) = true
      · rw [ite_eq_left hbnd] at h; cases h
      rw [ite_eq_right (fun hc => False.elim (hbnd hc))] at h
      cases hcw : classifyWord (spanE2Chars [c] tl).1 with
      | error _ => rw [hcw] at h; cases h
      | ok tok =>
        rw [hcw] at h
        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have := spanE2Chars_len_le [c] tl; simp only [List.length_cons]; omega
    rw [ite_eq_right (fun hc => False.elim (h8 hc))] at h
    cases h

private theorem tokenizeCharsGo_eq_refScanNext (cs : List Char) (acc : List Token) :
    tokenizeCharsGo cs acc =
      match refScanNext cs with
      | .error e => .error e
      | .ok none => .ok acc.reverse
      | .ok (some (t, rest)) => tokenizeCharsGo rest (t :: acc) := by
  suffices ∀ n cs acc, cs.length ≤ n →
      tokenizeCharsGo cs acc =
        match refScanNext cs with
        | .error e => .error e
        | .ok none => .ok acc.reverse
        | .ok (some (t, rest)) => tokenizeCharsGo rest (t :: acc) from
    this cs.length cs acc (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro cs acc hlen
    cases cs with
    | nil => rw [tokenizeCharsGo, refScanNext_nil]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs acc hlen
    cases cs with
    | nil => rw [tokenizeCharsGo, refScanNext_nil]
    | cons c rest =>
      rw [tokenizeCharsGo.eq_def]
      dsimp only
      by_cases hws : isWSChar c = true
      · rw [ite_eq_left hws]
        have hdw := dropWhileWS_len_le rest
        rw [ih (dropWhileWS rest) acc (by simp only [List.length_cons] at hlen; omega)]
        unfold refScanNext
        conv => rhs; rw [refSkipWSAndComments]
        rw [ite_eq_left hws]
      · rw [ite_eq_right (fun hc => False.elim (hws hc))]
        by_cases hhash : (c == '#') = true
        · have hceq : c = '#' := beq_iff_eq.mp hhash; subst hceq
          rw [ite_eq_left (by decide)]
          unfold refScanNext
          rw [refSkipWSAndComments_hash]
          split
          · rename_i e hsc; conv => rhs; rw [hsc]
          · rename_i rest' hsc
            conv => rhs; rw [hsc]
            have hlt := skipCommentChars_len_le hsc
            exact ih rest' acc (by simp only [List.length_cons] at hlen; omega)
        · rw [ite_eq_right (fun hc => False.elim (hhash hc))]
          unfold refScanNext
          conv => rhs; rw [refSkipWSAndComments]
          rw [ite_eq_right (fun hc => False.elim (hws hc)),
              ite_eq_right (fun hc => False.elim (hhash hc))]
          dsimp only [refScanNextAt]
          by_cases h1 : (c == '(') = true
          · rw [ite_eq_left h1, ite_eq_left h1]
          rw [ite_eq_right (fun hc => False.elim (h1 hc)),
              ite_eq_right (fun hc => False.elim (h1 hc))]
          by_cases h2 : (c == ')') = true
          · rw [ite_eq_left h2, ite_eq_left h2]
          rw [ite_eq_right (fun hc => False.elim (h2 hc)),
              ite_eq_right (fun hc => False.elim (h2 hc))]
          by_cases h3 : (c == '=') = true
          · rw [ite_eq_left h3, ite_eq_left h3]
          rw [ite_eq_right (fun hc => False.elim (h3 hc)),
              ite_eq_right (fun hc => False.elim (h3 hc))]
          by_cases h4 : (c == '^') = true
          · rw [ite_eq_left h4, ite_eq_left h4]
            cases rest with
            | nil => rfl
            | cons d tl =>
              by_cases hd : d = '^'
              · subst hd; rfl
              · have hinner : (match d :: tl with
                  | '^' :: rest' => Except.ok (some (Token.caret2, rest'))
                  | _ => Except.error "unexpected single '^' in Functional Syntax") =
                  Except.error "unexpected single '^' in Functional Syntax" := by
                  split
                  · rename_i _ heq; exact False.elim (hd (List.cons.inj heq).1)
                  · rfl
                rw [hinner]
                split
                · rename_i _ heq; exact False.elim (hd (List.cons.inj heq).1)
                · rfl
          rw [ite_eq_right (fun hc => False.elim (h4 hc)),
              ite_eq_right (fun hc => False.elim (h4 hc))]
          by_cases h5 : (c == '<') = true
          · rw [ite_eq_left h5, ite_eq_left h5]
            split
            · rename_i e hiri; conv => rhs; rw [hiri]
            · rename_i iri r hiri
              conv => rhs; rw [hiri]
              dsimp only
              cases isAbsoluteIRIChars iri <;> rfl
          rw [ite_eq_right (fun hc => False.elim (h5 hc)),
              ite_eq_right (fun hc => False.elim (h5 hc))]
          by_cases h6 : (c == '"') = true
          · rw [ite_eq_left h6, ite_eq_left h6]
            split
            · rename_i e hq; conv => rhs; rw [hq]
            · rename_i val r hq
              conv => rhs; rw [hq]
              dsimp only
              cases isBoundaryHead r <;> rfl
          rw [ite_eq_right (fun hc => False.elim (h6 hc)),
              ite_eq_right (fun hc => False.elim (h6 hc))]
          by_cases h7 : (c == '@') = true
          · rw [ite_eq_left h7, ite_eq_left h7]
            cases (spanLangChars [] rest).1.isEmpty <;>
              cases isBCP47LanguageTagChars (spanLangChars [] rest).1 <;>
              cases isBoundaryHead (spanLangChars [] rest).2 <;> rfl
          rw [ite_eq_right (fun hc => False.elim (h7 hc)),
              ite_eq_right (fun hc => False.elim (h7 hc))]
          by_cases h8 : isE2LocalChar c = true
          · rw [ite_eq_left h8, ite_eq_left h8]
            cases isBoundaryHead (spanE2Chars [c] rest).2
            · rfl
            · cases classifyWord (spanE2Chars [c] rest).1 <;> rfl
          rw [ite_eq_right (fun hc => False.elim (h8 hc)),
              ite_eq_right (fun hc => False.elim (h8 hc))]

private theorem tokenizeCharsGo_acc (cs : List Char) (acc : List Token) :
    tokenizeCharsGo cs acc =
      (tokenizeCharsGo cs []).map (fun toks => acc.reverse ++ toks) := by
  suffices ∀ n cs acc, cs.length ≤ n →
      tokenizeCharsGo cs acc =
        (tokenizeCharsGo cs []).map (fun toks => acc.reverse ++ toks) from
    this cs.length cs acc (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro cs acc hlen
    cases cs with
    | nil => simp [tokenizeCharsGo, Except.map]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro cs acc hlen
    rw [tokenizeCharsGo_eq_refScanNext cs acc, tokenizeCharsGo_eq_refScanNext cs []]
    cases hr : refScanNext cs with
    | error e => rfl
    | ok opt =>
      cases opt with
      | none => simp [Except.map]
      | some pr =>
        rcases pr with ⟨t, rest⟩
        dsimp only
        have hlt : rest.length < cs.length := by
          unfold refScanNext at hr
          cases hs : refSkipWSAndComments cs with
          | error _ => simp [hs] at hr
          | ok cs' =>
            simp only [hs] at hr
            have h1 := refSkipWSAndComments_length_le hs
            have h2 := refScanNextAt_length_lt hr
            omega
        rw [ih rest (t :: acc) (by omega), ih rest [t] (by omega)]
        cases tokenizeCharsGo rest [] <;> simp [Except.map, List.append_assoc]

/-- Stream equivalence on any valid UTF-8 slice `[pos, len)`: `scanAll` produces the exact
    same token list (or both fail) as `tokenizeCharsGo` on the characters in `[pos, len)`. -/
theorem scanAll_equiv_tokenizeCharsGo {s : String} {pos len : Nat} {cs : List Char}
    (h : AtSlice s pos len cs) :
    (∀ toks, scanAll s len pos = .ok toks ↔ tokenizeCharsGo cs [] = .ok toks) ∧
    ((∃ e, scanAll s len pos = .error e) ↔ (∃ e, tokenizeCharsGo cs [] = .error e)) := by
  suffices ∀ n pos cs, cs.length ≤ n → AtSlice s pos len cs →
      (∀ toks, scanAll s len pos = .ok toks ↔ tokenizeCharsGo cs [] = .ok toks) ∧
      ((∃ e, scanAll s len pos = .error e) ↔ (∃ e, tokenizeCharsGo cs [] = .error e)) from
    this cs.length pos cs (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro pos cs hlen h
    cases cs with
    | nil =>
      have hstep := scanNext_equiv h
      rw [refScanNext_nil] at hstep
      rw [scanAll]
      split
      · rename_i ef hf; rw [hf] at hstep; exact False.elim hstep
      · simp [tokenizeCharsGo]
      · rename_i tok hf; rw [hf] at hstep; exact False.elim hstep
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro pos cs hlen h
    have hstep := scanNext_equiv h
    rw [scanAll, tokenizeCharsGo_eq_refScanNext]
    split
    · rename_i ef hf
      rw [hf] at hstep
      cases hr : refScanNext cs with
      | error er =>
        exact ⟨fun _ => ⟨fun h' => (by cases h'), fun h' => (by cases h')⟩,
               ⟨fun _ => ⟨er, rfl⟩, fun _ => ⟨ef, rfl⟩⟩⟩
      | ok opt => rw [hr] at hstep; cases opt <;> exact False.elim hstep
    · rename_i hf
      rw [hf] at hstep
      cases hr : refScanNext cs with
      | error er => rw [hr] at hstep; exact False.elim hstep
      | ok opt =>
        rw [hr] at hstep
        cases opt with
        | none => simp
        | some _ => exact False.elim hstep
    · rename_i tok hf
      rw [hf] at hstep
      cases hr : refScanNext cs with
      | error er => rw [hr] at hstep; exact False.elim hstep
      | ok opt =>
        rw [hr] at hstep
        cases opt with
        | none => exact False.elim hstep
        | some pr =>
          rcases pr with ⟨t, rest⟩
          rcases hstep with ⟨hteq, hnext, _⟩
          dsimp only
          have hlt : rest.length < cs.length := by
            unfold refScanNext at hr
            cases hs : refSkipWSAndComments cs with
            | error _ => simp [hs] at hr
            | ok cs' =>
              simp only [hs] at hr
              have h1 := refSkipWSAndComments_length_le hs
              have h2 := refScanNextAt_length_lt hr
              omega
          have ⟨ih_ok, ih_err⟩ := ih tok.nextPos rest (by omega) hnext
          rw [tokenizeCharsGo_acc]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
          cases hsf : scanAll s len tok.nextPos with
          | error ef =>
            obtain ⟨er, her⟩ := ih_err.mp ⟨ef, hsf⟩
            rw [her]
            exact ⟨fun _ => ⟨fun h' => (by cases h'), fun h' => (by cases h')⟩,
                   ⟨fun _ => ⟨er, rfl⟩, fun _ => ⟨ef, rfl⟩⟩⟩
          | ok restToks =>
            have hsr := (ih_ok restToks).mp hsf
            rw [hsr, hteq]
            simp [Except.map]

/-- Whole-string scanner equivalence: scanning `s` from byte `0` to `s.utf8ByteSize` via
    `FunctionalSyntaxFast.scanNext` produces the exact same token list (or both fail) as
    `FunctionalSyntax.tokenize s`. -/
theorem scanAll_full_equiv_tokenize (s : String) :
    (∀ toks, scanAll s s.utf8ByteSize 0 = .ok toks ↔ FunctionalSyntax.tokenize s = .ok toks) ∧
    ((∃ e, scanAll s s.utf8ByteSize 0 = .error e) ↔
     (∃ e, FunctionalSyntax.tokenize s = .error e)) :=
  scanAll_equiv_tokenizeCharsGo (atSlice_full s)

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs
