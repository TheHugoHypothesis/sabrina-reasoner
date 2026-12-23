import Sabrina.Semantics.Data.Datatypes.Extended
import Proofs.Semantics.Data.Datatypes.Lexical
import Proofs.Semantics.Data.Datatypes.XMLNames
import Proofs.Semantics.Data.Datatypes.UnicodeCategories

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.Extended`. -/

namespace Sabrina.OWL2.Datatypes

theorem FloatBand.unit_pos (b : FloatBand) : 0 < b.unit :=
  Rat.zpow_pos (by decide : (0 : Rat) < 2)

theorem FloatBand.value_injective (b : FloatBand) {x y : Int}
    (h : b.value x = b.value y) : x = y := by
  have hn : b.unit ≠ 0 := fun he => (Rat.not_lt.mpr (show b.unit ≤ 0 by rw [he]; exact Rat.le_refl)) b.unit_pos
  have he := congrArg (· / b.unit) h
  have he' : (x : Rat) = (y : Rat) := by simpa only [FloatBand.value, Rat.mul_div_cancel hn] using he
  exact Rat.intCast_inj.mp he'

private theorem FloatFormat.bandAt_mem (f : FloatFormat) (i : Nat) (neg : Bool)
    (hi : i < f.bandCount) : f.bandAt i neg ∈ f.bands :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by cases neg <;> simp⟩

private theorem FloatFormat.guessBand_mem (f : FloatFormat) (q : Rat) {b : FloatBand}
    (h : f.guessBand q = some b) : b ∈ f.bands := by
  by_cases hi : f.guessBandIndex q < f.bandCount
  · simp only [FloatFormat.guessBand, hi, ↓reduceIte, Option.some.injEq] at h
    exact h ▸ f.bandAt_mem _ _ hi
  · simp [FloatFormat.guessBand, hi] at h

theorem FloatBand.contains_iff (b : FloatBand) (q : Rat) :
    b.contains q ↔ ∃ z : Int, b.lo ≤ z ∧ z ≤ b.hi ∧ b.value z = q := by
  have hn : b.unit ≠ 0 := fun h => (Rat.not_lt.mpr (show b.unit ≤ 0 by rw [h]; exact Rat.le_refl)) b.unit_pos
  constructor
  · rintro ⟨hd, hl, hu⟩
    refine ⟨(q / b.unit).num, hl, hu, ?_⟩
    have hc : Rat.ofInt (q / b.unit).num = q / b.unit := by
      exact Rat.ext rfl hd.symm
    exact (congrArg (· * b.unit) hc).trans (Rat.div_mul_cancel hn)
  · rintro ⟨z, hl, hu, rfl⟩
    change (b.value z / b.unit).den = 1 ∧
      b.lo ≤ (b.value z / b.unit).num ∧ (b.value z / b.unit).num ≤ b.hi
    rw [FloatBand.value, Rat.mul_div_cancel hn]
    exact ⟨rfl, hl, hu⟩

theorem FloatFormat.contains_finite_iff (f : FloatFormat) (q : Rat) :
    f.contains (.finite q) ↔ ∃ b ∈ f.bands, ∃ z : Int,
      b.lo ≤ z ∧ z ≤ b.hi ∧ b.value z = q := by
  have h (b : FloatBand) : decide (b.contains q) = true ↔
      ∃ z : Int, b.lo ≤ z ∧ z ≤ b.hi ∧ b.value z = q :=
    by simpa only [decide_eq_true_eq] using b.contains_iff q
  constructor
  · intro hv
    rcases Bool.or_eq_true_iff.mp hv with hv | hv
    · cases he : f.guessBand q with
      | none => simp [he] at hv
      | some b => exact ⟨b, f.guessBand_mem q he, (h b).mp (by simpa [he] using hv)⟩
    · obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp hv
      exact ⟨b, hb, (h b).mp hc⟩
  · rintro ⟨b, hb, hc⟩
    exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨b, hb, (h b).mpr hc⟩))

theorem FloatFormat.contains_of_mem_allFinite {f : FloatFormat} {v : FloatVal}
    (h : v ∈ f.allFinite) : f.contains v := by
  obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  have hj' := List.mem_range.mp hj
  exact (f.contains_finite_iff _).mpr ⟨b, hb, b.lo + j, by omega, by omega, rfl⟩

theorem FloatFormat.mem_allFinite_of_contains {f : FloatFormat} {q : Rat}
    (h : f.contains (.finite q)) : FloatVal.finite q ∈ f.allFinite := by
  obtain ⟨b, hb, z, hlo, hhi, rfl⟩ := (f.contains_finite_iff q).mp h
  refine List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨(z - b.lo).toNat, ?_, ?_⟩⟩
  · exact List.mem_range.mpr (by omega)
  · have : b.lo + ((z - b.lo).toNat : Int) = z := by omega
    rw [this]

private theorem unitBand_value (lo hi z : Int) : (FloatBand.mk 0 lo hi).value z = (z : Rat) := by
  simp [FloatBand.value, FloatBand.unit]

/-- `2^52 + k` lies in the binary64 band of unit one. -/
theorem binary64_contains_unit (k : Nat) (hk : k < 2 ^ 52) :
    FloatFormat.binary64.contains (.finite (((2 ^ 52 + k : Nat) : Int) : Rat)) := by
  rw [FloatFormat.contains_finite_iff]
  have hmem := FloatFormat.bandAt_mem .binary64 1074 false (by decide)
  have hband : FloatFormat.bandAt .binary64 1074 false = ⟨0, 2 ^ 52, 2 ^ 53 - 1⟩ := by
    simp [FloatFormat.bandAt, FloatFormat.minExponent, FloatFormat.precision]
  rw [hband] at hmem
  refine ⟨_, hmem, ((2 ^ 52 + k : Nat) : Int), ?_, ?_, unitBand_value _ _ _⟩
  · show (2 ^ 52 : Int) ≤ _; omega
  · show _ ≤ (2 ^ 53 - 1 : Int); omega

/-- `2^23 + k` lies in the binary32 band of unit one. -/
theorem binary32_contains_unit (k : Nat) (hk : k < 2 ^ 23) :
    FloatFormat.binary32.contains (.finite (((2 ^ 23 + k : Nat) : Int) : Rat)) := by
  rw [FloatFormat.contains_finite_iff]
  have hmem := FloatFormat.bandAt_mem .binary32 149 false (by decide)
  have hband : FloatFormat.bandAt .binary32 149 false = ⟨0, 2 ^ 23, 2 ^ 24 - 1⟩ := by
    simp [FloatFormat.bandAt, FloatFormat.minExponent, FloatFormat.precision]
  rw [hband] at hmem
  refine ⟨_, hmem, ((2 ^ 23 + k : Nat) : Int), ?_, ?_, unitBand_value _ _ _⟩
  · show (2 ^ 23 : Int) ≤ _; omega
  · show _ ≤ (2 ^ 24 - 1 : Int); omega

theorem isNameStartChar_iff (c : Char) : isNameStartChar c = true ↔ XMLNames.NameStartChar c := by
  simp [isNameStartChar, isAsciiAlpha, Bool.or_eq_true, Bool.and_eq_true, Char.le_def,
    UInt32.le_iff_toNat_le, ← Char.toNat_inj, XMLNames.inRanges, XMLNames.highStarts,
    XMLNames.NameStartChar] <;> omega

theorem isNameChar_iff (c : Char) : isNameChar c = true ↔ XMLNames.NameChar c := by
  by_cases h : XMLNames.NameStartChar c <;>
    simp [isNameChar, isNameStartChar_iff, Bool.or_eq_true, Bool.and_eq_true, Char.le_def,
      UInt32.le_iff_toNat_le, ← Char.toNat_inj, XMLNames.inRanges, XMLNames.highExtras,
      XMLNames.NameChar, h] <;> omega

theorem isName_iff (s : String) : isName s = true ↔ XMLNames.Name s.toList := by
  cases h : s.toList with
  | nil => simp [isName, XMLNames.Name, h]
  | cons head tail =>
    simp only [isName, h, Bool.and_eq_true, isNameStartChar_iff, List.all_eq_true,
      isNameChar_iff, XMLNames.Name]
    exact ⟨fun hp => ⟨head, tail, rfl, hp⟩, fun ⟨_, _, he, hp⟩ => by cases he; exact hp⟩

theorem isNCName_iff (s : String) : isNCName s = true ↔ XMLNames.NCName s.toList := by
  simp [isNCName, XMLNames.NCName, isName_iff]

theorem isNMTOKEN_iff (s : String) : isNMTOKEN s = true ↔ XMLNames.Nmtoken s.toList := by
  simp [isNMTOKEN, XMLNames.Nmtoken, List.all_eq_true, isNameChar_iff]

theorem isNameChar_of_isNameStartChar {c : Char} (h : isNameStartChar c = true) :
    isNameChar c = true := by
  simp [isNameChar, h]

theorem isNMTOKEN_of_isName {s : String} (h : isName s = true) : isNMTOKEN s = true := by
  unfold isName at h
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c rest =>
    rw [hs] at h
    obtain ⟨hc, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hne : s.isEmpty = false := by
      cases he : s.isEmpty
      · rfl
      · have := congrArg String.toList (String.isEmpty_iff.mp he)
        rw [hs] at this; cases this
    simp [isNMTOKEN, hne, hs, isNameChar_of_isNameStartChar hc, hrest]

private theorem splitOnChar_go_spec (sep : Char) (cs : List Char) :
    ∀ (cur : List Char),
      (∃ pref rem, splitOnChar.go sep cs cur = (cur.reverse ++ pref) :: rem ∧
        (∀ c ∈ pref, c ≠ sep) ∧ (cs = pref ∨ ∃ suf, cs = pref ++ sep :: suf)) ∧
      (∀ x ∈ cs, x = sep ∨ ∃ p ∈ splitOnChar.go sep cs cur, x ∈ p) := by
  induction cs with
  | nil =>
    intro cur
    refine ⟨⟨[], [], by simp [splitOnChar.go], by simp, .inl rfl⟩, by simp⟩
  | cons c rest ih =>
    intro cur
    by_cases hsep : c = sep
    · subst hsep
      simp only [splitOnChar.go, beq_self_eq_true, ↓reduceIte]
      refine ⟨⟨[], splitOnChar.go c rest [], by simp, by simp, .inr ⟨rest, rfl⟩⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact .inl rfl
      · rcases (ih []).2 x hrest with rfl | ⟨p, hp, hxp⟩
        · exact .inl rfl
        · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
    · have hbeq : (c == sep) = false := beq_false_of_ne hsep
      simp only [splitOnChar.go, hbeq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨⟨pref, rem, hgo, hno, hsplit⟩, hmem⟩ := ih (c :: cur)
      refine ⟨⟨c :: pref, rem, by simpa [List.reverse_cons, List.append_assoc] using hgo, ?_, ?_⟩, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hp
        · exact hsep
        · exact hno y hp
      · rcases hsplit with rfl | ⟨suf, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨suf, rfl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hxc | hrest
        · subst hxc
          refine .inr ⟨(x :: cur).reverse ++ pref, hgo ▸ List.mem_cons_self .., ?_⟩
          simp
        · exact hmem x hrest

theorem isNCName_of_isLanguageTag {s : String} (h : isLanguageTag s = true) :
    isNCName s = true := by
  unfold isLanguageTag splitOnChar at h
  have ⟨⟨pref, rem, hgo, _, hsplit⟩, hmem⟩ := splitOnChar_go_spec '-' s.toList []
  simp only [List.reverse_nil, List.nil_append] at hgo
  rw [hgo] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen1, _⟩, hprefAlpha⟩, hremAll⟩ := h
  cases hpref : pref with
  | nil => subst hpref; simp at hlen1
  | cons c prefTail =>
    have hcAlpha : isAsciiAlpha c = true := hprefAlpha c (hpref ▸ List.mem_cons_self ..)
    have hcStart : isNameStartChar c = true := by simp [isNameStartChar, hcAlpha]
    have hcs : ∃ tail, s.toList = c :: tail := by
      rcases hsplit with h1 | ⟨suf, h2⟩
      · exact ⟨prefTail, by rw [h1, hpref]⟩
      · exact ⟨prefTail ++ '-' :: suf, by rw [h2, hpref, List.cons_append]⟩
    obtain ⟨tail, htailEq⟩ := hcs
    have hallChar : ∀ x ∈ s.toList, isNameChar x = true ∧ x ≠ ':' := by
      intro x hx
      rcases hmem x hx with rfl | ⟨p, hpMem, hxp⟩
      · exact ⟨by decide, by decide⟩
      · rw [hgo] at hpMem
        rcases List.mem_cons.mp hpMem with rfl | hpRem
        · have hxA := hprefAlpha x hxp
          have hxS : isNameStartChar x = true := by simp [isNameStartChar, hxA]
          refine ⟨isNameChar_of_isNameStartChar hxS, ?_⟩
          intro rfl; cases hxA
        · have hxAN := (hremAll p hpRem).2 x hxp
          simp only [isAsciiAlnum, Bool.or_eq_true] at hxAN
          rcases hxAN with hxA | hxD
          · have hxS : isNameStartChar x = true := by simp [isNameStartChar, hxA]
            refine ⟨isNameChar_of_isNameStartChar hxS, ?_⟩
            intro rfl; cases hxA
          · refine ⟨by simp [isNameChar, hxD], ?_⟩
            intro rfl; cases hxD
    have hname : isName s = true := by
      unfold isName
      rw [htailEq]
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨hcStart, fun x hx => (hallChar x (htailEq ▸ List.mem_cons_of_mem _ hx)).1⟩
    simp [isNCName, hname]
    exact fun h => (hallChar ':' h).2 rfl

theorem isLanguageTag_false_of_head {c : Char} {tail : List Char}
    (hc : isAsciiAlpha c = false) : isLanguageTag (String.ofList (c :: tail)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold isLanguageTag splitOnChar at h
  rw [String.toList_ofList] at h
  obtain ⟨⟨pref, rem, hp, _, hs⟩, _⟩ := splitOnChar_go_spec '-' (c :: tail) []
  simp only [List.reverse_nil, List.nil_append] at hp
  rw [hp] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hpos := h.1.1.1
  have hall := h.1.2
  cases pref with
  | nil => simp at hpos
  | cons lead rest =>
    have he : c = lead := by
      rcases hs with hs | ⟨suffix, hs⟩
      · exact (List.cons.inj hs).1
      · exact (List.cons.inj hs).1
    subst lead
    have ha := hall c (List.mem_cons_self ..)
    rw [hc] at ha
    cases ha

private theorem hasDoubleSpace_iff (cs : List Char) :
    isToken.hasDoubleSpace cs = true ↔ ∃ u v, cs = u ++ ' ' :: ' ' :: v := by
  induction cs with
  | nil => simp [isToken.hasDoubleSpace]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [isToken.hasDoubleSpace, Bool.false_eq_true, false_iff, not_exists]
      intro u v h
      have hl := congrArg List.length h
      simp at hl
      omega
    | cons b tail =>
      by_cases hab : a = ' ' ∧ b = ' '
      · rcases hab with ⟨rfl, rfl⟩
        simp only [isToken.hasDoubleSpace, true_iff]
        exact ⟨[], tail, rfl⟩
      · have hstep : isToken.hasDoubleSpace (a :: b :: tail) = isToken.hasDoubleSpace (b :: tail) := by
          rw [isToken.hasDoubleSpace.eq_def]
          split
          · rename_i _ heq
            obtain ⟨h1, h2⟩ := List.cons.inj heq
            exact (hab ⟨h1, (List.cons.inj h2).1⟩).elim
          · rename_i _ _ _ heq
            rw [(List.cons.inj heq).2]
          · rename_i heq; cases heq
        rw [hstep, ih]
        constructor
        · rintro ⟨u, v, heq⟩
          exact ⟨a :: u, v, by simpa using congrArg (a :: ·) heq⟩
        · rintro ⟨u, v, heq⟩
          cases u with
          | nil =>
            obtain ⟨ha, hrest⟩ := List.cons.inj heq
            obtain ⟨hb, _⟩ := List.cons.inj hrest
            exact (hab ⟨ha, hb⟩).elim
          | cons x u' =>
            obtain ⟨_, hrest⟩ := List.cons.inj heq
            exact ⟨u', v, hrest⟩

private theorem getLastD_eq_iff {α : Type} (c : α) (rest : List α) (x : α) :
    rest.getLastD c = x ↔ ∃ u, c :: rest = u ++ [x] := by
  induction rest generalizing c with
  | nil =>
    simp only [List.getLastD_nil]
    constructor
    · rintro rfl; exact ⟨[], rfl⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil => exact (List.cons.inj hu).1
      | cons a u' =>
        have hl := congrArg List.length hu
        simp at hl
  | cons b tail ih =>
    simp only [List.getLastD_cons]
    rw [ih b]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨c :: u, by simpa using congrArg (c :: ·) hu⟩
    · rintro ⟨u, hu⟩
      cases u with
      | nil =>
        have hl := congrArg List.length hu
        simp at hl
      | cons a u' =>
        exact ⟨u', (List.cons.inj hu).2⟩

theorem isToken_iff (s : String) :
    isToken s = true ↔
      isNormalizedString s = true ∧
      (∀ t, s.toList ≠ ' ' :: t) ∧
      (∀ u, s.toList ≠ u ++ [' ']) ∧
      (∀ u v, s.toList ≠ u ++ ' ' :: ' ' :: v) := by
  unfold isToken
  simp only [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  cases h : s.toList with
  | nil =>
    simp only [true_iff]
    refine ⟨(fun t ht => by cases ht), fun u hu => ?_, fun u v huv => ?_⟩
    · have hl := congrArg List.length hu; simp at hl
    · have hl := congrArg List.length huv; simp at hl
  | cons c rest =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Bool.eq_false_iff, hasDoubleSpace_iff, not_exists, getLastD_eq_iff]
    constructor
    · rintro ⟨⟨hc, hlast⟩, hds⟩
      exact ⟨fun t ht => hc (List.cons.inj ht).1, hlast, hds⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun he => h1 rest (he ▸ rfl), h2⟩, h3⟩

private theorem splitOnChar_go_reconstruct (cs cur : List Char) :
    ∃ p ps, splitOnChar.go '-' cs cur = p :: ps ∧
      cur.reverse ++ cs = p ++ ps.flatMap ('-' :: ·) := by
  induction cs generalizing cur with
  | nil =>
    exact ⟨cur.reverse, [], by simp [splitOnChar.go]⟩
  | cons c rest ih =>
    by_cases hc : c = '-'
    · subst hc
      obtain ⟨q, qs, hgo, hrec⟩ := ih []
      simp only [List.reverse_nil, List.nil_append] at hrec
      refine ⟨cur.reverse, q :: qs, by simp [splitOnChar.go, hgo], ?_⟩
      simp [List.flatMap_cons, ← hrec]
    · have hbeq : (c == '-') = false := beq_false_of_ne hc
      obtain ⟨p, ps, hgo, hrec⟩ := ih (c :: cur)
      refine ⟨p, ps, by simp [splitOnChar.go, hbeq, hgo], ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem splitOnChar_go_no_sep (u v cur : List Char) (hno : ∀ c ∈ u, c ≠ '-') :
    splitOnChar.go '-' (u ++ v) cur = splitOnChar.go '-' v (u.reverse ++ cur) := by
  induction u generalizing cur with
  | nil => simp
  | cons c rest ih =>
    have hc : (c == '-') = false := beq_false_of_ne (hno c (List.mem_cons_self ..))
    simp only [List.cons_append, splitOnChar.go, hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (c :: cur) (fun x hx => hno x (List.mem_cons_of_mem _ hx))]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitOnChar_go_of_parts (first : List Char) (rest : List (List Char))
    (cur : List Char)
    (hf : ∀ c ∈ first, c ≠ '-')
    (hr : ∀ p ∈ rest, ∀ c ∈ p, c ≠ '-') :
    splitOnChar.go '-' (first ++ rest.flatMap ('-' :: ·)) cur =
      (cur.reverse ++ first) :: rest := by
  induction rest generalizing first cur with
  | nil =>
    simp only [List.flatMap_nil]
    rw [splitOnChar_go_no_sep first [] cur hf]
    simp [splitOnChar.go]
  | cons q qs ih =>
    simp only [List.flatMap_cons]
    rw [splitOnChar_go_no_sep first _ cur hf]
    simp only [List.cons_append, splitOnChar.go, beq_self_eq_true, ↓reduceIte,
      List.reverse_append, List.reverse_reverse]
    have hq := hr q (List.mem_cons_self ..)
    have hqs : ∀ p ∈ qs, ∀ c ∈ p, c ≠ '-' := fun p hp => hr p (List.mem_cons_of_mem _ hp)
    simpa using ih q [] hq hqs

theorem isLanguageTag_iff (s : String) :
    isLanguageTag s = true ↔
      ∃ (first : List Char) (rest : List (List Char)),
        s.toList = first ++ rest.flatMap ('-' :: ·) ∧
        (1 ≤ first.length ∧ first.length ≤ 8 ∧ ∀ c ∈ first, isAsciiAlphaChar c = true) ∧
        (∀ p ∈ rest, 1 ≤ p.length ∧ p.length ≤ 8 ∧ ∀ c ∈ p, isAsciiAlnumChar c = true) := by
  unfold isLanguageTag splitOnChar
  constructor
  · intro h
    obtain ⟨p, ps, hgo, hrec⟩ := splitOnChar_go_reconstruct s.toList []
    rw [hgo] at h
    simp only [List.reverse_nil, List.nil_append] at hrec
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, ha⟩, hrest⟩ := h
    refine ⟨p, ps, hrec, ⟨h1, h2, ha⟩, fun q hq => ?_⟩
    obtain ⟨⟨q1, q2⟩, qa⟩ := hrest q hq
    exact ⟨q1, q2, qa⟩
  · rintro ⟨first, rest, hs, ⟨h1, h2, ha⟩, hrest⟩
    have hnf : ∀ c ∈ first, c ≠ '-' := fun c hc he => by
      subst he; have := ha '-' hc; cases this
    have hnr : ∀ p ∈ rest, ∀ c ∈ p, c ≠ '-' := fun p hp c hc he => by
      subst he; have := (hrest p hp).2.2 '-' hc; cases this
    rw [hs, splitOnChar_go_of_parts first rest [] hnf hnr]
    simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨decide_eq_true h1, decide_eq_true h2⟩, ha⟩,
      fun q hq => ⟨⟨decide_eq_true (hrest q hq).1, decide_eq_true (hrest q hq).2.1⟩, (hrest q hq).2.2⟩⟩

theorem languageWitness_length (n : Nat) : (languageWitness n).length = 2 * n + 1 := by
  simp only [languageWitness, String.length, String.toList_ofList]
  induction n with
  | zero => rfl
  | succ n ih => simp only [languageWitnessChars, List.length_cons, ih]; omega

theorem isLanguageTag_languageWitness (n : Nat) : isLanguageTag (languageWitness n) = true := by
  have hparts : splitOnChar '-' (languageWitnessChars n) = List.replicate (n + 1) ['a'] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ['a'] :: splitOnChar '-' (languageWitnessChars n) = _
      rw [ih]
      rfl
  unfold isLanguageTag languageWitness
  rw [String.toList_ofList, hparts, List.replicate_succ]
  simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, List.all_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, ?_⟩
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  decide

theorem stringCharacterProfile_mem (c : Char) : stringCharacterProfile c ∈ stringCharacterProfiles := by
  unfold stringCharacterProfile
  repeat first | split | decide

private theorem charFacts (c : Char) :
    let p := stringCharacterProfile c
    (isAsciiAlpha p = isAsciiAlpha c) ∧
    (isAsciiAlnum p = isAsciiAlnum c) ∧
    (isNameStartChar p = isNameStartChar c) ∧
    (isNameChar p = isNameChar c) ∧
    ((p == ':') = (c == ':')) ∧
    ((p == '-') = (c == '-')) ∧
    ((p == ' ') = (c == ' ')) ∧
    ((p != '\r' && p != '\n' && p != '\t') = (c != '\r' && c != '\n' && c != '\t')) := by
  dsimp only
  generalize hp : stringCharacterProfile c = p
  unfold stringCharacterProfile at hp
  repeat' split at hp
  all_goals
    subst p
    simp_all [isAsciiAlpha, isAsciiAlnum, isNameStartChar, isNameChar, isStringControl,
      Char.le_def, UInt32.le_iff_toNat_le, ← Char.toNat_inj] <;>
    (try have hlow : c.toNat < 128 := by omega) <;>
    (try simp_all [XMLNames.highStarts_low, XMLNames.highExtras_low, ← Char.toNat_inj,
      show XMLNames.inRanges XMLNames.highStarts 183 = false by decide,
      show XMLNames.inRanges XMLNames.highExtras 183 = true by decide]) <;>
    first | decide | omega

theorem stringCharacterProfile_high (c : Char) (h : 128 ≤ c.toNat) :
    stringCharacterProfile c =
      if XMLNames.inRanges XMLNames.highStarts c.toNat then 'À'
      else if XMLNames.inRanges XMLNames.highExtras c.toNat then '·' else '!' := by
  simp [stringCharacterProfile, isAsciiAlpha, isStringControl, Char.le_def, UInt32.le_iff_toNat_le]
  have ne (a : Char) (ha : a.toNat < 128) : c ≠ a := fun e => by
    have := congrArg Char.toNat e
    omega
  simp [show ¬ c.toNat ≤ 122 by omega, show ¬ c.toNat ≤ 90 by omega, show ¬ c.toNat ≤ 57 by omega,
    ne '_' (by decide), ne ':' (by decide), ne '-' (by decide), ne '.' (by decide),
    ne ' ' (by decide), ne '\r' (by decide), ne '\n' (by decide), ne '\t' (by decide)]

private theorem all_profile (p : Char → Bool)
    (hp : ∀ c, p (stringCharacterProfile c) = p c) (xs : List Char) :
    (xs.map stringCharacterProfile).all p = xs.all p := by
  induction xs <;> simp [*]

private theorem doubleSpace_profile (cs : List Char) :
    isToken.hasDoubleSpace (cs.map stringCharacterProfile) = isToken.hasDoubleSpace cs := by
  have space (c : Char) : stringCharacterProfile c = ' ' ↔ c = ' ' := by
    simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp (charFacts c).2.2.2.2.2.2.1
  induction cs with
  | nil => rfl
  | cons c tail ih =>
    cases tail with
    | nil => simp [isToken.hasDoubleSpace]
    | cons d ds =>
      have step (x y : Char) (ys : List Char) :
          isToken.hasDoubleSpace (x :: y :: ys) =
            if x = ' ' ∧ y = ' ' then true else isToken.hasDoubleSpace (y :: ys) := by
        by_cases hx : x = ' ' <;> by_cases hy : y = ' ' <;>
          simp [isToken.hasDoubleSpace, hx, hy]
      exact (by
        simp only [List.map_cons, step, space]
        split <;> simp_all)

private theorem splitOnChar_profile (xs cur : List Char) :
    splitOnChar.go '-' (xs.map stringCharacterProfile) (cur.map stringCharacterProfile) =
      (splitOnChar.go '-' xs cur).map (List.map stringCharacterProfile) := by
  induction xs generalizing cur with
  | nil => simp [splitOnChar.go, List.map_reverse]
  | cons c xs ih =>
    simp only [List.map_cons, splitOnChar.go, (charFacts c).2.2.2.2.2.1]
    split
    · simp only [List.map_reverse, List.map_cons, List.cons.injEq, true_and]
      exact ih []
    · exact ih (c :: cur)

private theorem languageTag_profile (xs : List Char) :
    isLanguageTag (String.ofList (xs.map stringCharacterProfile)) =
      isLanguageTag (String.ofList xs) := by
  simp only [isLanguageTag, String.toList_ofList, splitOnChar]
  rw [show splitOnChar.go '-' (List.map stringCharacterProfile xs) [] = _ from splitOnChar_profile xs []]
  cases splitOnChar.go '-' xs [] with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, List.length_map]
    rw [all_profile isAsciiAlpha (fun c => (charFacts c).1)]
    congr 1
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.all_cons, List.length_map,
        all_profile isAsciiAlnum (fun c => (charFacts c).2.1), ih]

theorem stringSubtypeFlags_profile (xs : List Char) :
    stringSubtypeFlags (String.ofList (xs.map stringCharacterProfile)) =
      stringSubtypeFlags (String.ofList xs) := by
  have nameChars := all_profile isNameChar (fun c => (charFacts c).2.2.2.1)
  have normal : isNormalizedString (String.ofList (xs.map stringCharacterProfile)) =
      isNormalizedString (String.ofList xs) := by
    simp only [isNormalizedString, String.toList_ofList]
    exact all_profile _ (fun c => (charFacts c).2.2.2.2.2.2.2) xs
  have name : isName (String.ofList (xs.map stringCharacterProfile)) =
      isName (String.ofList xs) := by
    cases xs with
    | nil => rfl
    | cons c tail =>
      simp only [isName, String.toList_ofList, List.map_cons, (charFacts c).2.2.1, nameChars]
  have colon : (xs.map stringCharacterProfile).contains ':' = xs.contains ':' := by
    have fact (c : Char) : (':' == stringCharacterProfile c) = (':' == c) := by
      have h := Bool.eq_iff_iff.mp (charFacts c).2.2.2.2.1
      simpa only [beq_iff_eq, eq_comm (a := ':')] using Bool.eq_iff_iff.mpr
        (show (':' == stringCharacterProfile c) = true ↔ (':' == c) = true by
          simpa only [beq_iff_eq, eq_comm (a := ':')] using h)
    clear name normal nameChars
    simp only [List.contains_eq_any_beq]
    induction xs with
    | nil => rfl
    | cons c tail ih => simp only [List.map_cons, List.any_cons, fact, ih]
  have ncname : isNCName (String.ofList (xs.map stringCharacterProfile)) =
      isNCName (String.ofList xs) := by
    simp only [isNCName, name, String.toList_ofList, colon]
  have nmtok : isNMTOKEN (String.ofList (xs.map stringCharacterProfile)) =
      isNMTOKEN (String.ofList xs) := by
    have eq : (String.ofList (xs.map stringCharacterProfile)).isEmpty = (String.ofList xs).isEmpty := by
      rw [Bool.eq_iff_iff, String.isEmpty_iff, String.isEmpty_iff]
      constructor <;> intro h <;> have hh := congrArg String.toList h <;>
        simp_all [← String.toList_inj]
    simp only [isNMTOKEN, String.toList_ofList, nameChars, eq]
  have tok : isToken (String.ofList (xs.map stringCharacterProfile)) =
      isToken (String.ofList xs) := by
    simp only [isToken, normal, String.toList_ofList]
    cases xs with
    | nil => rfl
    | cons c tail =>
      simp only [List.map_cons, List.getLastD_map, bne, (charFacts c).2.2.2.2.2.2.1,
        (charFacts (tail.getLastD c)).2.2.2.2.2.2.1,
        show isToken.hasDoubleSpace (stringCharacterProfile c :: tail.map stringCharacterProfile) =
          isToken.hasDoubleSpace (c :: tail) from doubleSpace_profile (c :: tail)]
  simp only [stringSubtypeFlags, normal, tok, nmtok, name, ncname, languageTag_profile]

theorem stringSubtypeFlags_eq_of_profile {xs ys : List Char}
    (h : xs.map stringCharacterProfile = ys.map stringCharacterProfile) :
    stringSubtypeFlags (String.ofList xs) = stringSubtypeFlags (String.ofList ys) := by
  rw [← stringSubtypeFlags_profile xs, ← stringSubtypeFlags_profile ys, h]

theorem mem_dateTimeOffsets_iff (offset : Option Int) :
    offset ∈ dateTimeOffsets ↔ validTimezoneOffset offset := by
  cases offset with
  | none => simp [dateTimeOffsets, validTimezoneOffset]
  | some o =>
    simp only [dateTimeOffsets, List.mem_cons, List.mem_map, List.mem_range,
      Option.some_ne_none, false_or, Option.some.injEq, validTimezoneOffset]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · rintro ⟨hl, hh, hm⟩
      refine ⟨(o / 60 + 840).toNat, ?_, ?_⟩ <;> omega

private theorem parseCompleteRegex_namePattern (p : NamePattern) :
    parseCompleteRegex p.source = some p.regex := by
  cases p <;> rfl

private theorem Regex.matches_empty (cs : List Char) :
    (cs.foldl (fun r c => r.deriv c) Regex.empty).nullable = false := by
  induction cs <;> simp_all [Regex.deriv, Regex.nullable]

private theorem Regex.matches_pred (p : PatternClass) (cs : List Char) :
    (cs.foldl (fun r c => r.deriv c) (Regex.pred p)).nullable =
      (match cs with | [c] => p.accepts c | _ => false) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs <;> cases h : p.accepts c <;>
      simp [Regex.deriv, Regex.nullable, h, Regex.matches_empty]

private theorem Regex.matches_star_pred (p : PatternClass) (cs : List Char) :
    (cs.foldl (fun r c => r.deriv c) (Regex.star (.pred p))).nullable = cs.all p.accepts := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : p.accepts c <;>
      simp [Regex.deriv, Regex.mkSeq, h, Regex.matches_empty, ih]

private theorem Regex.matches_pred_seq_star (p q : PatternClass) (cs : List Char) :
    (cs.foldl (fun r c => r.deriv c) (Regex.seq (.pred p) (.star (.pred q)))).nullable =
      (match cs with | [] => false | c :: tail => p.accepts c && tail.all q.accepts) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases h : p.accepts c <;>
      simp [Regex.deriv, Regex.mkSeq, Regex.nullable, h, Regex.matches_empty, Regex.matches_star_pred]

theorem namePattern_matches_iff (p : NamePattern) (s : String) :
    matchesPattern p.source s = true ↔ p.holds s := by
  unfold matchesPattern
  simp only [parseCompleteRegex_namePattern]
  cases p with
  | startChar =>
    rw [NamePattern.regex, Regex.matches_pred, NamePattern.holds, ← isName_iff]
    change _ ↔ s.toList.length = 1 ∧ isName s = true
    cases h : s.toList with
    | nil => simp
    | cons c tail => cases tail <;> simp [isName, h, PatternClass.accepts]
  | nameChar =>
    rw [NamePattern.regex, Regex.matches_pred, NamePattern.holds]
    change _ ↔ s.toList.length = 1 ∧ XMLNames.Nmtoken s.toList
    cases h : s.toList with
    | nil => simp
    | cons c tail => cases tail <;> simp [XMLNames.Nmtoken, PatternClass.accepts, ← isNameChar_iff]
  | name =>
    rw [NamePattern.regex, Regex.matches_pred_seq_star, NamePattern.holds, ← isName_iff]
    rfl
  | nmtoken =>
    rw [NamePattern.regex, Regex.matches_pred_seq_star, NamePattern.holds]
    cases h : s.toList <;> simp [XMLNames.Nmtoken, PatternClass.accepts, ← isNameChar_iff, List.all_eq_true]

theorem canonicalizeXMLLiteral_idempotent {raw canon : String}
    (h : canonicalizeXMLLiteral raw = some canon) :
    canonicalizeXMLLiteral canon = some canon := by
  unfold canonicalizeXMLLiteral at h ⊢
  cases hp : canonicalizeXMLPass raw with
  | none => simp [hp] at h
  | some c =>
    simp only [hp] at h
    by_cases hfix : (canonicalizeXMLPass c == some c) = true
    · simp only [hfix, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hfc : canonicalizeXMLPass c = some c := beq_iff_eq.mp hfix
      simp [hfc]
    · simp [hfix] at h

theorem checkCanonicalXMLLiteral_of_canonicalize {raw canon : String}
    (h : canonicalizeXMLLiteral raw = some canon) :
    checkCanonicalXMLLiteral canon = true := by
  unfold canonicalizeXMLLiteral at h
  cases hp : canonicalizeXMLPass raw with
  | none => simp [hp] at h
  | some c =>
    simp only [hp] at h
    by_cases hfix : (canonicalizeXMLPass c == some c) = true
    · simp only [hfix, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hfix
    · simp [hfix] at h

theorem checkCanonicalXMLLiteral_iff (s : String) :
    checkCanonicalXMLLiteral s = true ↔ canonicalizeXMLLiteral s = some s := by
  constructor
  · intro h
    have hp : canonicalizeXMLPass s = some s := beq_iff_eq.mp h
    simp [canonicalizeXMLLiteral, hp]
  · exact checkCanonicalXMLLiteral_of_canonicalize

theorem canonicalXMLLiteral_implies_wellFormed {s : String}
    (h : checkCanonicalXMLLiteral s = true) : checkWellFormedXMLLiteral s = true := by
  unfold checkWellFormedXMLLiteral
  rw [(checkCanonicalXMLLiteral_iff s).mp h]
  rfl

theorem checkCanonicalXMLLiteral_replicate_a (k : Nat) :
    checkCanonicalXMLLiteral (String.ofList (List.replicate k 'a')) = true := by
  apply (checkCanonicalXMLLiteral_iff _).mpr
  have hall : (List.replicate k 'a').all isSimpleCanonTextChar = true := by
    rw [List.all_eq_true]
    intro c hc
    rw [List.eq_of_mem_replicate hc]
    decide
  have hpass : canonicalizeXMLPass (String.ofList (List.replicate k 'a')) =
      some (String.ofList (List.replicate k 'a')) := by
    simp [canonicalizeXMLPass, String.toList_ofList, hall]
  simp [canonicalizeXMLLiteral, hpass]

end Sabrina.OWL2.Datatypes
