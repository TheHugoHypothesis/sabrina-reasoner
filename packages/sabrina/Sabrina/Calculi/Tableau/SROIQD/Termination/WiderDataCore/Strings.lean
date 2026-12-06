import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Numeric

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! ### 4. Natural length intervals (`NatBounds`) for string / URI / binary length facets -/

structure NatBounds where
  lower : Nat := 0
  upper : Option Nat := none
  deriving DecidableEq, Repr

def NatBounds.contains (b : NatBounds) (n : Nat) : Prop :=
  b.lower ≤ n ∧ b.upper.elim True (n ≤ ·)

instance (b : NatBounds) (n : Nat) : Decidable (b.contains n) := by
  rcases b with ⟨lo, hi⟩
  cases hi <;> unfold NatBounds.contains <;> dsimp <;> infer_instance

def NatBounds.intersect (a b : NatBounds) : NatBounds :=
  { lower := max a.lower b.lower,
    upper := match a.upper, b.upper with
      | none, y => y
      | x, none => x
      | some x, some y => some (min x y) }

theorem NatBounds.contains_intersect (a b : NatBounds) (n : Nat) :
    (a.intersect b).contains n ↔ a.contains n ∧ b.contains n := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  cases au <;> cases bu <;> simp [NatBounds.intersect, NatBounds.contains] <;> omega

def isNonEmptyNatBounds (b : NatBounds) : Bool :=
  match b.upper with
  | none => true
  | some hi => decide (b.lower ≤ hi)

private theorem isNonEmptyNatBounds_of_contains {b : NatBounds} {n : Nat}
    (h : b.contains n) : isNonEmptyNatBounds b = true := by
  rcases b with ⟨lo, hi⟩
  cases hi <;> simp [isNonEmptyNatBounds, NatBounds.contains] at h ⊢ <;> omega

def subtractNatBoundsOne (cur neg : NatBounds) : List NatBounds :=
  let left : List NatBounds :=
    if neg.lower = 0 then []
    else
      let cap := neg.lower - 1
      [{ lower := cur.lower,
         upper := match cur.upper with
           | none => some cap
           | some chi => some (min chi cap) }]
  let right : List NatBounds :=
    match neg.upper with
    | none => []
    | some nhi => [{ lower := max cur.lower (nhi + 1), upper := cur.upper }]
  (left ++ right).filter isNonEmptyNatBounds

theorem mem_subtractNatBoundsOne_iff (cur neg : NatBounds) (n : Nat) :
    (∃ b ∈ subtractNatBoundsOne cur neg, b.contains n) ↔ (cur.contains n ∧ ¬ neg.contains n) := by
  have hfilt : ∀ xs : List NatBounds,
      (∃ b ∈ xs.filter isNonEmptyNatBounds, b.contains n) ↔ (∃ b ∈ xs, b.contains n) := fun xs =>
    ⟨fun ⟨b, hb, hn⟩ => ⟨b, (List.mem_filter.mp hb).1, hn⟩,
     fun ⟨b, hb, hn⟩ => ⟨b, List.mem_filter.mpr ⟨hb, isNonEmptyNatBounds_of_contains hn⟩, hn⟩⟩
  unfold subtractNatBoundsOne
  rw [hfilt]
  rcases cur with ⟨clo, chi⟩
  rcases neg with ⟨nlo, nhi⟩
  by_cases hz : nlo = 0
  · subst hz
    cases chi <;> cases nhi <;> simp [NatBounds.contains] <;> omega
  · cases chi <;> cases nhi <;> simp [hz, NatBounds.contains] <;> omega

def foldSubtractNatBounds : List NatBounds → List NatBounds → List NatBounds
  | bs, [] => bs
  | bs, neg :: rest => foldSubtractNatBounds (bs.flatMap (subtractNatBoundsOne · neg)) rest

theorem mem_foldSubtractNatBounds_iff (bs negs : List NatBounds) (n : Nat) :
    (∃ b ∈ foldSubtractNatBounds bs negs, b.contains n) ↔
      ((∃ b ∈ bs, b.contains n) ∧ ∀ neg ∈ negs, ¬ neg.contains n) := by
  induction negs generalizing bs with
  | nil => simp [foldSubtractNatBounds]
  | cons neg rest ih =>
    simp only [foldSubtractNatBounds, ih, List.mem_flatMap, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨b, ⟨b₀, hb₀, hb⟩, hn⟩, hrest⟩
      have ⟨h1, h2⟩ := (mem_subtractNatBoundsOne_iff b₀ neg n).mp ⟨b, hb, hn⟩
      exact ⟨⟨b₀, hb₀, h1⟩, h2, hrest⟩
    · rintro ⟨⟨b₀, hb₀, h1⟩, h2, hrest⟩
      obtain ⟨b, hb, hn⟩ := (mem_subtractNatBoundsOne_iff b₀ neg n).mpr ⟨h1, h2⟩
      exact ⟨⟨b, ⟨b₀, hb₀, hb⟩, hn⟩, hrest⟩

def lenFacetBounds (f : Facet) : Option NatBounds :=
  match lengthFacet f.name, decodeLiteral f.bound with
  | some .length, some (.number q) =>
    if q.den = 1 ∧ 0 ≤ q.num then some ⟨q.num.toNat, some q.num.toNat⟩ else none
  | some .minLength, some (.number q) =>
    if q.den = 1 ∧ 0 ≤ q.num then some ⟨q.num.toNat, none⟩ else none
  | some .maxLength, some (.number q) =>
    if q.den = 1 ∧ 0 ≤ q.num then some ⟨0, some q.num.toNat⟩ else none
  | _, _ => none

def foldLenFacetBounds (acc : NatBounds) : List Facet → Option NatBounds
  | [] => some acc
  | f :: fs => do
    let fb ← lenFacetBounds f
    foldLenFacetBounds (acc.intersect fb) fs

theorem lenFacetBounds_holdsNat_iff {f : Facet} {fb : NatBounds}
    (hfb : lenFacetBounds f = some fb) {n : Nat} :
    (∃ q : Rat, decodeLiteral f.bound = some (.number q) ∧ q.den = 1 ∧ 0 ≤ q.num ∧
      ∃ lf, lengthFacet f.name = some lf ∧ lf.holdsNat q.num.toNat n) ↔ fb.contains n := by
  unfold lenFacetBounds at hfb
  cases hl : lengthFacet f.name with
  | none => simp [hl] at hfb
  | some lf =>
    cases hb : decodeLiteral f.bound with
    | none => simp [hl, hb] at hfb
    | some v =>
      cases v <;> simp only [hl, hb] at hfb
      case number q =>
        cases lf <;> simp only at hfb <;> split at hfb <;> try contradiction
        all_goals
          rename_i hq
          cases hfb
          constructor
          · rintro ⟨q', hq', _, _, lf', hlf', hh⟩
            cases hq'; cases hlf'
            simp only [LengthFacet.holdsNat, NatBounds.contains, Option.elim_some, Option.elim_none] at hh ⊢
            exact ⟨by omega, by first | trivial | omega⟩
          · intro hcon
            refine ⟨q, rfl, hq.1, hq.2, _, rfl, ?_⟩
            simp only [LengthFacet.holdsNat, NatBounds.contains, Option.elim_some, Option.elim_none] at hcon ⊢
            omega
      all_goals cases lf <;> contradiction

/-! Length-bounded witness generators for `String` and `List UInt8` -/

private def charOfNatSafe (k : Nat) : Char :=
  Char.ofNat (if k < 0xD800 then k else 0)

private theorem charOfNatSafe_inj {k₁ k₂ : Nat} (h1 : k₁ < 0xD800) (h2 : k₂ < 0xD800)
    (heq : charOfNatSafe k₁ = charOfNatSafe k₂) : k₁ = k₂ := by
  simp only [charOfNatSafe, h1, h2, ↓reduceIte] at heq
  have hv := congrArg Char.toNat heq
  have hvalid1 : k₁.isValidChar := by simp [Nat.isValidChar]; omega
  have hvalid2 : k₂.isValidChar := by simp [Nat.isValidChar]; omega
  have hs : UInt32.size = 4294967296 := rfl
  have hl1 : k₁ < UInt32.size := by omega
  have hl2 : k₂ < UInt32.size := by omega
  have he1 : (Char.ofNat k₁).toNat = k₁ := by
    simp only [Char.ofNat, hvalid1, ↓reduceDIte, Char.toNat, Char.ofNatAux]
    rfl
  have he2 : (Char.ofNat k₂).toNat = k₂ := by
    simp only [Char.ofNat, hvalid2, ↓reduceDIte, Char.toNat, Char.ofNatAux]
    rfl
  rw [he1, he2] at hv
  exact hv

/-- Fixed-length `m ≥ 1` distinct strings (`k < 55296`), or `""` for `m = 0`. -/
def fixedLenStr (m k : Nat) : String :=
  match m with
  | 0 => ""
  | m' + 1 => String.ofList (charOfNatSafe k :: List.replicate m' 'a')

theorem fixedLenStr_length (m k : Nat) : (fixedLenStr m k).length = m := by
  cases m <;> simp [fixedLenStr, String.length]

theorem fixedLenStr_inj {m k₁ k₂ : Nat} (hm : 0 < m) (h1 : k₁ < 0xD800) (h2 : k₂ < 0xD800)
    (h : fixedLenStr m k₁ = fixedLenStr m k₂) : k₁ = k₂ := by
  cases m with
  | zero => omega
  | succ m' =>
    have hl := congrArg String.toList h
    simp only [fixedLenStr, String.toList_ofList, List.cons.injEq] at hl
    exact charOfNatSafe_inj h1 h2 hl.1

/-- Fixed-length byte lists: for `m = 0` singleton `[]`, for `m = 1` all 256 bytes,
for `m ≥ 2` up to 65536 distinct byte lists. -/
def fixedLenBytes (m k : Nat) : List UInt8 :=
  match m with
  | 0 => []
  | 1 => [UInt8.ofNat k]
  | m' + 2 => UInt8.ofNat (k / 256) :: UInt8.ofNat (k % 256) :: List.replicate m' 0

theorem fixedLenBytes_length (m k : Nat) : (fixedLenBytes m k).length = m := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | m' + 2 => simp [fixedLenBytes]

theorem fixedLenBytes_inj1 {k₁ k₂ : Nat} (h1 : k₁ < 256) (h2 : k₂ < 256)
    (h : fixedLenBytes 1 k₁ = fixedLenBytes 1 k₂) : k₁ = k₂ := by
  simp only [fixedLenBytes, List.cons.injEq, and_true] at h
  have hv := congrArg UInt8.toNat h
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at hv
  omega

theorem fixedLenBytes_inj2 {m k₁ k₂ : Nat} (hm : 2 ≤ m) (h1 : k₁ < 65536) (h2 : k₂ < 65536)
    (h : fixedLenBytes m k₁ = fixedLenBytes m k₂) : k₁ = k₂ := by
  match m with
  | 0 | 1 => omega
  | m' + 2 =>
    simp only [fixedLenBytes, List.cons.injEq] at h
    have hv1 := congrArg UInt8.toNat h.1
    have hv2 := congrArg UInt8.toNat h.2.1
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at hv1 hv2
    omega

/-! ### 5. String subtype hierarchy and its witnesses -/

inductive StrTier where
  | language
  | ncname
  | name
  | nmtoken
  | token
  | normalizedString
  | string
  | plainLiteral
  deriving DecidableEq, Repr

def strTierOfIRI (t : IRI) : Option StrTier :=
  if t == xsd "language" then some .language
  else if t == xsd "NCName" then some .ncname
  else if t == xsd "Name" then some .name
  else if t == xsd "NMTOKEN" then some .nmtoken
  else if t == xsd "token" then some .token
  else if t == xsd "normalizedString" then some .normalizedString
  else if t == xsd "string" then some .string
  else if t == rdf "PlainLiteral" then some .plainLiteral
  else none

def StrTier.holds : StrTier → String → String → Bool
  | .language, s, l => l.isEmpty && isLanguageTag s
  | .ncname, s, l => l.isEmpty && isNCName s
  | .name, s, l => l.isEmpty && isName s
  | .nmtoken, s, l => l.isEmpty && isNMTOKEN s
  | .token, s, l => l.isEmpty && isToken s
  | .normalizedString, s, l => l.isEmpty && isNormalizedString s
  | .string, _, l => l.isEmpty
  | .plainLiteral, _, _ => true

theorem strTierOfIRI_supported {t : IRI} {tier : StrTier} (h : strTierOfIRI t = some tier) :
    supportedDatatype t = true := by
  unfold strTierOfIRI at h
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  split at h; · rename_i he; rw [beq_iff_eq.mp he]; decide
  cases h

theorem valueSpace_strTier_iff {t : IRI} {tier : StrTier} (h : strTierOfIRI t = some tier) (v : Value) :
    valueSpace t v ↔ ∃ s lang, tier.holds s lang = true ∧ v = .plainLiteral s lang := by
  rw [← checkValue_iff]
  unfold strTierOfIRI at h
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty && isLanguageTag s = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty && isNCName s = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty && isName s = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty && isNMTOKEN s = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty && isToken s = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty && isNormalizedString s = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (l.isEmpty = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  split at h
  · rename_i he; have ht := beq_iff_eq.mp he; subst ht; cases h
    cases v with
    | plainLiteral s l =>
      change (decide (true = true)) = true ↔ _
      simp [StrTier.holds]
    | _ => simp [StrTier.holds]; rfl
  cases h

private theorem hasDoubleSpace_of_no_space : ∀ cs : List Char, (∀ c ∈ cs, c ≠ ' ') →
    isToken.hasDoubleSpace cs = false
  | [], _ => rfl
  | [a], hns => by
    have ha : a ≠ ' ' := hns a (List.mem_cons_self ..)
    unfold isToken.hasDoubleSpace
    split <;> simp_all [isToken.hasDoubleSpace]
  | a :: b :: rest, hns => by
    have ha : a ≠ ' ' := hns a (List.mem_cons_self ..)
    have hrest := hasDoubleSpace_of_no_space (b :: rest) fun c hc => hns c (List.mem_cons_of_mem _ hc)
    unfold isToken.hasDoubleSpace
    split <;> simp_all

private theorem getLast?_getD_mem {α : Type} (c : α) (rest : List α) :
    rest.getLast?.getD c ∈ c :: rest := by
  cases h : rest.getLast? with
  | none => simp
  | some z => exact List.mem_cons_of_mem _ (List.mem_of_getLast? h)

private theorem isToken_of_no_ws {s : String} (hne : s.toList ≠ [])
    (hchar : ∀ c ∈ s.toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\t' ∧ c ≠ ' ') :
    isToken s = true := by
  have hnorm : isNormalizedString s = true := by
    simp only [isNormalizedString, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
    intro c hc
    have ⟨h1, h2, h3, _⟩ := hchar c hc
    exact ⟨⟨h1, h2⟩, h3⟩
  simp only [isToken, hnorm, Bool.true_and]
  cases hs : s.toList with
  | nil => exact (hne hs).elim
  | cons c rest =>
    have hc : c ≠ ' ' := (hchar c (hs ▸ List.mem_cons_self ..)).2.2.2
    have hlast : rest.getLast?.getD c ≠ ' ' := (hchar _ (hs ▸ getLast?_getD_mem c rest)).2.2.2
    have hds : isToken.hasDoubleSpace (c :: rest) = false :=
      hasDoubleSpace_of_no_space (c :: rest) fun x hx => (hchar x (hs ▸ hx)).2.2.2
    simp [hc, hlast, hds]

theorem isToken_of_isNMTOKEN {s : String} (h : isNMTOKEN s = true) : isToken s = true := by
  simp only [isNMTOKEN, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hall := List.all_eq_true.mp h.2
  have hne : s.toList ≠ [] := by
    intro hnil
    have h0 : s = "" := by
      have := congrArg String.ofList hnil
      simpa using this
    subst h0; cases h.1
  exact isToken_of_no_ws hne fun c hc => by
    have hnm := hall c hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro rfl; cases hnm)

theorem isToken_of_isName {s : String} (h : isName s = true) : isToken s = true := by
  unfold isName at h
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c rest =>
    rw [hs] at h
    obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp h
    have hall := List.all_eq_true.mp hr
    exact isToken_of_no_ws (by rw [hs]; exact List.cons_ne_nil c rest) fun x hx => by
      rw [hs] at hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro rfl; cases hc)
      · have hx' := hall x hmem
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro rfl; cases hx')

theorem isName_of_isNCName {s : String} (h : isNCName s = true) : isName s = true := by
  simp only [isNCName, Bool.and_eq_true] at h; exact h.1

theorem isNormalizedString_of_isToken {s : String} (h : isToken s = true) :
    isNormalizedString s = true := by
  simp only [isToken, Bool.and_eq_true] at h; exact h.1

/-- Witness string for exact string stratum `r ∈ 1..6` of length `k + 1`:
- `1`: `NCName` (`"_a...a"`)
- `2`: `Name \ NCName` (`":a...a"`)
- `3`: `NMTOKEN \ Name` (`"0a...a"`)
- `4`: `token \ NMTOKEN` (`"!a...a"`)
- `5`: `normalizedString \ token` (`" a...a"`)
- `6`: `string \ normalizedString` (`"\ta...a"`) -/
def stratumStr (c : Char) (k : Nat) : String :=
  String.ofList (c :: List.replicate k 'a')

theorem stratumStr_length (c : Char) (k : Nat) : (stratumStr c k).length = k + 1 := by
  simp [stratumStr, String.length]

theorem stratumStr_inj (c : Char) {k₁ k₂ : Nat} (h : stratumStr c k₁ = stratumStr c k₂) :
    k₁ = k₂ := by
  have hl := congrArg String.length h
  rw [stratumStr_length, stratumStr_length] at hl
  omega

private theorem stratumStr_isNormalizedString (c : Char) (k : Nat)
    (h1 : c ≠ '\r') (h2 : c ≠ '\n') (h3 : c ≠ '\t') :
    isNormalizedString (stratumStr c k) = true := by
  simp only [isNormalizedString, stratumStr, String.toList_ofList, List.all_cons, List.all_replicate,
    Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
  cases k with
  | zero => rfl
  | succ _ => simp

private theorem stratumStr_isToken (c : Char) (k : Nat)
    (h1 : c ≠ '\r') (h2 : c ≠ '\n') (h3 : c ≠ '\t') (h4 : c ≠ ' ') :
    isToken (stratumStr c k) = true :=
  isToken_of_no_ws (by simp [stratumStr]) fun x hx => by
    simp only [stratumStr, String.toList_ofList, List.mem_cons] at hx
    rcases hx with rfl | hrep
    · exact ⟨h1, h2, h3, h4⟩
    · rw [List.eq_of_mem_replicate hrep]; decide

private theorem stratumStr_isNMTOKEN_true (c : Char) (k : Nat)
    (hc : isNMTOKEN (String.ofList [c]) = true) :
    isNMTOKEN (stratumStr c k) = true := by
  simp only [isNMTOKEN, String.toList_ofList, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hc
  simp only [isNMTOKEN, stratumStr, String.toList_ofList, List.all_cons,
    List.all_replicate, Bool.and_eq_true, Bool.not_eq_true']
  have hne : (String.ofList (c :: List.replicate k 'a')).isEmpty = false := by
    cases h : (String.ofList (c :: List.replicate k 'a')).isEmpty
    · rfl
    · have := congrArg String.toList (String.isEmpty_iff.mp h)
      simp at this
  refine ⟨hne, hc.2, ?_⟩
  cases k with
  | zero => rfl
  | succ _ => simp; decide

private theorem stratumStr_isName_true (c : Char) (k : Nat)
    (hc : isName (String.ofList [c]) = true) :
    isName (stratumStr c k) = true := by
  simp only [isName, String.toList_ofList, List.all_nil, Bool.and_true] at hc
  simp only [isName, stratumStr, String.toList_ofList, List.all_replicate, Bool.and_eq_true]
  refine ⟨hc, ?_⟩
  cases k with
  | zero => rfl
  | succ _ => simp; decide

private theorem stratumStr_isNCName_true (c : Char) (k : Nat)
    (hc : isNCName (String.ofList [c]) = true) :
    isNCName (stratumStr c k) = true := by
  have hn : isName (String.ofList [c]) = true := isName_of_isNCName hc
  have hnc : c ≠ ':' := by intro rfl; cases hc
  have hnotmem : ':' ∉ (c :: List.replicate k 'a') := by
    intro hm
    rcases List.mem_cons.mp hm with heq | hrep
    · exact hnc heq.symm
    · have := List.eq_of_mem_replicate hrep; cases this
  have hcont : (c :: List.replicate k 'a').contains ':' = false := by
    cases h : (c :: List.replicate k 'a').contains ':'
    · rfl
    · exact (hnotmem (List.contains_iff_mem.mp h)).elim
  rw [isNCName, stratumStr_isName_true c k hn, Bool.true_and, stratumStr, String.toList_ofList, hcont]
  rfl

theorem stratumStr_flags_underscore (k : Nat) :
    isNormalizedString (stratumStr '_' k) = true ∧
    isToken (stratumStr '_' k) = true ∧
    isNMTOKEN (stratumStr '_' k) = true ∧
    isName (stratumStr '_' k) = true ∧
    isNCName (stratumStr '_' k) = true :=
  ⟨stratumStr_isNormalizedString '_' k (by decide) (by decide) (by decide),
   stratumStr_isToken '_' k (by decide) (by decide) (by decide) (by decide),
   stratumStr_isNMTOKEN_true '_' k (by decide),
   stratumStr_isName_true '_' k (by decide),
   stratumStr_isNCName_true '_' k (by decide)⟩

theorem stratumStr_flags_colon (k : Nat) :
    isNormalizedString (stratumStr ':' k) = true ∧
    isToken (stratumStr ':' k) = true ∧
    isNMTOKEN (stratumStr ':' k) = true ∧
    isName (stratumStr ':' k) = true ∧
    isNCName (stratumStr ':' k) = false :=
  ⟨stratumStr_isNormalizedString ':' k (by decide) (by decide) (by decide),
   stratumStr_isToken ':' k (by decide) (by decide) (by decide) (by decide),
   stratumStr_isNMTOKEN_true ':' k (by decide),
   stratumStr_isName_true ':' k (by decide),
   by simp [isNCName, stratumStr]⟩

theorem stratumStr_flags_zero (k : Nat) :
    isNormalizedString (stratumStr '0' k) = true ∧
    isToken (stratumStr '0' k) = true ∧
    isNMTOKEN (stratumStr '0' k) = true ∧
    isName (stratumStr '0' k) = false ∧
    isNCName (stratumStr '0' k) = false := by
  have hn : isName (stratumStr '0' k) = false := by
    simp only [isName, stratumStr, String.toList_ofList, Bool.and_eq_false_iff]
    exact .inl (by decide)
  exact ⟨stratumStr_isNormalizedString '0' k (by decide) (by decide) (by decide),
    stratumStr_isToken '0' k (by decide) (by decide) (by decide) (by decide),
    stratumStr_isNMTOKEN_true '0' k (by decide),
    hn, by simp [isNCName, hn]⟩

theorem stratumStr_flags_bang (k : Nat) :
    isNormalizedString (stratumStr '!' k) = true ∧
    isToken (stratumStr '!' k) = true ∧
    isNMTOKEN (stratumStr '!' k) = false ∧
    isName (stratumStr '!' k) = false ∧
    isNCName (stratumStr '!' k) = false := by
  have hnm : isNMTOKEN (stratumStr '!' k) = false := by
    simp only [isNMTOKEN, stratumStr, String.toList_ofList, List.all_cons, Bool.and_eq_false_iff]
    exact .inr (.inl (by decide))
  have hn : isName (stratumStr '!' k) = false := by
    simp only [isName, stratumStr, String.toList_ofList, Bool.and_eq_false_iff]
    exact .inl (by decide)
  exact ⟨stratumStr_isNormalizedString '!' k (by decide) (by decide) (by decide),
    stratumStr_isToken '!' k (by decide) (by decide) (by decide) (by decide),
    hnm, hn, by simp [isNCName, hn]⟩

theorem stratumStr_flags_space (k : Nat) :
    isNormalizedString (stratumStr ' ' k) = true ∧
    isToken (stratumStr ' ' k) = false ∧
    isNMTOKEN (stratumStr ' ' k) = false ∧
    isName (stratumStr ' ' k) = false ∧
    isNCName (stratumStr ' ' k) = false := by
  have ht : isToken (stratumStr ' ' k) = false := by simp [isToken, stratumStr]
  have hnm : isNMTOKEN (stratumStr ' ' k) = false := by
    cases h : isNMTOKEN (stratumStr ' ' k)
    · rfl
    · have := isToken_of_isNMTOKEN h; rw [ht] at this; cases this
  have hn : isName (stratumStr ' ' k) = false := by
    cases h : isName (stratumStr ' ' k)
    · rfl
    · have := isToken_of_isName h; rw [ht] at this; cases this
  exact ⟨stratumStr_isNormalizedString ' ' k (by decide) (by decide) (by decide),
    ht, hnm, hn, by simp [isNCName, hn]⟩

theorem stratumStr_flags_tab (k : Nat) :
    isNormalizedString (stratumStr '\t' k) = false ∧
    isToken (stratumStr '\t' k) = false ∧
    isNMTOKEN (stratumStr '\t' k) = false ∧
    isName (stratumStr '\t' k) = false ∧
    isNCName (stratumStr '\t' k) = false := by
  have hns : isNormalizedString (stratumStr '\t' k) = false := by simp [isNormalizedString, stratumStr]
  have ht : isToken (stratumStr '\t' k) = false := by simp [isToken, hns]
  have hnm : isNMTOKEN (stratumStr '\t' k) = false := by
    cases h : isNMTOKEN (stratumStr '\t' k)
    · rfl
    · have := isToken_of_isNMTOKEN h; rw [ht] at this; cases this
  have hn : isName (stratumStr '\t' k) = false := by
    cases h : isName (stratumStr '\t' k)
    · rfl
    · have := isToken_of_isName h; rw [ht] at this; cases this
  exact ⟨hns, ht, hnm, hn, by simp [isNCName, hn]⟩

def stratumWitness (c : Char) (k : Nat) : String :=
  if c = 'a' then languageWitness k else stratumStr c k

theorem stratumWitness_inj (c : Char) {j k : Nat}
    (h : stratumWitness c j = stratumWitness c k) : j = k := by
  unfold stratumWitness at h
  split at h
  · have hl := congrArg String.length h
    simp only [languageWitness_length] at hl
    omega
  · exact stratumStr_inj c h


end Sabrina.OWL2.SROIQD.Termination.WiderData
