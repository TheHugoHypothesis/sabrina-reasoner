/-
Copyright (c) 2026 SABRINA Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashMap.Lemmas
import Proofs.Frontend.IO.FunctionalSyntaxFastScanner

/-!
# FunctionalSyntaxFast Cache Soundness (Step B3b)

Proves that none of the five performance caches in `Sabrina.OWL2.FunctionalSyntaxFast`
(`iriPool`, `iriSlicePool`, `expanded`, `expandedSlice`, and `prefixIndex`) ever change a
parse result, including under hash collisions and after prefix redeclarations (Extension E1).

## Main results

* `sliceEq_rawExtract_eq`: if `sliceEq src s1 e1 s2 e2 = true` on two valid UTF-8 slices
  `AtSlice src s1 e1 mid1` and `AtSlice src s2 e2 mid2`, then
  `rawExtract src s1 e1 = rawExtract src s2 e2` (immunity to FNV-1a / 32-bit tag collisions).
* `slicePool_get?_sound` and `slicePool_insertNew_wf`: open-addressed `SlicePool` lookup,
  insertion, and rehashing preserve `SlicePoolWF`.
* `internSlice_equiv`: `internSlice` on a well-formed `.iri` token always returns
  `rawExtract src tok.start tok.stop` and preserves `CacheWF` and all non-cache fields.
* `addPrefix_equiv`: `addPrefix` preserves `CacheWF` across prefix shadowing/redeclaration,
  updating `prefixes` and `prefixIndex` and clearing `expanded` and `expandedSlice`.
* `expandIRITok_equiv`: `expandIRITok` on a well-formed `.abbrevIRI` or `.prefixName` token
  matches `FunctionalSyntax.expandIRI` identically (same IRI, same `expanded` cache domain
  and values, same `iriBudget` decrement, and exact `iriExpansionError` agreement).
-/

namespace Sabrina.OWL2.FunctionalSyntaxFast.Proofs

open Sabrina.OWL2
open Sabrina.OWL2.ByteScan (rawExtract)
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.FunctionalSyntaxFast

/-! ### 1. `sliceEq` Soundness (Hash Collision Immunity) -/

private theorem byteArray_getElem_eq_of_eq {a b : ByteArray} (h : a = b) (i : Nat)
    (h1 : i < a.size) (h2 : i < b.size) : a[i]'h1 = b[i]'h2 := by
  cases h; rfl

theorem atSlice_getUTF8Byte {src : String} {s e : Nat} {mid : List Char}
    (h : AtSlice src s e mid) {k : Nat} (hk : k < e - s) :
    src.getUTF8Byte ⟨s + k⟩ (show s + k < src.utf8ByteSize by
        have ⟨_, _, hle⟩ := atSlice_bounds h; omega) =
      mid.utf8Encode[k]'(by
        have ⟨hb, _, _⟩ := atSlice_bounds h
        rw [← charsBytes_eq_utf8Encode_size]; omega) := by
  rcases h with ⟨pref, suf, hs, hpref, hlen⟩
  rw [String.getUTF8Byte_eq_getElem]
  have hba : src.toByteArray = pref.utf8Encode ++ (mid.utf8Encode ++ suf.utf8Encode) := by
    have hof := congrArg String.toByteArray (String.ofList_toList (s := src))
    rw [String.toByteArray_ofList, hs, List.append_assoc] at hof
    rw [← hof, List.utf8Encode_append, List.utf8Encode_append]
  have hps : pref.utf8Encode.size = s := by
    rw [← charsBytes_eq_utf8Encode_size, hpref]
  have hlen' : s + charsBytes mid = e := by
    rw [charsBytes_append, hpref] at hlen; exact hlen
  have hms : mid.utf8Encode.size = e - s := by
    rw [← charsBytes_eq_utf8Encode_size]; omega
  have hlt1 : s + k < src.toByteArray.size := by
    rw [String.size_toByteArray]
    have ⟨_, _, hle⟩ := atSlice_bounds ⟨pref, suf, hs, hpref, hlen⟩
    omega
  rw [byteArray_getElem_eq_of_eq hba (s + k) hlt1 (by rw [← hba]; exact hlt1)]
  rw [ByteArray.getElem_append_right (by omega)]
  have hsub : s + k - pref.utf8Encode.size = k := by omega
  simp only [hsub]
  rw [ByteArray.getElem_append_left (by omega)]

theorem sliceEqRevGo_eq_true {src : String} {s1 p1 p2 : Nat}
    {h1 : p1 ≤ src.utf8ByteSize} {h2 : p2 ≤ src.utf8ByteSize} {hle : p1 - s1 ≤ p2}
    (heq : sliceEqRevGo src s1 p1 p2 h1 h2 hle = true) :
    ∀ k (hk : k < p1 - s1),
      src.getUTF8Byte ⟨s1 + k⟩ (show s1 + k < src.utf8ByteSize by omega) =
      src.getUTF8Byte ⟨p2 - (p1 - s1) + k⟩ (show p2 - (p1 - s1) + k < src.utf8ByteSize by omega) := by
  suffices ∀ n s1 p1 p2 (h1 : p1 ≤ src.utf8ByteSize) (h2 : p2 ≤ src.utf8ByteSize)
      (hle : p1 - s1 ≤ p2), p1 - s1 ≤ n →
      sliceEqRevGo src s1 p1 p2 h1 h2 hle = true →
      ∀ k (hk : k < p1 - s1),
        src.getUTF8Byte ⟨s1 + k⟩ (show s1 + k < src.utf8ByteSize by omega) =
        src.getUTF8Byte ⟨p2 - (p1 - s1) + k⟩ (show p2 - (p1 - s1) + k < src.utf8ByteSize by omega) from
    this (p1 - s1) s1 p1 p2 h1 h2 hle (Nat.le_refl _) heq
  intro n; induction n with
  | zero => intro s1 p1 p2 _ _ _ hle _ k hk; omega
  | succ n ih =>
    intro s1 p1 p2 h1 h2 hle hbn heq k hk
    rw [sliceEqRevGo] at heq
    have hlt : s1 < p1 := by omega
    rw [dite_eq_left hlt] at heq
    dsimp only at heq
    by_cases hne :
        (src.getUTF8Byte ⟨p1 - 1⟩ (show p1 - 1 < src.utf8ByteSize by omega) !=
         src.getUTF8Byte ⟨p2 - 1⟩ (show p2 - 1 < src.utf8ByteSize by omega)) = true
    · rw [ite_eq_left hne] at heq; cases heq
    · rw [ite_eq_right (fun hc => False.elim (hne hc))] at heq
      have hlast : src.getUTF8Byte ⟨p1 - 1⟩ (show p1 - 1 < src.utf8ByteSize by omega) =
          src.getUTF8Byte ⟨p2 - 1⟩ (show p2 - 1 < src.utf8ByteSize by omega) := by
        have hbf : (src.getUTF8Byte ⟨p1 - 1⟩ (show p1 - 1 < src.utf8ByteSize by omega) !=
            src.getUTF8Byte ⟨p2 - 1⟩ (show p2 - 1 < src.utf8ByteSize by omega)) = false :=
          Bool.eq_false_iff.mpr hne
        simp only [bne, Bool.not_eq_false'] at hbf
        exact beq_iff_eq.mp hbf
      by_cases hklt : k < p1 - 1 - s1
      · have hrec := ih s1 (p1 - 1) (p2 - 1) (by omega) (by omega) (by omega)
          (by omega) heq k hklt
        have hidx : p2 - 1 - (p1 - 1 - s1) + k = p2 - (p1 - s1) + k := by omega
        simpa [hidx] using hrec
      · have hkeq1 : s1 + k = p1 - 1 := by omega
        have hkeq2 : p2 - (p1 - s1) + k = p2 - 1 := by omega
        simpa [hkeq1, hkeq2] using hlast

theorem sliceEq_eq_true {src : String} {s1 e1 s2 e2 : Nat}
    (_hs1 : s1 ≤ e1) (hs2 : s2 ≤ e2)
    (heq : sliceEq src s1 e1 s2 e2 = true) :
    e1 - s1 = e2 - s2 ∧ e1 ≤ src.utf8ByteSize ∧ e2 ≤ src.utf8ByteSize ∧
    ∀ k (_hk : k < e1 - s1) (h1 : s1 + k < src.utf8ByteSize) (h2 : s2 + k < src.utf8ByteSize),
      src.getUTF8Byte ⟨s1 + k⟩ h1 = src.getUTF8Byte ⟨s2 + k⟩ h2 := by
  unfold sliceEq at heq
  dsimp only at heq
  by_cases hn : (e1 - s1 == e2 - s2) = true
  · rw [dite_eq_left hn] at heq
    have hlen : e1 - s1 = e2 - s2 := beq_iff_eq.mp hn
    by_cases h1 : e1 ≤ src.utf8ByteSize
    · rw [dite_eq_left h1] at heq
      by_cases h2 : e2 ≤ src.utf8ByteSize
      · rw [dite_eq_left h2] at heq
        refine ⟨hlen, h1, h2, fun k hk _ _ => ?_⟩
        have hrev := sliceEqRevGo_eq_true heq k hk
        have hidx : e2 - (e1 - s1) + k = s2 + k := by omega
        simpa [hidx] using hrev
      · rw [dite_eq_right h2] at heq; cases heq
    · rw [dite_eq_right h1] at heq; cases heq
  · rw [dite_eq_right hn] at heq; cases heq

theorem atSlice_rawExtract_self {src : String} {s e : Nat} {mid : List Char}
    (h : AtSlice src s e mid) : rawExtract src s e = String.ofList mid := by
  have h1 : AtSlice src s e (mid ++ []) := by simpa using h
  have h2 : AtSlice src e e [] := by
    have ⟨hb, _, _⟩ := atSlice_bounds h
    have := atSlice_append_split h1
    simpa [hb] using this
  exact atSlice_rawExtract h1 h2

/-- Hash-collision immunity: byte-level `sliceEq` equality on any two valid UTF-8 slices
    implies exact `rawExtract` string equality. -/
theorem sliceEq_rawExtract_eq {src : String} {s1 e1 s2 e2 : Nat} {mid1 mid2 : List Char}
    (h1 : AtSlice src s1 e1 mid1) (h2 : AtSlice src s2 e2 mid2)
    (heq : sliceEq src s1 e1 s2 e2 = true) :
    rawExtract src s1 e1 = rawExtract src s2 e2 := by
  have ⟨hb1, hs1, hle1⟩ := atSlice_bounds h1
  have ⟨hb2, hs2, hle2⟩ := atSlice_bounds h2
  have ⟨hlen, _, _, hbytes⟩ := sliceEq_eq_true (by omega) (by omega) heq
  have hsz1 : mid1.utf8Encode.size = e1 - s1 := by rw [← charsBytes_eq_utf8Encode_size]; omega
  have hsz2 : mid2.utf8Encode.size = e2 - s2 := by rw [← charsBytes_eq_utf8Encode_size]; omega
  have henc : mid1.utf8Encode = mid2.utf8Encode := by
    apply ByteArray.ext
    apply Array.ext
    · change mid1.utf8Encode.size = mid2.utf8Encode.size; omega
    · intro k hk1 hk2
      have hlt : k < e1 - s1 := by change k < mid1.utf8Encode.size at hk1; omega
      have ha := atSlice_getUTF8Byte h1 hlt
      have hb := atSlice_getUTF8Byte h2 (by omega : k < e2 - s2)
      have hc := hbytes k hlt (by omega) (by omega)
      change mid1.utf8Encode[k]'(by omega) = mid2.utf8Encode[k]'(by omega)
      rw [← ha, ← hb, hc]
  have hstr : String.ofList mid1 = String.ofList mid2 := by
    apply String.toByteArray_inj.mp
    rw [String.toByteArray_ofList, String.toByteArray_ofList]
    exact henc
  rw [atSlice_rawExtract_self h1, atSlice_rawExtract_self h2, hstr]

/-! ### 2. Open-Addressed `SlicePool` Soundness -/

/-- Well-formedness of the four parallel arrays backing a `SlicePool` against a
    specification `spec : String → Option IRI`. Every occupied slot (`stops[i] ≠ 0`)
    records a valid UTF-8 slice `[starts[i], stops[i])` of `src` whose `rawExtract` maps
    to `vals[i]` under `spec`. -/
def SlicePoolArrWF (src : String) (starts stops hashes : Array UInt32) (vals : Array IRI)
    (spec : String → Option IRI) : Prop :=
  starts.size = stops.size ∧
  hashes.size = stops.size ∧
  vals.size = stops.size ∧
  ∀ i (hi : i < stops.size),
    let stp := (stops[i]'hi).toNat
    stp ≠ 0 →
      ∀ (his : i < starts.size) (hiv : i < vals.size),
        let strt := (starts[i]'his).toNat
        (∃ mid, AtSlice src strt stp mid) ∧
        spec (rawExtract src strt stp) = some (vals[i]'hiv)

/-- Well-formedness of a `SlicePool` against `spec`. -/
def SlicePoolWF (src : String) (p : SlicePool) (spec : String → Option IRI) : Prop :=
  SlicePoolArrWF src p.starts p.stops p.hashes p.vals spec

theorem slicePoolArrWF_replicate (src : String) (n : Nat) (spec : String → Option IRI) :
    SlicePoolArrWF src (Array.replicate n (0 : UInt32)) (Array.replicate n (0 : UInt32))
      (Array.replicate n (0 : UInt32)) (Array.replicate n "") spec := by
  refine ⟨by simp, by simp, by simp, fun i hi hne _ _ => ?_⟩
  simp only [Array.getElem_replicate] at hne
  exact False.elim (hne rfl)

theorem slicePoolWF_empty (src : String) (spec : String → Option IRI) :
    SlicePoolWF src {} spec :=
  slicePoolArrWF_replicate src 256 spec

theorem slicePoolWF_mono {src : String} {p : SlicePool} {spec1 spec2 : String → Option IRI}
    (hwf : SlicePoolWF src p spec1)
    (hmono : ∀ k v, spec1 k = some v → spec2 k = some v) :
    SlicePoolWF src p spec2 := by
  rcases hwf with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun i hi hne his hiv => ?_⟩
  obtain ⟨hat, hsp⟩ := h4 i hi hne his hiv
  exact ⟨hat, hmono _ _ hsp⟩

private theorem array_getElem!_of_lt {α : Type} [Inhabited α] {a : Array α} {i : Nat}
    (hi : i < a.size) : a[i]! = a[i]'hi := by
  simp [hi]

private theorem array_getElem!_of_ge {α : Type} [Inhabited α] {a : Array α} {i : Nat}
    (hge : ¬ i < a.size) : a[i]! = default := by
  simp [hge]

private theorem slicePoolProbeGet_sound {src : String} {p : SlicePool}
    {spec : String → Option IRI} (hwf : SlicePoolWF src p spec)
    {start stop : Nat} {mid : List Char} (hat : AtSlice src start stop mid)
    {hTag : UInt32} {mask slot fuel : Nat} {iri : IRI}
    (hget : slicePoolProbeGet p src start stop hTag mask slot fuel = some iri) :
    spec (rawExtract src start stop) = some iri := by
  induction fuel generalizing slot with
  | zero => simp [slicePoolProbeGet] at hget
  | succ fuel' ih =>
    unfold slicePoolProbeGet at hget
    dsimp only at hget
    by_cases hz : ((p.stops[slot]!).toNat == 0) = true
    · rw [ite_eq_left hz] at hget; cases hget
    · rw [ite_eq_right (fun hc => False.elim (hz hc))] at hget
      have hne0 : (p.stops[slot]!).toNat ≠ 0 := fun h0 => hz (beq_iff_eq.mpr h0)
      have hlt : slot < p.stops.size := Decidable.byContradiction fun hge => by
        have hd : p.stops[slot]! = (0 : UInt32) := array_getElem!_of_ge hge
        rw [hd] at hne0; exact hne0 rfl
      rcases hwf with ⟨hs_sz, hh_sz, hv_sz, hslots⟩
      by_cases hhit : (p.hashes[slot]! == hTag &&
          sliceEq src (p.starts[slot]!).toNat (p.stops[slot]!).toNat start stop) = true
      · rw [ite_eq_left hhit] at hget
        injection hget with hiri; subst hiri
        have hseq := (Bool.and_eq_true _ _ |>.mp hhit).2
        rw [array_getElem!_of_lt hlt] at hne0 hseq
        rw [array_getElem!_of_lt (by omega : slot < p.starts.size)] at hseq
        rw [array_getElem!_of_lt (by omega : slot < p.vals.size)]
        obtain ⟨⟨mid1, hat1⟩, hspec1⟩ := hslots slot hlt hne0 (by omega) (by omega)
        rw [← sliceEq_rawExtract_eq hat1 hat hseq]
        exact hspec1
      · rw [ite_eq_right (fun hc => False.elim (hhit hc))] at hget
        exact ih hget

/-- Any hit in `SlicePool.get?` on a valid UTF-8 slice returns the value prescribed by `spec`,
    regardless of hash collisions. -/
theorem slicePool_get?_sound {src : String} {p : SlicePool} {spec : String → Option IRI}
    (hwf : SlicePoolWF src p spec)
    {start stop : Nat} {mid : List Char} (hat : AtSlice src start stop mid)
    {iri : IRI} (hget : p.get? src start stop = some iri) :
    spec (rawExtract src start stop) = some iri := by
  unfold SlicePool.get? at hget
  dsimp only at hget
  by_cases hskip : (p.stops.size == 0 || stop == 0) = true
  · rw [ite_eq_left hskip] at hget; cases hget
  · rw [ite_eq_right (fun hc => False.elim (hskip hc))] at hget
    exact slicePoolProbeGet_sound hwf hat hget

private theorem toUInt32_toNat_of_lt {n : Nat} (h : n < 4294967296) :
    n.toUInt32.toNat = n := by
  change n % UInt32.size = n
  have : UInt32.size = 4294967296 := rfl
  exact Nat.mod_eq_of_lt (by omega)

private theorem slicePoolProbeInsert_wf {src : String}
    {starts stops hashes : Array UInt32} {vals : Array IRI}
    {spec : String → Option IRI}
    (hwf : SlicePoolArrWF src starts stops hashes vals spec)
    {start stop : Nat} {mid : List Char}
    (hat : AtSlice src start stop mid)
    (hstop_lt : stop < 4294967296)
    {iri : IRI} (hspec : spec (rawExtract src start stop) = some iri)
    {hTag : UInt32} {mask slot fuel : Nat} :
    let res := slicePoolProbeInsert starts stops hashes vals src start stop hTag iri mask slot fuel
    SlicePoolArrWF src res.1 res.2.1 res.2.2.1 res.2.2.2.1 spec := by
  induction fuel generalizing slot with
  | zero => exact hwf
  | succ fuel' ih =>
    unfold slicePoolProbeInsert
    dsimp only
    rcases hwf with ⟨hs_sz, hh_sz, hv_sz, hslots⟩
    by_cases hz : ((stops[slot]!).toNat == 0) = true
    · rw [ite_eq_left hz]
      have hstart_le : start ≤ stop := by have ⟨hb, _, _⟩ := atSlice_bounds hat; omega
      have hstart_u32 : start.toUInt32.toNat = start := toUInt32_toNat_of_lt (by omega)
      have hstop_u32 : stop.toUInt32.toNat = stop := toUInt32_toNat_of_lt hstop_lt
      refine ⟨by simp [hs_sz], by simp [hh_sz],
              by simp [hv_sz], fun i hi hne his hiv => ?_⟩
      have hi' : i < stops.size := by simpa [Array.size_set!] using hi
      have his' : i < starts.size := by simpa [Array.size_set!] using his
      have hiv' : i < vals.size := by simpa [Array.size_set!] using hiv
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi',
                 Array.getElem_setIfInBounds his', Array.getElem_setIfInBounds hiv'] at hne ⊢
      by_cases hislot : slot = i
      · subst hislot
        simp only [↓reduceIte, hstart_u32, hstop_u32]
        exact ⟨⟨mid, hat⟩, hspec⟩
      · simp only [hislot, ↓reduceIte] at hne ⊢
        exact hslots i hi' hne his' hiv'
    · rw [ite_eq_right (fun hc => False.elim (hz hc))]
      have hne0 : (stops[slot]!).toNat ≠ 0 := fun h0 => hz (beq_iff_eq.mpr h0)
      have hlt : slot < stops.size := Decidable.byContradiction fun hge => by
        have hd : stops[slot]! = (0 : UInt32) := array_getElem!_of_ge hge
        rw [hd] at hne0; exact hne0 rfl
      by_cases hhit : (hashes[slot]! == hTag &&
          sliceEq src (starts[slot]!).toNat (stops[slot]!).toNat start stop) = true
      · rw [ite_eq_left hhit]
        have hseq := (Bool.and_eq_true _ _ |>.mp hhit).2
        rw [array_getElem!_of_lt hlt] at hne0 hseq
        rw [array_getElem!_of_lt (by omega : slot < starts.size)] at hseq
        obtain ⟨⟨mid1, hat1⟩, _⟩ := hslots slot hlt hne0 (by omega) (by omega)
        have hraw_eq := sliceEq_rawExtract_eq hat1 hat hseq
        refine ⟨hs_sz, hh_sz, by simp [hv_sz], fun i hi hne his hiv => ?_⟩
        have hiv' : i < vals.size := by simpa [Array.size_set!] using hiv
        simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hiv']
        by_cases hislot : slot = i
        · subst hislot
          simp only [↓reduceIte, hraw_eq]
          exact ⟨⟨mid1, hat1⟩, hspec⟩
        · simp only [hislot, ↓reduceIte]
          exact hslots i hi hne his hiv'
      · rw [ite_eq_right (fun hc => False.elim (hhit hc))]
        exact ih

private theorem slicePoolRehashGo_wf {src : String}
    {oldStarts oldStops oldHashes : Array UInt32} {oldVals : Array IRI}
    {spec : String → Option IRI}
    (hold : SlicePoolArrWF src oldStarts oldStops oldHashes oldVals spec)
    {newMask oldCap : Nat} :
    ∀ {i : Nat} {starts stops hashes : Array UInt32} {vals : Array IRI},
      SlicePoolArrWF src starts stops hashes vals spec →
      let res := slicePoolRehashGo oldStarts oldStops oldHashes oldVals src newMask i oldCap
        starts stops hashes vals
      SlicePoolArrWF src res.1 res.2.1 res.2.2.1 res.2.2.2 spec := by
  suffices ∀ n i starts stops hashes vals, oldCap - i ≤ n →
      SlicePoolArrWF src starts stops hashes vals spec →
      let res := slicePoolRehashGo oldStarts oldStops oldHashes oldVals src newMask i oldCap
        starts stops hashes vals
      SlicePoolArrWF src res.1 res.2.1 res.2.2.1 res.2.2.2 spec from
    fun {i starts stops hashes vals} hwf =>
      this (oldCap - i) i starts stops hashes vals (Nat.le_refl _) hwf
  intro n; induction n with
  | zero =>
    intro i starts stops hashes vals hle hwf
    rw [slicePoolRehashGo, dite_eq_right (by omega)]
    exact hwf
  | succ n ih =>
    intro i starts stops hashes vals hle hwf
    rw [slicePoolRehashGo]
    by_cases hlt : i < oldCap
    · rw [dite_eq_left hlt]
      dsimp only
      by_cases hz : ((oldStops[i]!).toNat == 0) = true
      · rw [ite_eq_left hz]
        exact ih (i + 1) starts stops hashes vals (by omega) hwf
      · rw [ite_eq_right (fun hc => False.elim (hz hc))]
        have hne0 : (oldStops[i]!).toNat ≠ 0 := fun h0 => hz (beq_iff_eq.mpr h0)
        have hilt : i < oldStops.size := Decidable.byContradiction fun hge => by
          have hd : oldStops[i]! = (0 : UInt32) := array_getElem!_of_ge hge
          rw [hd] at hne0; exact hne0 rfl
        rcases hold with ⟨hs_sz, hh_sz, hv_sz, hslots⟩
        rw [array_getElem!_of_lt hilt] at hne0 ⊢
        rw [array_getElem!_of_lt (by omega : i < oldStarts.size),
            array_getElem!_of_lt (by omega : i < oldVals.size)]
        obtain ⟨⟨mid, hat⟩, hspec⟩ := hslots i hilt hne0 (by omega) (by omega)
        have hstp_lt : (oldStops[i]'hilt).toNat < 4294967296 := (oldStops[i]'hilt).toFin.isLt
        have hwf' := slicePoolProbeInsert_wf hwf hat hstp_lt hspec
          (hTag := oldHashes[i]!) (mask := newMask)
          (slot := (hashRange src (oldStarts[i]'(by omega)).toNat
            (oldStops[i]'hilt).toNat).toNat &&& newMask)
          (fuel := newMask + 1)
        exact ih (i + 1) _ _ _ _ (by omega) hwf'
    · rw [dite_eq_right hlt]; exact hwf

/-- `SlicePool.insertNew` preserves `SlicePoolWF` across direct inserts, empty-table
    initialization, and 2x rehashing. -/
theorem slicePool_insertNew_wf {src : String} {p : SlicePool} {spec : String → Option IRI}
    (hwf : SlicePoolWF src p spec)
    {start stop : Nat} {mid : List Char} (hat : AtSlice src start stop mid)
    {iri : IRI} (hspec : spec (rawExtract src start stop) = some iri) :
    SlicePoolWF src (p.insertNew src start stop iri) spec := by
  unfold SlicePool.insertNew
  by_cases hguard : (stop == 0 || decide (stop ≥ 4294967296)) = true
  · rw [ite_eq_left hguard]; exact hwf
  · rw [ite_eq_right (fun hc => False.elim (hguard hc))]
    have hstop_lt : stop < 4294967296 := by
      have hf : (stop == 0 || decide (stop ≥ 4294967296)) = false := Bool.eq_false_iff.mpr hguard
      have h2 := (Bool.or_eq_false_iff.mp hf).2
      have : ¬ (stop ≥ 4294967296) := by intro hge; simp [hge] at h2
      omega
    cases p with
    | mk starts stops hashes vals count =>
      dsimp only
      by_cases hcap : (stops.size == 0) = true
      · rw [ite_eq_left hcap]
        generalize (256 : Nat) = n
        exact slicePoolProbeInsert_wf (slicePoolArrWF_replicate src n spec) hat hstop_lt hspec
      · rw [ite_eq_right (fun hc => False.elim (hcap hc))]
        by_cases hload : (count + 1) * 4 ≥ stops.size * 3
        · rw [ite_eq_left hload]
          exact slicePoolProbeInsert_wf
            (slicePoolRehashGo_wf hwf (slicePoolArrWF_replicate src (stops.size * 2) spec))
            hat hstop_lt hspec
        · rw [ite_eq_right hload]
          exact slicePoolProbeInsert_wf hwf hat hstop_lt hspec

/-! ### 3. HashMap & Prefix Index Invariants -/

/-- `iriPool` only ever maps a string to itself (identity interning). -/
def IriPoolWF (m : Std.HashMap String IRI) : Prop :=
  ∀ k v, m.get? k = some v → v = k

theorem iriPoolWF_empty : IriPoolWF ({} : Std.HashMap String IRI) := by
  intro k v h
  rw [Std.HashMap.get?_eq_getElem?] at h
  have : ({} : Std.HashMap String IRI)[k]? = none := Std.HashMap.getElem?_emptyWithCapacity
  rw [this] at h
  cases h

theorem iriPoolWF_insert_self {m : Std.HashMap String IRI} (hwf : IriPoolWF m) (s : String) :
    IriPoolWF (m.insert s s) := by
  intro k v h
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
  by_cases hk : (s == k) = true
  · rw [ite_eq_left hk] at h
    injection h with hv; subst hv
    exact beq_iff_eq.mp hk
  · rw [ite_eq_right (fun hc => False.elim (hk hc))] at h
    rw [← Std.HashMap.get?_eq_getElem?] at h
    exact hwf k v h

/-- `prefixIndex` agrees with `prefixes.lookup` on every prefix name, including after
    shadowing redeclarations (Extension E1). -/
def PrefixIndexWF (prefixes : PrefixMap) (idx : Std.HashMap String IRI) : Prop :=
  ∀ pfx, idx.get? pfx = prefixes.lookup pfx

private theorem findSome?_eq_lookup (l : List (String × IRI)) (k : String) :
    List.findSome? (fun p => if (p.1 == k) = true then some p.2 else none) l = l.lookup k := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.findSome?_cons, List.lookup]
    by_cases h : (a == k) = true
    · have ha : a = k := beq_iff_eq.mp h
      subst ha
      simp only [beq_self_eq_true, ↓reduceIte]
    · have hf : (a == k) = false := Bool.eq_false_iff.mpr h
      have hf' : (k == a) = false := by
        apply Bool.eq_false_iff.mpr; intro hk
        exact h (beq_iff_eq.mpr (beq_iff_eq.mp hk).symm)
      simp only [hf, hf', Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem prefixIndexWF_ofList_reverse (l : PrefixMap) :
    PrefixIndexWF l (Std.HashMap.ofList l.reverse) := by
  intro pfx
  change ((∅ : Std.HashMap String IRI).insertMany l.reverse)[pfx]? = l.lookup pfx
  rw [Std.HashMap.getElem?_insertMany_list]
  have hempty : (∅ : Std.HashMap String IRI)[pfx]? = none :=
    Std.HashMap.getElem?_emptyWithCapacity
  rw [hempty, Option.or_none]
  have hrev : ∀ (f : String × IRI → Option IRI) (xs : List (String × IRI)),
      List.findSomeRev? f xs = List.findSome? f xs.reverse := fun f xs => by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.findSomeRev?, List.reverse_cons, List.findSome?_append, ih,
                 List.findSome?_cons, List.findSome?_nil]
      cases List.findSome? f as.reverse <;> cases f a <;> rfl
  rw [hrev, List.reverse_reverse]
  exact findSome?_eq_lookup l pfx

theorem prefixIndexWF_insert {prefixes : PrefixMap} {idx : Std.HashMap String IRI}
    (hwf : PrefixIndexWF prefixes idx) (pfx : String) (iri : IRI) :
    PrefixIndexWF ((pfx, iri) :: prefixes) (idx.insert pfx iri) := by
  intro k
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  simp only [List.lookup]
  by_cases h : (pfx == k) = true
  · have heq : pfx = k := beq_iff_eq.mp h
    subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
  · have hf : (pfx == k) = false := Bool.eq_false_iff.mpr h
    have hf' : (k == pfx) = false := by
      apply Bool.eq_false_iff.mpr; intro hk
      exact h (beq_iff_eq.mpr (beq_iff_eq.mp hk).symm)
    simp only [hf, hf', Bool.false_eq_true, ↓reduceIte]
    rw [← Std.HashMap.get?_eq_getElem?]
    exact hwf k

theorem prefixIndexWF_orElse_eq {prefixes : PrefixMap} {idx : Std.HashMap String IRI}
    (hwf : PrefixIndexWF prefixes idx) (pfx : String) :
    (idx.get? pfx <|> prefixes.lookup pfx) = prefixes.lookup pfx := by
  rw [hwf pfx]
  cases prefixes.lookup pfx <;> rfl

/-! ### 4. Combined Fast-Parser Cache Invariant (`CacheWF`) -/

/-- All five caches in `FunctionalSyntaxFast.ParseState` are sound with respect to
    `src`, `st.prefixes`, and `st.expanded`. -/
structure CacheWF (src : String) (st : ParseState) : Prop where
  prefixIdx : PrefixIndexWF st.prefixes st.prefixIndex
  iriPool : IriPoolWF st.iriPool
  iriSlice : SlicePoolWF src st.iriSlicePool (fun s => some s)
  expandedSlice : SlicePoolWF src st.expandedSlice (fun s => st.expanded.get? s)

theorem cacheWF_init (src : String) (docId : String) (budget : Nat) :
    CacheWF src {
      docId := docId
      prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
      iriBudget := budget
    } :=
  ⟨prefixIndexWF_ofList_reverse defaultPrefixes,
   iriPoolWF_empty,
   slicePoolWF_empty src _,
   slicePoolWF_empty src _⟩

theorem cacheWF_chunkInit (src : String) (docId : String) (prefixes : PrefixMap)
    (prefixIndex : Std.HashMap String IRI) (budget lo : Nat)
    (hidx : PrefixIndexWF prefixes prefixIndex) :
    CacheWF src {
      pos := lo
      prefixes := prefixes
      prefixIndex := prefixIndex
      iriBudget := budget
      docId := docId
    } :=
  ⟨hidx, iriPoolWF_empty, slicePoolWF_empty src _, slicePoolWF_empty src _⟩

theorem cacheWF_withPosPeeked {src : String} {st : ParseState}
    (hwf : CacheWF src st) (pos' : Nat) (peeked' : Option TokSlice) :
    CacheWF src { st with pos := pos', peeked := peeked' } :=
  ⟨hwf.prefixIdx, hwf.iriPool, hwf.iriSlice, hwf.expandedSlice⟩

/-- `internSlice` on a well-formed `.iri` token always returns `rawExtract src tok.start tok.stop`
    and preserves `CacheWF` and all non-cache fields of `ParseState`. -/
theorem internSlice_equiv {src : String} {len : Nat} {st : ParseState} {tok : TokSlice}
    (hwf : CacheWF src st) (htwf : TokSliceWF src len tok) (hk : tok.kind = .iri) :
    ∃ st', internSlice tok src len st = .ok (rawExtract src tok.start tok.stop, st') ∧
      CacheWF src st' ∧
      st'.pos = st.pos ∧ st'.peeked = st.peeked ∧ st'.prefixes = st.prefixes ∧
      st'.prefixIndex = st.prefixIndex ∧ st'.expanded = st.expanded ∧
      st'.iriBudget = st.iriBudget ∧ st'.docId = st.docId := by
  obtain ⟨mid, hat⟩ := htwf.slice_at (Or.inl hk)
  unfold internSlice
  by_cases hcond : (decide (len < 4294967296) && decide (tok.stop > 0)) = true
  · rw [ite_eq_left hcond]
    cases hget : st.iriSlicePool.get? src tok.start tok.stop with
    | some interned =>
      have heq := slicePool_get?_sound hwf.iriSlice hat hget
      injection heq with heq; subst heq
      exact ⟨st, rfl, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      dsimp only
      cases hp : st.iriPool.get? (rawExtract src tok.start tok.stop) with
      | some interned =>
        have heq := hwf.iriPool _ _ hp; subst heq
        refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨hwf.prefixIdx, hwf.iriPool,
               slicePool_insertNew_wf hwf.iriSlice hat rfl, hwf.expandedSlice⟩
      | none =>
        refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨hwf.prefixIdx, iriPoolWF_insert_self hwf.iriPool _,
               slicePool_insertNew_wf hwf.iriSlice hat rfl, hwf.expandedSlice⟩
  · rw [ite_eq_right (fun hc => False.elim (hcond hc))]
    dsimp only
    cases hp : st.iriPool.get? (rawExtract src tok.start tok.stop) with
    | some interned =>
      have heq := hwf.iriPool _ _ hp; subst heq
      exact ⟨st, rfl, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hwf.prefixIdx, iriPoolWF_insert_self hwf.iriPool _,
             hwf.iriSlice, hwf.expandedSlice⟩

/-- Relation connecting the prefix/expansion/budget state of `FunctionalSyntaxFast.ParseState`
    and `FunctionalSyntax.ExpandState`. -/
structure ExpandStateRel (stF : ParseState) (stR : ExpandState) : Prop where
  prefixes_eq : stF.prefixes = stR.prefixes
  prefixIdxR : PrefixIndexWF stR.prefixes stR.prefixIndex
  expanded_eq : ∀ k, stF.expanded.get? k = stR.expanded.get? k
  budget_eq : stR.iriBudget = some stF.iriBudget

theorem expandStateRel_init (docId : String) (budget : Nat) :
    ExpandStateRel
      { docId := docId
        prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
        iriBudget := budget }
      (ExpandState.ofPrefixes defaultPrefixes (some budget)) :=
  ⟨rfl, prefixIndexWF_ofList_reverse defaultPrefixes, fun _ => rfl, rfl⟩

theorem expandStateRel_withPosPeeked {stF : ParseState} {stR : ExpandState}
    (hrel : ExpandStateRel stF stR) (pos' : Nat) (peeked' : Option TokSlice) :
    ExpandStateRel { stF with pos := pos', peeked := peeked' } stR :=
  ⟨hrel.prefixes_eq, hrel.prefixIdxR, hrel.expanded_eq, hrel.budget_eq⟩

/-- `addPrefix` preserves `CacheWF` and `ExpandStateRel` across prefix redeclarations
    (Extension E1), shadowing any prior binding and clearing both `expanded` and
    `expandedSlice`. -/
theorem addPrefix_equiv {src : String} {len : Nat} {stF : ParseState} {stR : ExpandState}
    (hwf : CacheWF src stF) (hrel : ExpandStateRel stF stR) (pfx : String) (iri : IRI) :
    ∃ stF', addPrefix pfx iri src len stF = .ok ((), stF') ∧
      CacheWF src stF' ∧
      ExpandStateRel stF' (stR.addPrefix pfx iri) ∧
      stF'.pos = stF.pos ∧ stF'.peeked = stF.peeked ∧ stF'.docId = stF.docId := by
  refine ⟨_, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · exact ⟨prefixIndexWF_insert hwf.prefixIdx pfx iri,
           hwf.iriPool, hwf.iriSlice, slicePoolWF_empty src _⟩
  · refine ⟨by simp [ExpandState.addPrefix, hrel.prefixes_eq],
            prefixIndexWF_insert hrel.prefixIdxR pfx iri,
            fun k => by simp [ExpandState.addPrefix],
            hrel.budget_eq⟩

private theorem expandIRITok_key_eq {src : String} {len : Nat} {tok : TokSlice}
    (htwf : TokSliceWF src len tok) {pfx loc : String}
    (hkind : (tok.kind = .abbrevIRI ∧ tokToRef src tok = .abbrevIRI pfx loc) ∨
             (tok.kind = .prefixName ∧ tokToRef src tok = .prefixName pfx ∧ loc = "")) :
    rawExtract src tok.start tok.stop = pfx ++ ":" ++ loc ∧
    splitPrefixFast (rawExtract src tok.start tok.stop) = some (pfx, loc) ∧
    (∃ mid, AtSlice src tok.start tok.stop mid) := by
  rcases hkind with ⟨hk, href⟩ | ⟨hk, href, rfl⟩
  · obtain ⟨pfx', loc', href', hraw, hsp⟩ := htwf.abbrevIRI_eq hk
    rw [href] at href'
    injection href' with h1 h2; subst h1; subst h2
    exact ⟨hraw, hsp, htwf.slice_at (Or.inr (Or.inl hk))⟩
  · obtain ⟨pfx', href', hraw, _, hsp⟩ := htwf.prefixName_eq hk
    rw [href] at href'
    injection href' with h1; subst h1
    exact ⟨by simpa using hraw, hsp, htwf.slice_at (Or.inr (Or.inr hk))⟩

private theorem hashMap_insert_eq_of_eq {m1 m2 : Std.HashMap String IRI}
    (heq : ∀ k, m1.get? k = m2.get? k) (key val : String) :
    ∀ k, (m1.insert key val).get? k = (m2.insert key val).get? k := by
  intro k
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  by_cases h : (key == k) = true
  · simp [h]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
    rw [← Std.HashMap.get?_eq_getElem?, ← Std.HashMap.get?_eq_getElem?]
    exact heq k

private theorem hashMap_get?_insert_of_none {m : Std.HashMap String IRI} {key val : String}
    (hnone : m.get? key = none) :
    ∀ k v, m.get? k = some v → (m.insert key val).get? k = some v := by
  intro k v hk
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
  by_cases h : (key == k) = true
  · have heq : key = k := beq_iff_eq.mp h
    subst heq; rw [hnone] at hk; cases hk
  · rw [ite_eq_right (fun hc => False.elim (h hc)), ← Std.HashMap.get?_eq_getElem?]
    exact hk

private theorem hashMap_get?_insert_self (m : Std.HashMap String IRI) (key val : String) :
    (m.insert key val).get? key = some val := by
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true]
  rfl

/-- `expandIRITok` on a well-formed `.abbrevIRI` or `.prefixName` token matches
    `FunctionalSyntax.expandIRI` identically: same expanded IRI, same `expanded` cache,
    same `iriBudget` accounting, and exact agreement on `iriExpansionError`. -/
theorem expandIRITok_equiv {src : String} {len : Nat} {stF : ParseState} {stR : ExpandState}
    {tok : TokSlice} {pfx loc : String}
    (hwf : CacheWF src stF) (hrel : ExpandStateRel stF stR) (htwf : TokSliceWF src len tok)
    (hkind : (tok.kind = .abbrevIRI ∧ tokToRef src tok = .abbrevIRI pfx loc) ∨
             (tok.kind = .prefixName ∧ tokToRef src tok = .prefixName pfx ∧ loc = "")) :
    (∀ iri stR', expandIRI pfx loc stR = .ok (iri, stR') →
      ∃ stF', expandIRITok tok src len stF = .ok (iri, stF') ∧
        CacheWF src stF' ∧ ExpandStateRel stF' stR' ∧
        stF'.pos = stF.pos ∧ stF'.peeked = stF.peeked ∧ stF'.docId = stF.docId) ∧
    (∀ eR, expandIRI pfx loc stR = .error eR →
      ∃ eF, expandIRITok tok src len stF = .error eF ∧
        (eR = iriExpansionError ↔ eF = iriExpansionError)) := by
  obtain ⟨hkey, hsplit, mid, hat⟩ := expandIRITok_key_eq htwf hkind
  have hlookupF : (stF.prefixIndex.get? pfx <|> stF.prefixes.lookup pfx) =
      stR.prefixes.lookup pfx := by
    rw [prefixIndexWF_orElse_eq hwf.prefixIdx, hrel.prefixes_eq]
  have hlookupR : stR.lookupPrefix pfx = stR.prefixes.lookup pfx :=
    prefixIndexWF_orElse_eq hrel.prefixIdxR pfx
  have hcore :
      (∀ iri stR', expandIRI pfx loc stR = .ok (iri, stR') →
        ∃ stF', expandIRITok tok src len stF = .ok (iri, stF') ∧
          CacheWF src stF' ∧ ExpandStateRel stF' stR' ∧
          stF'.pos = stF.pos ∧ stF'.peeked = stF.peeked ∧ stF'.docId = stF.docId) ∧
      (∀ eR, expandIRI pfx loc stR = .error eR →
        ∃ eF, expandIRITok tok src len stF = .error eF ∧
          (eR = iriExpansionError ↔ eF = iriExpansionError)) := by
    unfold expandIRITok expandIRI
    dsimp only
    rw [← hkey, hsplit]
    dsimp only
    rw [hlookupF, hlookupR, hrel.budget_eq]
    by_cases hcond : (decide (len < 4294967296) && decide (tok.stop > 0)) = true
    · rw [ite_eq_left hcond]
      cases hsg : stF.expandedSlice.get? src tok.start tok.stop with
      | some iri =>
        have hexpF : stF.expanded.get? (rawExtract src tok.start tok.stop) = some iri :=
          slicePool_get?_sound hwf.expandedSlice hat hsg
        have hexpR : stR.expanded.get? (rawExtract src tok.start tok.stop) = some iri := by
          rw [← hrel.expanded_eq]; exact hexpF
        rw [hexpR]
        refine ⟨fun iri' stR' h => ?_, fun eR h => by cases h⟩
        injection h with h'; injection h' with h1 h2; subst h1; subst h2
        exact ⟨stF, rfl, hwf, hrel, rfl, rfl, rfl⟩
      | none =>
        dsimp only
        rw [← hrel.expanded_eq]
        cases hexp : stF.expanded.get? (rawExtract src tok.start tok.stop) with
        | some iri =>
          refine ⟨fun iri' stR' h => ?_, fun eR h => (by cases h)⟩
          injection h with h'; injection h' with h1 h2; subst h1; subst h2
          refine ⟨_, rfl, ?_, ⟨hrel.prefixes_eq, hrel.prefixIdxR, hrel.expanded_eq, hrel.budget_eq⟩,
                  rfl, rfl, rfl⟩
          exact ⟨hwf.prefixIdx, hwf.iriPool, hwf.iriSlice,
                 slicePool_insertNew_wf hwf.expandedSlice hat hexp⟩
        | none =>
          cases hlu : stR.prefixes.lookup pfx with
          | none =>
            refine ⟨fun _ _ h => (by cases h), fun eR h => ?_⟩
            injection h with he; subst he
            exact ⟨_, rfl, Iff.rfl⟩
          | some base =>
            dsimp only
            by_cases hbud : (base ++ loc).utf8ByteSize > stF.iriBudget
            · rw [ite_eq_left hbud, ite_eq_left hbud]
              refine ⟨fun _ _ h => (by cases h), fun eR h => ?_⟩
              injection h with he; subst he
              exact ⟨iriExpansionError, rfl, Iff.rfl⟩
            · rw [ite_eq_right hbud, ite_eq_right hbud]
              refine ⟨fun iri' stR' h => ?_, fun eR h => (by cases h)⟩
              injection h with h'; injection h' with h1 h2; subst h1; subst h2
              cases hp : stF.iriPool.get? (base ++ loc) with
              | some interned =>
                have heq := hwf.iriPool _ _ hp; subst heq
                have hexpSlice' : SlicePoolWF src
                    (stF.expandedSlice.insertNew src tok.start tok.stop (base ++ loc))
                    (fun s => (stF.expanded.insert (rawExtract src tok.start tok.stop)
                      (base ++ loc)).get? s) :=
                  slicePool_insertNew_wf
                    (slicePoolWF_mono hwf.expandedSlice (hashMap_get?_insert_of_none hexp))
                    hat (hashMap_get?_insert_self _ _ _)
                refine ⟨_, rfl, ⟨hwf.prefixIdx, hwf.iriPool, hwf.iriSlice, hexpSlice'⟩,
                        ⟨hrel.prefixes_eq, hrel.prefixIdxR,
                         hashMap_insert_eq_of_eq hrel.expanded_eq _ _, rfl⟩,
                        rfl, rfl, rfl⟩
              | none =>
                have hexpSlice' : SlicePoolWF src
                    (stF.expandedSlice.insertNew src tok.start tok.stop (base ++ loc))
                    (fun s => (stF.expanded.insert (rawExtract src tok.start tok.stop)
                      (base ++ loc)).get? s) :=
                  slicePool_insertNew_wf
                    (slicePoolWF_mono hwf.expandedSlice (hashMap_get?_insert_of_none hexp))
                    hat (hashMap_get?_insert_self _ _ _)
                refine ⟨_, rfl,
                        ⟨hwf.prefixIdx, iriPoolWF_insert_self hwf.iriPool _,
                         hwf.iriSlice, hexpSlice'⟩,
                        ⟨hrel.prefixes_eq, hrel.prefixIdxR,
                         hashMap_insert_eq_of_eq hrel.expanded_eq _ _, rfl⟩,
                        rfl, rfl, rfl⟩
    · rw [ite_eq_right (fun hc => False.elim (hcond hc))]
      dsimp only
      rw [← hrel.expanded_eq]
      cases hexp : stF.expanded.get? (rawExtract src tok.start tok.stop) with
      | some iri =>
        refine ⟨fun iri' stR' h => ?_, fun eR h => (by cases h)⟩
        injection h with h'; injection h' with h1 h2; subst h1; subst h2
        exact ⟨stF, rfl, hwf, hrel, rfl, rfl, rfl⟩
      | none =>
        cases hlu : stR.prefixes.lookup pfx with
        | none =>
          refine ⟨fun _ _ h => (by cases h), fun eR h => ?_⟩
          injection h with he; subst he
          exact ⟨_, rfl, Iff.rfl⟩
        | some base =>
          dsimp only
          by_cases hbud : (base ++ loc).utf8ByteSize > stF.iriBudget
          · rw [ite_eq_left hbud, ite_eq_left hbud]
            refine ⟨fun _ _ h => (by cases h), fun eR h => ?_⟩
            injection h with he; subst he
            exact ⟨iriExpansionError, rfl, Iff.rfl⟩
          · rw [ite_eq_right hbud, ite_eq_right hbud]
            refine ⟨fun iri' stR' h => ?_, fun eR h => (by cases h)⟩
            injection h with h'; injection h' with h1 h2; subst h1; subst h2
            cases hp : stF.iriPool.get? (base ++ loc) with
            | some interned =>
              have heq := hwf.iriPool _ _ hp; subst heq
              have hexpSlice' : SlicePoolWF src stF.expandedSlice
                  (fun s => (stF.expanded.insert (rawExtract src tok.start tok.stop)
                    (base ++ loc)).get? s) :=
                slicePoolWF_mono hwf.expandedSlice (hashMap_get?_insert_of_none hexp)
              refine ⟨_, rfl, ⟨hwf.prefixIdx, hwf.iriPool, hwf.iriSlice, hexpSlice'⟩,
                      ⟨hrel.prefixes_eq, hrel.prefixIdxR,
                       hashMap_insert_eq_of_eq hrel.expanded_eq _ _, rfl⟩,
                      rfl, rfl, rfl⟩
            | none =>
              have hexpSlice' : SlicePoolWF src stF.expandedSlice
                  (fun s => (stF.expanded.insert (rawExtract src tok.start tok.stop)
                    (base ++ loc)).get? s) :=
                slicePoolWF_mono hwf.expandedSlice (hashMap_get?_insert_of_none hexp)
              refine ⟨_, rfl,
                      ⟨hwf.prefixIdx, iriPoolWF_insert_self hwf.iriPool _,
                       hwf.iriSlice, hexpSlice'⟩,
                      ⟨hrel.prefixes_eq, hrel.prefixIdxR,
                       hashMap_insert_eq_of_eq hrel.expanded_eq _ _, rfl⟩,
                      rfl, rfl, rfl⟩
  exact hcore

end Sabrina.OWL2.FunctionalSyntaxFast.Proofs
