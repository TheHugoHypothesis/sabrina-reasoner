import Sabrina.Services.Explain.FreeDataDecision
import Proofs.Calculi.Tableau.SROIQD.Model
import Proofs.Calculi.Tableau.SROIQD.Search.Propose
import Proofs.Calculi.Tableau.SROIQD.Termination.BuiltInDataProps
import Proofs.Calculi.Tableau.SROIQD.Termination.RealDecision
import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQDecidable
import Proofs.Calculi.Tableau.SROIQD.Termination.UniversalRoleRestrictions
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Coverage
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Strings
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition

/-! Proofs about `Sabrina.OWL2.Justification.FreeDataDecision`. -/

set_option autoImplicit false

namespace Sabrina.OWL2.Justification.FreeDataDecision

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.ALC (OrientedRole converse)
open Sabrina.RoleChains (findRank Rank)

/-! ## 1. Basic list, naming, and prefix-disjointness helpers -/

private theorem allDistinct_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ xs : List α, allDistinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnm : x ∉ xs := fun hm => by
      have := List.contains_iff_mem.mpr hm
      rw [h.1] at this; cases this
    exact List.nodup_cons.mpr ⟨hnm, allDistinct_nodup xs h.2⟩

private theorem mem_pairsOf {α : Type} {xs : List α} {a b : α}
    (hnd : xs.Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    (a, b) ∈ pairsOf xs ∨ (b, a) ∈ pairsOf xs := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · left; exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb', rfl⟩)
    · right; exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha', rfl⟩)
    · rcases ih hnd.2 ha' hb' with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr (List.mem_append_right _ h)

private theorem pairsOf_mem {α : Type} {xs : List α} {p : α × α}
    (h : p ∈ pairsOf xs) : p.1 ∈ xs ∧ p.2 ∈ xs ∧ (xs.Nodup → p.1 ≠ p.2) := by
  induction xs with
  | nil => simp [pairsOf] at h
  | cons x rest ih =>
    simp only [pairsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩ | hr
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb,
        fun hnd he => by change x = b at he; subst he; exact (List.nodup_cons.mp hnd).1 hb⟩
    · obtain ⟨h1, h2, h3⟩ := ih hr
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2,
        fun hnd => h3 (List.nodup_cons.mp hnd).2⟩

private theorem disjList_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) :
    ∀ cs : List Concept, holds i x (disjList cs) ↔ ∃ c ∈ cs, holds i x c
  | [] => by simp [disjList, holds]
  | [c] => by simp [disjList]
  | c :: d :: rest => by
    simp only [disjList, holds, disjList_holds_iff i x (d :: rest)]
    constructor
    · rintro (h | ⟨e, he, hh⟩)
      · exact ⟨c, List.mem_cons_self .., h⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, hh⟩
    · rintro ⟨e, he, hh⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact .inl hh
      · exact .inr ⟨e, he', hh⟩

private theorem conjList_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) :
    ∀ cs : List Concept, holds i x (conjList cs) ↔ ∀ c ∈ cs, holds i x c
  | [] => by simp [conjList, holds]
  | [c] => by simp [conjList]
  | c :: d :: rest => by
    simp only [conjList, holds, conjList_holds_iff i x (d :: rest)]
    constructor
    · rintro ⟨hc, hrest⟩ e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hc
      · exact hrest e he'
    · intro hall
      exact ⟨hall c (List.mem_cons_self ..), fun e he => hall e (List.mem_cons_of_mem _ he)⟩

private theorem idxOfList_lt {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, x ∈ xs → idxOfList xs x < xs.length
  | [], _, h => by cases h
  | a :: rest, x, h => by
    unfold idxOfList
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, ↓reduceIte, List.length_cons]
      have hx : x ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hax)
      exact Nat.succ_lt_succ (idxOfList_lt hx)

private theorem getElem_idxOfList {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α} (h : x ∈ xs), xs[idxOfList xs x]'(idxOfList_lt h) = x
  | [], _, h => by cases h
  | a :: rest, x, h => by
    by_cases hax : a = x
    · subst hax; simp [idxOfList]
    · have hx : x ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hax)
      simp only [idxOfList, hax, ↓reduceIte, List.getElem_cons_succ]
      exact getElem_idxOfList hx

private theorem isPrefixOf_append_self {α : Type} [BEq α] [LawfulBEq α] (p s : List α) :
    p.isPrefixOf (p ++ s) = true := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [List.isPrefixOf, ih]

private theorem str_prefix_append (p s : String) : p.toList.isPrefixOf (p ++ s).toList = true := by
  rw [String.toList_append]; exact isPrefixOf_append_self _ _

private theorem iriAvoidsReify_ne (s suffix : String) (h : iriAvoidsReify s = true) :
    s ≠ reifyPrefix ++ suffix := by
  intro he; subst he
  simp only [iriAvoidsReify, Bool.not_eq_true'] at h
  rw [str_prefix_append reifyPrefix suffix] at h; cases h

private theorem reify_ne_fixed (s fixed : String)
    (hf : reifyPrefix.toList.isPrefixOf fixed.toList = false) : reifyPrefix ++ s ≠ fixed := by
  intro h
  have h1 := str_prefix_append reifyPrefix s
  rw [h, hf] at h1; cases h1

private theorem reify_ne_thing (s : String) : reifyPrefix ++ s ≠ thing :=
  reify_ne_fixed s thing (by decide)

private theorem reify_ne_nothing (s : String) : reifyPrefix ++ s ≠ nothing :=
  reify_ne_fixed s nothing (by decide)

private theorem reify_ne_topObj (s : String) : reifyPrefix ++ s ≠ topObjectProperty :=
  reify_ne_fixed s topObjectProperty (by decide)

private theorem reify_ne_botObj (s : String) : reifyPrefix ++ s ≠ bottomObjectProperty :=
  reify_ne_fixed s bottomObjectProperty (by decide)

private theorem prefix_ne_of_tag (t1 t2 s1 s2 : String)
    (h1 : (reifyPrefix ++ t1).toList.isPrefixOf (reifyPrefix ++ t2).toList = false)
    (hlen : (reifyPrefix ++ t1).toList.length ≤ (reifyPrefix ++ t2).toList.length) :
    (reifyPrefix ++ t1) ++ s1 ≠ (reifyPrefix ++ t2) ++ s2 := by
  intro h
  let p1 := reifyPrefix ++ t1
  let p2 := reifyPrefix ++ t2
  have htake := congrArg (fun x : String => x.toList.take p1.toList.length) h
  have hL : (p1 ++ s1).toList.take p1.toList.length = p1.toList := by
    rw [String.toList_append (s := p1) (t := s1)]; exact List.take_left
  have hR : (p2 ++ s2).toList.take p1.toList.length = p2.toList.take p1.toList.length := by
    rw [String.toList_append (s := p2) (t := s2)]; exact List.take_append_of_le_length hlen
  rw [hL, hR] at htake
  have hpre : p1.toList <+: p2.toList :=
    ⟨p2.toList.drop p1.toList.length, by
      calc p1.toList ++ p2.toList.drop p1.toList.length
          = p2.toList.take p1.toList.length ++ p2.toList.drop p1.toList.length :=
            congrArg (· ++ p2.toList.drop p1.toList.length) htake
        _ = p2.toList := List.take_append_drop _ _⟩
  have hp : p1.toList.isPrefixOf p2.toList = true := by
    obtain ⟨tail, ht⟩ := hpre
    rw [← ht]; exact isPrefixOf_append_self _ _
  rw [hp] at h1; cases h1

private theorem objCls_ne_dataCls : objCls ≠ dataCls := by decide

private theorem objCls_ne_dtCls (t : IRI) : objCls ≠ dtCls t := by
  intro h
  have h1 := str_prefix_append (reifyPrefix ++ "dt:") t
  have h2 : (reifyPrefix ++ "dt:") ++ t = objCls := by simpa [dtCls, String.append_assoc] using h.symm
  rw [h2] at h1; revert h1; decide

private theorem dataCls_ne_dtCls (t : IRI) : dataCls ≠ dtCls t := by
  intro h
  have h1 := str_prefix_append (reifyPrefix ++ "dt:") t
  have h2 : (reifyPrefix ++ "dt:") ++ t = dataCls := by simpa [dtCls, String.append_assoc] using h.symm
  rw [h2] at h1; revert h1; decide

private theorem objCls_ne_cellCls (idx : Nat) : objCls ≠ cellCls idx := by
  intro h
  have h1 := str_prefix_append (reifyPrefix ++ "cell:") (toString idx)
  have h2 : (reifyPrefix ++ "cell:") ++ toString idx = objCls := by
    simpa [cellCls, String.append_assoc] using h.symm
  rw [h2] at h1; revert h1; decide

private theorem dataCls_ne_cellCls (idx : Nat) : dataCls ≠ cellCls idx := by
  intro h
  have h1 := str_prefix_append (reifyPrefix ++ "cell:") (toString idx)
  have h2 : (reifyPrefix ++ "cell:") ++ toString idx = dataCls := by
    simpa [cellCls, String.append_assoc] using h.symm
  rw [h2] at h1; revert h1; decide

private theorem dtCls_ne_cellCls (t : IRI) (idx : Nat) : dtCls t ≠ cellCls idx := by
  simpa [dtCls, cellCls, String.append_assoc] using
    prefix_ne_of_tag "dt:" "cell:" t (toString idx) (by decide) (by decide)

private theorem valInd_ne_objWit (k : Nat) : valInd k ≠ objWit := by
  intro h
  have h1 := str_prefix_append (reifyPrefix ++ "val:") (toString k)
  have h2 : (reifyPrefix ++ "val:") ++ toString k = objWit := by
    simpa [valInd, String.append_assoc] using h
  rw [h2] at h1; revert h1; decide

private theorem avoids_no_subtag (s tag : String) (h : iriAvoidsReify s = true) :
    (reifyPrefix ++ tag).toList.isPrefixOf s.toList = false := by
  simp only [iriAvoidsReify, Bool.not_eq_true'] at h
  cases hp : (reifyPrefix ++ tag).toList.isPrefixOf s.toList with
  | false => rfl
  | true =>
    exfalso
    have hpre : reifyPrefix.toList <+: s.toList :=
      List.IsPrefix.trans ⟨tag.toList, by rw [String.toList_append]⟩
        (List.isPrefixOf_iff_prefix.mp hp)
    obtain ⟨tail, ht⟩ := hpre
    rw [← ht, isPrefixOf_append_self] at h; cases h

private theorem drop_prefix_str (p s : String) :
    String.ofList ((p ++ s).toList.drop p.toList.length) = s := by
  rw [String.toList_append, List.drop_left]; exact String.ofList_toList

/-! ## 2. Countable encoding of `BlockedForest.Path` -/

private def encodeNatList (base : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x + 1) + base * encodeNatList base xs

private theorem encodeNatList_inj {base : Nat} (hb : 1 < base) :
    ∀ {xs ys : List Nat}, (∀ x ∈ xs, x + 1 < base) → (∀ y ∈ ys, y + 1 < base) →
      encodeNatList base xs = encodeNatList base ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by simp only [encodeNatList] at h; omega
  | x :: xs, [], _, _, h => by simp only [encodeNatList] at h; omega
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [encodeNatList] at h
    have hx0 : x + 1 < base := hx x (List.mem_cons_self ..)
    have hy0 : y + 1 < base := hy y (List.mem_cons_self ..)
    have hmod : (x + 1 + base * encodeNatList base xs) % base =
        (y + 1 + base * encodeNatList base ys) % base := congrArg (· % base) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] at hmod
    have hxy : x = y := by omega
    subst hxy
    have hmul : base * encodeNatList base xs = base * encodeNatList base ys := by omega
    have hrest : encodeNatList base xs = encodeNatList base ys :=
      Nat.eq_of_mul_eq_mul_left (by omega) hmul
    rw [encodeNatList_inj hb (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      (fun a ha => hy a (List.mem_cons_of_mem _ ha)) hrest]

private theorem blockedForest_path_countable (b : BlockedForest) :
    ∃ code : b.Path → Nat, Function.Injective code := by
  let base := b.size + 2
  refine ⟨fun p => encodeNatList base (p.start.val :: p.steps.map Fin.val), fun p1 p2 h => ?_⟩
  have hlt : ∀ p : b.Path, ∀ n ∈ p.start.val :: p.steps.map Fin.val, n + 1 < base := by
    intro p n hn
    rcases List.mem_cons.mp hn with rfl | hn'
    · have := p.start.isLt; omega
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hn'
      have := v.isLt; omega
  have heq := encodeNatList_inj (by omega : 1 < base) (hlt p1) (hlt p2) h
  obtain ⟨hstart, hsteps⟩ := List.cons.inj heq
  have hs : p1.start = p2.start := Fin.ext hstart
  have hst : p1.steps = p2.steps := by
    have : ∀ (l1 l2 : List b.Node), l1.map Fin.val = l2.map Fin.val → l1 = l2 := by
      intro l1 l2
      induction l1 generalizing l2 with
      | nil => cases l2 <;> simp
      | cons a as ih =>
        cases l2 with
        | nil => simp
        | cons b' bs =>
          intro hm; simp only [List.map_cons, List.cons.injEq] at hm
          rw [Fin.ext hm.1, ih bs hm.2]
    exact this _ _ hsteps
  cases p1; cases p2; cases hs; cases hst; rfl

/-! ## 3. Soundness of `InfWitness` -/

private theorem replicate_str_length (n : Nat) (c : Char) :
    (String.ofList (List.replicate n c)).length = n := by
  simp [String.length_ofList, List.length_replicate]

private theorem rat_ofInt_le_ofInt {a b : Int} : Rat.ofInt a ≤ Rat.ofInt b ↔ a ≤ b := by
  rw [Rat.le_iff]
  simp only [Rat.ofInt_num, Rat.ofInt_den, Int.ofNat_one, Int.mul_one]

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hc => Rat.not_le.mpr h1 (Rat.le_trans h2 hc)

private theorem mkRat_half_den (z : Int) : (mkRat (2 * z + 1) 2).den = 2 ∧
    (mkRat (2 * z + 1) 2).num = 2 * z + 1 := by
  have hgcd : Nat.gcd (2 * z + 1).natAbs 2 = 1 := by
    have hd := Nat.gcd_dvd_right (2 * z + 1).natAbs 2
    have hd1 := Nat.gcd_dvd_left (2 * z + 1).natAbs 2
    have hle : Nat.gcd (2 * z + 1).natAbs 2 ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.gcd (2 * z + 1).natAbs 2 := Nat.gcd_pos_of_pos_right _ (by decide)
    have hne2 : Nat.gcd (2 * z + 1).natAbs 2 ≠ 2 := by
      intro h2; rw [h2] at hd1; obtain ⟨k, hk⟩ := hd1; omega
    omega
  have hmk : mkRat (2 * z + 1) 2 = Rat.normalize (2 * z + 1) 2 (by decide) := rfl
  simp only [hmk, Rat.normalize, hgcd, Nat.div_one, Int.ediv_one]
  exact ⟨rfl, rfl⟩

private theorem mkRat_third_den (z : Int) : (mkRat (3 * z + 1) 3).den = 3 ∧
    (mkRat (3 * z + 1) 3).num = 3 * z + 1 := by
  have hgcd : Nat.gcd (3 * z + 1).natAbs 3 = 1 := by
    have hd := Nat.gcd_dvd_right (3 * z + 1).natAbs 3
    have hd1 := Nat.gcd_dvd_left (3 * z + 1).natAbs 3
    have hle : Nat.gcd (3 * z + 1).natAbs 3 ≤ 3 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.gcd (3 * z + 1).natAbs 3 := Nat.gcd_pos_of_pos_right _ (by decide)
    have hne3 : Nat.gcd (3 * z + 1).natAbs 3 ≠ 3 := by
      intro h3; rw [h3] at hd1; obtain ⟨k, hk⟩ := hd1; omega
    have hne2 : Nat.gcd (3 * z + 1).natAbs 3 ≠ 2 := by
      intro h2; rw [h2] at hd; obtain ⟨k, hk⟩ := hd; omega
    omega
  have hmk : mkRat (3 * z + 1) 3 = Rat.normalize (3 * z + 1) 3 (by decide) := rfl
  simp only [hmk, Rat.normalize, hgcd, Nat.div_one, Int.ediv_one]
  exact ⟨rfl, rfl⟩

private theorem mkRat_half_le (s : Int) (k : Nat) :
    mkRat (2 * s + 1) 2 ≤ mkRat (2 * (s + (k : Int)) + 1) 2 := by
  rw [Rat.le_iff, (mkRat_half_den _).1, (mkRat_half_den _).2,
    (mkRat_half_den _).1, (mkRat_half_den _).2]
  omega

private theorem mkRat_third_le (s : Int) (k : Nat) :
    mkRat (3 * s + 1) 3 ≤ mkRat (3 * (s + (k : Int)) + 1) 3 := by
  rw [Rat.le_iff, (mkRat_third_den _).1, (mkRat_third_den _).2,
    (mkRat_third_den _).1, (mkRat_third_den _).2]
  omega

private theorem infValue_inj (w : InfWitness) : Function.Injective (infValue w) := by
  intro a b h
  cases w with
  | extra =>
    have h1 := congrArg Rat.num (Value.irrational.inj h)
    simp only [Rat.ofInt_num] at h1; exact Nat.succ.inj (Int.ofNat.inj h1)
  | intAbove s =>
    have h1 := congrArg Rat.num (Value.number.inj h)
    simp only [Value.integer, Rat.ofInt_num] at h1; omega
  | intBelow s =>
    have h1 := congrArg Rat.num (Value.number.inj h)
    simp only [Value.integer, Rat.ofInt_num] at h1; omega
  | decAbove s =>
    have h1 := congrArg Rat.num (Value.number.inj h)
    rw [(mkRat_half_den _).2, (mkRat_half_den _).2] at h1; omega
  | ratAbove s =>
    have h1 := congrArg Rat.num (Value.number.inj h)
    rw [(mkRat_third_den _).2, (mkRat_third_den _).2] at h1; omega
  | strAbove s =>
    have h1 := congrArg String.length (Value.plainLiteral.inj h).1
    rw [replicate_str_length, replicate_str_length] at h1; omega
  | plainLang len m =>
    have h1 := congrArg String.length (Value.plainLiteral.inj h).2
    rw [replicate_str_length, replicate_str_length] at h1; omega
  | uriAbove s =>
    have h1 := congrArg String.length (Value.anyURI.inj h)
    rw [replicate_str_length, replicate_str_length] at h1; omega
  | xmlAbove s =>
    have h1 := congrArg String.length (Value.xmlLiteral.inj h)
    rw [replicate_str_length, replicate_str_length] at h1; omega
  | hexAbove s =>
    have h1 := congrArg List.length (Value.hexBinary.inj h)
    simp only [List.length_replicate] at h1; omega
  | b64Above s =>
    have h1 := congrArg List.length (Value.base64Binary.inj h)
    simp only [List.length_replicate] at h1; omega
  | dateAbove s hasTz =>
    have h1 := congrArg (fun dt => dt.epochSeconds.num) (Value.dateTime.inj h)
    simp only [Rat.ofInt_num] at h1; omega

private theorem valAvoidsInf_sound {w : InfWitness} {v : Value} (h : valAvoidsInf w v = true)
    (k : Nat) : infValue w k ≠ v := by
  intro he; subst he
  cases w with
  | extra => simp [valAvoidsInf, infValue, Value.isIrrationalWitness] at h
  | intAbove s =>
    simp only [valAvoidsInf, infValue, Value.integer, Rat.ofInt_den, Rat.ofInt_num,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at h
    exact absurd (by omega : s ≤ s + (k : Int)) (of_decide_eq_false h)
  | intBelow s =>
    simp only [valAvoidsInf, infValue, Value.integer, Rat.ofInt_den, Rat.ofInt_num,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at h
    exact absurd (by omega : s - (k : Int) ≤ s) (of_decide_eq_false h)
  | decAbove s =>
    simp only [valAvoidsInf, infValue, (mkRat_half_den _).1, (mkRat_half_den _).2,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | ratAbove s =>
    simp only [valAvoidsInf, infValue, (mkRat_third_den _).1, (mkRat_third_den _).2,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | strAbove s =>
    simp only [valAvoidsInf, infValue, Value.string, replicate_str_length,
      beq_self_eq_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | plainLang len m =>
    simp only [valAvoidsInf, infValue, replicate_str_length,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | uriAbove s =>
    simp only [valAvoidsInf, infValue, replicate_str_length,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | xmlAbove s =>
    simp only [valAvoidsInf, infValue, replicate_str_length,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | hexAbove s =>
    simp only [valAvoidsInf, infValue, List.length_replicate,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | b64Above s =>
    simp only [valAvoidsInf, infValue, List.length_replicate,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (by omega)
  | dateAbove s hasTz =>
    simp only [valAvoidsInf, infValue, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h (rat_ofInt_le_ofInt.mpr (by omega))

private theorem decValue_ofInt (z : Int) : DecimalValue (Rat.ofInt z) :=
  (checkDecimalValue_iff _).mp (by simp [checkDecimalValue, Rat.ofInt_den]; rfl)

private theorem decValue_half (z : Int) : DecimalValue (mkRat (2 * z + 1) 2) :=
  (checkDecimalValue_iff _).mp (by simp [checkDecimalValue, (mkRat_half_den z).1]; rfl)

private theorem not_decValue_third (z : Int) : ¬ DecimalValue (mkRat (3 * z + 1) 3) := fun h => by
  have h1 := (checkDecimalValue_iff _).mpr h
  simp only [checkDecimalValue, (mkRat_third_den z).1] at h1
  revert h1; decide

private theorem isNCName_replicate_a (n : Nat) (hn : 1 ≤ n) :
    isNCName (String.ofList (List.replicate n 'a')) = true := by
  unfold isNCName isName
  rw [String.toList_ofList]
  cases n with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨⟨by decide, fun c hc => by rw [List.eq_of_mem_replicate hc]; decide⟩, ?_⟩
    cases h : (('a' :: List.replicate m 'a').contains ':') with
    | false => rfl
    | true =>
      exfalso
      rcases List.mem_cons.mp (List.contains_iff_mem.mp h) with h1 | h2
      · cases h1
      · have := List.eq_of_mem_replicate h2; cases this

private theorem replicate_a_stringKinds (n : Nat) (hn : 1 ≤ n) :
    isNormalizedString (String.ofList (List.replicate n 'a')) = true ∧
    isToken (String.ofList (List.replicate n 'a')) = true ∧
    isNMTOKEN (String.ofList (List.replicate n 'a')) = true ∧
    isName (String.ofList (List.replicate n 'a')) = true ∧
    isNCName (String.ofList (List.replicate n 'a')) = true := by
  have hnc := isNCName_replicate_a n hn
  have hname := isName_of_isNCName hnc
  have hnm := isNMTOKEN_of_isName hname
  have htok := isToken_of_isNMTOKEN hnm
  have hnorm := isNormalizedString_of_isToken htok
  exact ⟨hnorm, htok, hnm, hname, hnc⟩

private theorem replicate_a_not_language {n : Nat} (hn : 9 ≤ n) :
    isLanguageTag (String.ofList (List.replicate n 'a')) = false := by
  cases h : isLanguageTag (String.ofList (List.replicate n 'a')) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨head, tail, heq, ⟨_, hle8, _⟩, _⟩ :=
      (isLanguageTag_iff (String.ofList (List.replicate n 'a'))).mp h
    rw [String.toList_ofList] at heq
    have hnoDash : ∀ c ∈ List.replicate n 'a', c ≠ '-' := fun c hc => by
      rw [List.eq_of_mem_replicate hc]; decide
    cases tail with
    | nil =>
      simp only [List.flatMap_nil, List.append_nil] at heq
      have hlen : head.length = n := by rw [← heq, List.length_replicate]
      omega
    | cons t ts =>
      simp only [List.flatMap_cons] at heq
      have hdash : '-' ∈ head ++ ('-' :: t ++ ts.flatMap ('-' :: ·)) := by simp
      rw [← heq] at hdash
      exact hnoDash '-' hdash rfl

private theorem eval_extra_atom_false {a : DataRange} (ha : isWiderExactAtom a = true)
    (hne : a ≠ .datatype literalDatatype) (i : Interpretation realDatatypeMap) (k : Nat) :
    ¬ dataHolds i (i.embedValue (.inl (.irrational (Rat.ofInt (((k + 1 : Nat) : Int)))))) a := by
  have hnoBuiltin : ∀ t, supportedDatatype t = true →
      ¬ i.datatypes t (i.embedValue (.inl (.irrational (Rat.ofInt (((k + 1 : Nat) : Int)))))) := by
    intro t hsup ht
    rw [i.datatypeAgreement t hsup] at ht
    obtain ⟨v, hv, hveq⟩ := ht
    have h1 := i.embedValue_injective hveq
    subst h1
    simp [realDatatypeMap, realValueSpace, Value.isIrrationalWitness] at hv
  cases a with
  | datatype t =>
    have hnl : t ≠ literalDatatype := fun h => hne (by rw [h])
    exact hnoBuiltin t (widerDatatype_supported ha hnl)
  | restriction t fs =>
    intro h
    exact hnoBuiltin t (widerRestriction_supported ha).1 h.1
  | oneOf ls =>
    rintro ⟨l, hl, hlv⟩
    simp only [isWiderExactAtom, base_isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom,
      Bool.or_false, List.all_eq_true] at ha
    have hdec := ha l hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hdec
    rw [i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hv)] at hlv
    have hvEq : v = .irrational (Rat.ofInt (((k + 1 : Nat) : Int))) :=
      Sum.inl.inj (i.embedValue_injective hlv)
    subst hvEq
    exact decodeLiteral_ne_irrational l _ hv
  | _ => simp [isWiderExactAtom, base_isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom] at ha

private theorem real_ordinary_dataHolds_iff {a : DataRange} (ha : isWiderExactAtom a = true)
    (i : Interpretation realDatatypeMap) (v : Value) (hord : v.isIrrationalWitness = false) :
    evalWiderAtom a v = true ↔ dataHolds i (i.embedValue (.inl v)) a :=
  evalWiderAtom_real_ordinary ha i v (fun _ _ => hord)

private theorem foldLenFacetBounds_all_facets {fs : List Facet} {acc b : NatBounds}
    (hfold : foldLenFacetBounds acc fs = some b) {v : Value} {t : IRI}
    {n : Nat}
    (hlen : ∀ f ∈ fs, ∀ q : Rat, decodeLiteral f.bound = some (.number q) →
      q.den = 1 → 0 ≤ q.num → ∀ lf, lengthFacet f.name = some lf →
      checkFacet t f.name (.number q) v = decide (lf.holdsNat q.num.toNat n)) :
    (acc.contains n ∧ (fs.all fun f => match decodeLiteral f.bound with
      | some bd => checkFacet t f.name bd v
      | none => false) = true) ↔ b.contains n := by
  induction fs generalizing acc with
  | nil => cases hfold; simp
  | cons f rest ih =>
    simp only [foldLenFacetBounds] at hfold
    cases hfb : lenFacetBounds f with
    | none => simp [hfb] at hfold
    | some fb =>
      simp only [hfb] at hfold
      have hfb_spec : ∃ q : Rat, decodeLiteral f.bound = some (.number q) ∧ q.den = 1 ∧ 0 ≤ q.num ∧
          ∃ lf, lengthFacet f.name = some lf ∧ (fb.contains n ↔ lf.holdsNat q.num.toNat n) := by
        unfold lenFacetBounds at hfb
        cases hlf : lengthFacet f.name with
        | none => simp [hlf] at hfb
        | some lf =>
          cases hbd : decodeLiteral f.bound with
          | none => simp [hlf, hbd] at hfb
          | some bd =>
            cases bd <;> simp only [hlf, hbd] at hfb
            case number q =>
              cases lf <;> simp only at hfb <;> split at hfb <;> try contradiction
              all_goals
                rename_i hq; cases hfb
                refine ⟨q, rfl, hq.1, hq.2, _, rfl, ?_⟩
                simp only [NatBounds.contains, LengthFacet.holdsNat, Option.elim, Nat.zero_le,
                  true_and, and_true]; try omega
            all_goals cases lf <;> contradiction
      obtain ⟨q, hbd, hden, hnn, lf, hlf, hfbIff⟩ := hfb_spec
      rw [← ih hfold (fun f' hf' => hlen f' (List.mem_cons_of_mem _ hf')),
        NatBounds.contains_intersect, List.all_cons, Bool.and_eq_true]
      simp only [hbd]
      rw [hlen f (List.mem_cons_self ..) q hbd hden hnn lf hlf, decide_eq_true_iff, ← hfbIff]
      exact ⟨fun ⟨ha, hf, hr⟩ => ⟨⟨ha, hf⟩, hr⟩, fun ⟨⟨ha, hf⟩, hr⟩ => ⟨ha, hf, hr⟩⟩

private theorem isWider_of_extractNumAtom {a : DataRange} {k : NumericKind} {b : WiderData.RatBounds}
    (h : extractNumAtom a = some (k, b)) : isWiderExactAtom a = true := by
  cases a with
  | datatype t =>
    simp only [extractNumAtom] at h
    have hnb : (numericBase t).isSome = true := by
      cases h' : numericBase t with
      | none => rw [h'] at h; cases h
      | some _ => rfl
    simp [isWiderExactAtom, base_isWiderExactAtom, hnb]
  | restriction t fs =>
    cases hnb : numericBase t with
    | none => simp [extractNumAtom, hnb] at h
    | some kb0 =>
      cases hfold : foldRatFacetBounds kb0.2 fs with
      | none => simp [extractNumAtom, hnb, hfold] at h
      | some b' =>
        simp only [isWiderExactAtom, base_isWiderExactAtom, hnb, Option.isSome_some, Bool.true_and,
          Bool.or_eq_true, List.all_eq_true]
        left; left; left
        intro f hf
        have hgo : ∀ (l : List Facet) (acc res : WiderData.RatBounds),
            foldRatFacetBounds acc l = some res → ∀ x ∈ l, isOrderFacet x = true := by
          intro l; induction l with
          | nil => intro _ _ _ _ hx; cases hx
          | cons x xs ih =>
            intro acc res hf' y hy
            simp only [foldRatFacetBounds] at hf'
            cases hrb : ratFacetBounds x with
            | none => simp [hrb] at hf'
            | some fb =>
              simp only [hrb] at hf'
              rcases List.mem_cons.mp hy with rfl | hy'
              · simp [isOrderFacet, hrb]
              · exact ih _ _ hf' y hy'
        exact hgo fs _ b' hfold f hf
  | _ => simp [extractNumAtom] at h

private theorem evalWiderAtom_int_eq_num {a : DataRange} {k : NumericKind} {b : WiderData.RatBounds}
    (h : extractNumAtom a = some (k, b)) (z : Int) :
    evalWiderAtom a (Value.integer z) = decide (b.toIntBounds.contains z) := by
  have hiff := extractNumAtom_iff h observationInterpretation (Value.integer z) (fun _ hc => by cases hc)
  apply Bool.eq_iff_iff.mpr
  rw [evalWiderAtom_iff (isWider_of_extractNumAtom h) observationInterpretation (Value.integer z), hiff]
  simp only [Value.integer, Value.number.injEq, exists_eq_left', decide_eq_true_eq]
  have hk : k.holds (Rat.ofInt z) := by
    cases k with
    | int => exact Rat.ofInt_den
    | dec => exact decValue_ofInt z
    | rat => trivial
  have hbi : b.contains (Rat.ofInt z) ↔ b.toIntBounds.contains z :=
    (WiderData.RatBounds.toIntBounds_iff b z).symm
  simp [hk, hbi]

private theorem evalWiderAtom_rat_eq_num {a : DataRange} {k : NumericKind} {b : WiderData.RatBounds}
    (h : extractNumAtom a = some (k, b)) (q : Rat) :
    evalWiderAtom a (.number q) = decide (k.holds q ∧ b.contains q) := by
  have hiff := extractNumAtom_iff h observationInterpretation (.number q) (fun _ hc => by cases hc)
  apply Bool.eq_iff_iff.mpr
  rw [evalWiderAtom_iff (isWider_of_extractNumAtom h) observationInterpretation (.number q), hiff]
  simp only [Value.number.injEq, exists_eq_left', decide_eq_true_eq]

private theorem checkValue_integerBounds {t : IRI} {b : IntegerBounds} (hb : integerBounds t = some b)
    (z : Int) : checkValue t (Value.integer z) = decide (b.contains z) := by
  have hfd : findDatatype t = some (.integer b) := by
    have hnot : t ≠ xsd "boolean" ∧ t ≠ xsd "decimal" ∧ t ≠ owlRational ∧ t ≠ owlReal ∧
        t ≠ xsd "float" ∧ t ≠ xsd "double" ∧ t ≠ rdf "PlainLiteral" ∧ t ≠ xsd "string" ∧
        t ≠ xsd "normalizedString" ∧ t ≠ xsd "token" ∧ t ≠ xsd "language" ∧ t ≠ xsd "NMTOKEN" ∧
        t ≠ xsd "Name" ∧ t ≠ xsd "NCName" ∧ t ≠ xsd "anyURI" ∧ t ≠ xsd "hexBinary" ∧
        t ≠ xsd "base64Binary" ∧ t ≠ xsd "dateTime" ∧ t ≠ xsd "dateTimeStamp" ∧
        t ≠ rdf "XMLLiteral" := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro he; have hn : integerBounds t = none := (by rw [he]; rfl); rw [hn] at hb; cases hb)
    simp only [findDatatype, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1,
      hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.1,
      hnot.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.2.1,
      hnot.2.2.2.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      ↓reduceIte, hb, Option.map_some]
  simp [checkValue, hfd, Datatype.contains, Rat.ofInt_den, Rat.ofInt_num]

private theorem checkValue_false_of_ne_family {t : IRI} {v : Value}
    (h : ∀ dt, findDatatype t = some dt → ¬ dt.contains v) : checkValue t v = false := by
  unfold checkValue
  cases hfd : findDatatype t with
  | none => rfl
  | some dt => simp [h dt hfd]

private theorem findDatatype_eq_some {t : IRI} {dt : Datatype} (h : findDatatype t = some dt) :
    (dt = .boolean ∧ t = xsd "boolean") ∨
    (dt = .decimal ∧ t = xsd "decimal") ∨
    (dt = .rational ∧ t = owlRational) ∨
    (dt = .real ∧ t = owlReal) ∨
    (dt = .float ∧ t = xsd "float") ∨
    (dt = .double ∧ t = xsd "double") ∨
    (dt = .str .plainLiteral ∧ t = rdf "PlainLiteral") ∨
    (dt = .str .string ∧ t = xsd "string") ∨
    (dt = .str .normalizedString ∧ t = xsd "normalizedString") ∨
    (dt = .str .token ∧ t = xsd "token") ∨
    (dt = .str .language ∧ t = xsd "language") ∨
    (dt = .str .nmtoken ∧ t = xsd "NMTOKEN") ∨
    (dt = .str .name ∧ t = xsd "Name") ∨
    (dt = .str .ncname ∧ t = xsd "NCName") ∨
    (dt = .anyURI ∧ t = xsd "anyURI") ∨
    (dt = .hexBinary ∧ t = xsd "hexBinary") ∨
    (dt = .base64Binary ∧ t = xsd "base64Binary") ∨
    (dt = .dateTime false ∧ t = xsd "dateTime") ∨
    (dt = .dateTime true ∧ t = xsd "dateTimeStamp") ∨
    (dt = .xmlLiteral ∧ t = rdf "XMLLiteral") ∨
    (∃ b, dt = .integer b ∧ integerBounds t = some b) := by
  unfold findDatatype at h
  by_cases h1 : t = xsd "boolean"; · simp [h1] at h; subst h; exact .inl ⟨rfl, h1⟩
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : t = xsd "decimal"; · simp [h2] at h; subst h; exact .inr (.inl ⟨rfl, h2⟩)
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : t = owlRational; · simp [h3] at h; subst h; exact .inr (.inr (.inl ⟨rfl, h3⟩))
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : t = owlReal; · simp [h4] at h; subst h; exact .inr (.inr (.inr (.inl ⟨rfl, h4⟩)))
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : t = xsd "float"; · simp [h5] at h; subst h; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h5⟩))))
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : t = xsd "double"; · simp [h6] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h6⟩)))))
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : t = rdf "PlainLiteral"; · simp [h7] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h7⟩))))))
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : t = xsd "string"; · simp [h8] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h8⟩)))))))
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : t = xsd "normalizedString"; · simp [h9] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h9⟩))))))))
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : t = xsd "token"; · simp [h10] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h10⟩)))))))))
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : t = xsd "language"; · simp [h11] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h11⟩))))))))))
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : t = xsd "NMTOKEN"; · simp [h12] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h12⟩)))))))))))
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : t = xsd "Name"; · simp [h13] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h13⟩))))))))))))
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : t = xsd "NCName"; · simp [h14] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h14⟩)))))))))))))
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : t = xsd "anyURI"; · simp [h15] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h15⟩))))))))))))))
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : t = xsd "hexBinary"; · simp [h16] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h16⟩)))))))))))))))
  simp only [h16, ↓reduceIte] at h
  by_cases h17 : t = xsd "base64Binary"; · simp [h17] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h17⟩))))))))))))))))
  simp only [h17, ↓reduceIte] at h
  by_cases h18 : t = xsd "dateTime"; · simp [h18] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h18⟩)))))))))))))))))
  simp only [h18, ↓reduceIte] at h
  by_cases h19 : t = xsd "dateTimeStamp"; · simp [h19] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h19⟩))))))))))))))))))
  simp only [h19, ↓reduceIte] at h
  by_cases h20 : t = rdf "XMLLiteral"; · simp [h20] at h; subst h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h20⟩)))))))))))))))))))
  simp only [h20, ↓reduceIte] at h
  cases hib : integerBounds t with
  | none => simp [hib] at h
  | some b => simp only [hib, Option.map_some, Option.some.injEq] at h; subst h; simp [hib]

private theorem checkValue_number_false {t : IRI} {q : Rat}
    (hdec : t = xsd "decimal" → ¬ DecimalValue q)
    (hrat : t ≠ owlRational) (hreal : t ≠ owlReal)
    (hint : ∀ b, integerBounds t = some b → ¬ (q.den = 1 ∧ b.contains q.num)) :
    checkValue t (.number q) = false := by
  apply checkValue_false_of_ne_family; intro dt hfd
  rcases findDatatype_eq_some hfd with
    ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b, rfl, hib⟩
  · simp [Datatype.contains]
  · exact hdec rfl
  · exact absurd rfl hrat
  · exact absurd rfl hreal
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · simp [Datatype.contains]
  · exact hint b hib

private theorem checkValue_nonNumeric_false {t : IRI} (hnb : numericBase t = none) (q : Rat) :
    checkValue t (.number q) = false := by
  have hdec : t ≠ xsd "decimal" := fun h => by subst h; revert hnb; decide
  have hrat : t ≠ owlRational := fun h => by subst h; revert hnb; decide
  have hreal : t ≠ owlReal := fun h => by subst h; revert hnb; decide
  have hib : integerBounds t = none := by
    unfold numericBase at hnb
    simp only [beq_eq_false_iff_ne.mpr hdec, beq_eq_false_iff_ne.mpr hrat,
      beq_eq_false_iff_ne.mpr hreal, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Option.map_eq_none_iff] at hnb
    exact hnb
  exact checkValue_number_false (fun h => absurd h hdec) hrat hreal (fun _ h => by rw [hib] at h; cases h)

private theorem fd_string : findDatatype (xsd "string") = some (.str .string) := rfl
private theorem fd_plain : findDatatype (rdf "PlainLiteral") = some (.str .plainLiteral) := rfl
private theorem fd_norm : findDatatype (xsd "normalizedString") = some (.str .normalizedString) := rfl
private theorem fd_token : findDatatype (xsd "token") = some (.str .token) := rfl
private theorem fd_lang : findDatatype (xsd "language") = some (.str .language) := rfl
private theorem fd_nmtoken : findDatatype (xsd "NMTOKEN") = some (.str .nmtoken) := rfl
private theorem fd_name : findDatatype (xsd "Name") = some (.str .name) := rfl
private theorem fd_ncname : findDatatype (xsd "NCName") = some (.str .ncname) := rfl
private theorem fd_uri : findDatatype (xsd "anyURI") = some .anyURI := rfl
private theorem fd_xml : findDatatype (rdf "XMLLiteral") = some .xmlLiteral := rfl
private theorem fd_hex : findDatatype (xsd "hexBinary") = some .hexBinary := rfl
private theorem fd_b64 : findDatatype (xsd "base64Binary") = some .base64Binary := rfl
private theorem fd_dt : findDatatype (xsd "dateTime") = some (.dateTime false) := rfl
private theorem fd_dts : findDatatype (xsd "dateTimeStamp") = some (.dateTime true) := rfl
private theorem fd_real : findDatatype owlReal = some .real := rfl
private theorem fd_rat : findDatatype owlRational = some .rational := rfl
private theorem fd_dec : findDatatype (xsd "decimal") = some .decimal := rfl

private theorem lenFacet_holds_str (lf : LengthFacet) (n : Nat) (s : String) :
    lf.holds n s ↔ lf.holdsNat n s.length := by
  cases lf <;> rfl

private theorem atomAcceptsInf_sound {w : InfWitness} {a : DataRange}
    (ha : isWiderExactAtom a = true) (h : atomAcceptsInf w a = true)
    (i : Interpretation realDatatypeMap) (k : Nat) :
    dataHolds i (i.embedValue (.inl (infValue w k))) a := by
  cases w with
  | extra =>
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; rw [beq_iff_eq.mp ht]; exact i.literalDatatypeExt _
      · cases h
    | _ => simp [atomAcceptsInf] at h
  | intAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    simp only [infValue]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        cases hb : integerBounds t with
        | some b =>
          rw [hb] at h; rw [checkValue_integerBounds hb, decide_eq_true_eq]
          simp only [intBoundsAcceptAbove, Bool.and_eq_true, Option.all_eq_true,
            Option.isNone_iff_eq_none] at h
          refine ⟨?_, ?_⟩
          · cases hlo : b.lower with
            | none => trivial
            | some lo =>
              have := decide_eq_true_eq.mp (h.1 lo hlo)
              simp only [hlo, Option.elim]; omega
          · rw [h.2]; trivial
        | none =>
          rw [hb] at h
          simp only [Bool.or_eq_true, beq_iff_eq] at h
          rcases h with (rfl | rfl) | rfl
          · simp [checkValue, fd_real, Datatype.contains]
          · simp [checkValue, fd_rat, Datatype.contains]
          · simp only [checkValue, fd_dec, Datatype.contains, Value.integer, decide_eq_true_eq]
            exact decValue_ofInt _
    | restriction t fs =>
      simp only [atomAcceptsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | none => rw [he] at h; cases h
      | some kb =>
        rw [he] at h; rw [evalWiderAtom_int_eq_num he, decide_eq_true_eq]
        simp only [intBoundsAcceptAbove, Bool.and_eq_true, Option.all_eq_true,
          Option.isNone_iff_eq_none] at h
        refine ⟨?_, ?_⟩
        · cases hlo : kb.2.toIntBounds.lower with
          | none => trivial
          | some lo =>
            have := decide_eq_true_eq.mp (h.1 lo hlo)
            simp only [hlo, Option.elim]; omega
        · rw [h.2]; trivial
    | _ => simp [atomAcceptsInf] at h
  | intBelow s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    simp only [infValue]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        cases hb : integerBounds t with
        | some b =>
          rw [hb] at h; rw [checkValue_integerBounds hb, decide_eq_true_eq]
          simp only [intBoundsAcceptBelow, Bool.and_eq_true, Option.all_eq_true,
            Option.isNone_iff_eq_none] at h
          refine ⟨?_, ?_⟩
          · rw [h.1]; trivial
          · cases hhi : b.upper with
            | none => trivial
            | some hi =>
              have := decide_eq_true_eq.mp (h.2 hi hhi)
              simp only [hhi, Option.elim]; omega
        | none =>
          rw [hb] at h
          simp only [Bool.or_eq_true, beq_iff_eq] at h
          rcases h with (rfl | rfl) | rfl
          · simp [checkValue, fd_real, Datatype.contains]
          · simp [checkValue, fd_rat, Datatype.contains]
          · simp only [checkValue, fd_dec, Datatype.contains, Value.integer, decide_eq_true_eq]
            exact decValue_ofInt _
    | restriction t fs =>
      simp only [atomAcceptsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | none => rw [he] at h; cases h
      | some kb =>
        rw [he] at h; rw [evalWiderAtom_int_eq_num he, decide_eq_true_eq]
        simp only [intBoundsAcceptBelow, Bool.and_eq_true, Option.all_eq_true,
          Option.isNone_iff_eq_none] at h
        refine ⟨?_, ?_⟩
        · rw [h.1]; trivial
        · cases hhi : kb.2.toIntBounds.upper with
          | none => trivial
          | some hi =>
            have := decide_eq_true_eq.mp (h.2 hi hhi)
            simp only [hhi, Option.elim]; omega
    | _ => simp [atomAcceptsInf] at h
  | decAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    simp only [infValue]
    have hqle := mkRat_half_le s k
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (rfl | rfl) | rfl
        · simp [checkValue, fd_real, Datatype.contains]
        · simp [checkValue, fd_rat, Datatype.contains]
        · simp [checkValue, fd_dec, Datatype.contains, decValue_half]
    | restriction t fs =>
      simp only [atomAcceptsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | none => rw [he] at h; cases h
      | some kb =>
        rcases kb with ⟨k', b⟩
        rw [he] at h; rw [evalWiderAtom_rat_eq_num he, decide_eq_true_eq]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ratBoundsAcceptAbove,
          Option.all_eq_true, Option.isNone_iff_eq_none] at h
        refine ⟨?_, ?_, ?_⟩
        · rcases h.1 with rfl | rfl
          · exact decValue_half _
          · trivial
        · cases hlo : b.lower with
          | none => trivial
          | some lo =>
            have h1 := h.2.1 lo hlo
            simp only [Option.elim, RatEndpoint.holdsLower]
            split at h1 <;> rename_i hinc <;> simp only [hinc, ↓reduceIte, decide_eq_true_eq] at h1 ⊢
            · exact Rat.le_trans h1 hqle
            · exact rat_lt_of_lt_of_le h1 hqle
        · rw [h.2.2]; trivial
    | _ => simp [atomAcceptsInf] at h
  | ratAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    simp only [infValue]
    have hqle := mkRat_third_le s k
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl
        · simp [checkValue, fd_real, Datatype.contains]
        · simp [checkValue, fd_rat, Datatype.contains]
    | restriction t fs =>
      simp only [atomAcceptsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | none => rw [he] at h; cases h
      | some kb =>
        rcases kb with ⟨k', b⟩
        cases k' with
        | int | dec => rw [he] at h; cases h
        | rat =>
          rw [he] at h; rw [evalWiderAtom_rat_eq_num he, decide_eq_true_eq]
          simp only [ratBoundsAcceptAbove, Bool.and_eq_true, Option.all_eq_true,
            Option.isNone_iff_eq_none] at h
          refine ⟨trivial, ?_, ?_⟩
          · cases hlo : b.lower with
            | none => trivial
            | some lo =>
              have h1 := h.1 lo hlo
              simp only [Option.elim, RatEndpoint.holdsLower]
              split at h1 <;> rename_i hinc <;> simp only [hinc, ↓reduceIte, decide_eq_true_eq] at h1 ⊢
              · exact Rat.le_trans h1 hqle
              · exact rat_lt_of_lt_of_le h1 hqle
          · rw [h.2]; trivial
    | _ => simp [atomAcceptsInf] at h
  | strAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with (((rfl | rfl) | rfl) | rfl) | ⟨hs1, (rfl | rfl) | rfl⟩
        · simp [checkValue, fd_string, Datatype.contains, StringKind.accepts, infValue, Value.string]
        · simp [checkValue, fd_plain, Datatype.contains, StringKind.accepts, infValue, Value.string]
        · have hnorm : isNormalizedString (String.ofList (List.replicate (s + k) 'a')) = true := by
            cases hsk : s + k with
            | zero => decide
            | succ m => exact (replicate_a_stringKinds (m + 1) (by omega)).1
          simp [checkValue, fd_norm, Datatype.contains, StringKind.accepts, hnorm, infValue, Value.string]
        · have htok : isToken (String.ofList (List.replicate (s + k) 'a')) = true := by
            cases hsk : s + k with
            | zero => decide
            | succ m => exact (replicate_a_stringKinds (m + 1) (by omega)).2.1
          simp [checkValue, fd_token, Datatype.contains, StringKind.accepts, htok, infValue, Value.string]
        · have h5 := replicate_a_stringKinds (s + k) (by omega)
          simp [checkValue, fd_nmtoken, Datatype.contains, StringKind.accepts, h5.2.2.1, infValue, Value.string]
        · have h5 := replicate_a_stringKinds (s + k) (by omega)
          simp [checkValue, fd_name, Datatype.contains, StringKind.accepts, h5.2.2.2.1, infValue, Value.string]
        · have h5 := replicate_a_stringKinds (s + k) (by omega)
          simp [checkValue, fd_ncname, Datatype.contains, StringKind.accepts, h5.2.2.2.2, infValue, Value.string]
    | restriction t fs =>
      simp only [atomAcceptsInf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨ht, hrest⟩ := h
      cases hfold : foldLenFacetBounds {} fs with
      | none => rw [hfold] at hrest; cases hrest
      | some b =>
        rw [hfold] at hrest
        simp only [natBoundsAcceptAbove, Bool.and_eq_true, decide_eq_true_eq,
          Option.isNone_iff_eq_none] at hrest
        have hcv : checkValue t (infValue (.strAbove s) k) = true := by
          rcases ht with rfl | rfl
          · simp [checkValue, fd_string, Datatype.contains, StringKind.accepts, infValue, Value.string]
          · simp [checkValue, fd_plain, Datatype.contains, StringKind.accepts, infValue, Value.string]
        simp only [evalWiderAtom, hcv, Bool.true_and]
        have hcon : b.contains (s + k) := ⟨by omega, by rw [hrest.2]; trivial⟩
        exact ((foldLenFacetBounds_all_facets hfold (v := infValue (.strAbove s) k) (t := t) (n := s + k)
          (fun f _ q _ hden hnn lf hlf => by
            simp only [infValue, Value.string] at hcv ⊢
            simp [checkFacet, hlf, hden, hnn, hcv, lenFacet_holds_str, replicate_str_length])).mpr hcon).2
    | _ => simp [atomAcceptsInf] at h
  | plainLang len m =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl, ↓reduceIte]
        rw [beq_iff_eq.mp h]
        simp [checkValue, fd_plain, Datatype.contains, StringKind.accepts, infValue]
    | restriction t fs =>
      simp only [atomAcceptsInf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hrest⟩ := h
      cases hfold : foldLenFacetBounds {} fs with
      | none => rw [hfold] at hrest; cases hrest
      | some b =>
        rw [hfold] at hrest
        have hcv : checkValue (rdf "PlainLiteral") (infValue (.plainLang len m) k) = true := by
          simp [checkValue, fd_plain, Datatype.contains, StringKind.accepts, infValue]
        simp only [evalWiderAtom, hcv, Bool.true_and]
        exact ((foldLenFacetBounds_all_facets hfold (v := infValue (.plainLang len m) k)
          (t := rdf "PlainLiteral") (n := len) (fun f _ q _ hden hnn lf hlf => by
            simp only [infValue] at hcv ⊢
            simp [checkFacet, hlf, hden, hnn, hcv, lenFacet_holds_str, replicate_str_length])).mpr
          (decide_eq_true_eq.mp hrest)).2
    | _ => simp [atomAcceptsInf] at h
  | uriAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        rw [beq_iff_eq.mp h]
        simp [checkValue, fd_uri, Datatype.contains, infValue]; rfl
    | restriction t fs =>
      simp only [atomAcceptsInf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hrest⟩ := h
      cases hfold : foldLenFacetBounds {} fs with
      | none => rw [hfold] at hrest; cases hrest
      | some b =>
        rw [hfold] at hrest
        simp only [natBoundsAcceptAbove, Bool.and_eq_true, decide_eq_true_eq,
          Option.isNone_iff_eq_none] at hrest
        have hcv : checkValue (xsd "anyURI") (infValue (.uriAbove s) k) = true := by
          simp [checkValue, fd_uri, Datatype.contains, infValue]; rfl
        simp only [evalWiderAtom, hcv, Bool.true_and]
        have hcon : b.contains (s + k) := ⟨by omega, by rw [hrest.2]; trivial⟩
        exact ((foldLenFacetBounds_all_facets hfold (v := infValue (.uriAbove s) k)
          (t := xsd "anyURI") (n := s + k) (fun f _ q _ hden hnn lf hlf => by
            simp only [infValue] at hcv ⊢
            simp [checkFacet, hlf, hden, hnn, hcv, lenFacet_holds_str])).mpr hcon).2
    | _ => simp [atomAcceptsInf] at h
  | xmlAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        rw [beq_iff_eq.mp h]
        simp [checkValue, fd_xml, Datatype.contains, infValue, checkCanonicalXMLLiteral_replicate_a]
    | _ => simp [atomAcceptsInf] at h
  | hexAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        rw [beq_iff_eq.mp h]
        simp [checkValue, fd_hex, Datatype.contains, infValue]; rfl
    | restriction t fs =>
      simp only [atomAcceptsInf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hrest⟩ := h
      cases hfold : foldLenFacetBounds {} fs with
      | none => rw [hfold] at hrest; cases hrest
      | some b =>
        rw [hfold] at hrest
        simp only [natBoundsAcceptAbove, Bool.and_eq_true, decide_eq_true_eq,
          Option.isNone_iff_eq_none] at hrest
        have hcv : checkValue (xsd "hexBinary") (infValue (.hexAbove s) k) = true := by
          simp [checkValue, fd_hex, Datatype.contains, infValue]; rfl
        simp only [evalWiderAtom, hcv, Bool.true_and]
        have hcon : b.contains (s + k) := ⟨by omega, by rw [hrest.2]; trivial⟩
        exact ((foldLenFacetBounds_all_facets hfold (v := infValue (.hexAbove s) k)
          (t := xsd "hexBinary") (n := s + k) (fun f _ q _ hden hnn lf hlf => by
            simp only [infValue] at hcv ⊢
            simp [checkFacet, hlf, hden, hnn, hcv, List.length_replicate])).mpr hcon).2
    | _ => simp [atomAcceptsInf] at h
  | b64Above s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        rw [beq_iff_eq.mp h]
        simp [checkValue, fd_b64, Datatype.contains, infValue]; rfl
    | restriction t fs =>
      simp only [atomAcceptsInf, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hrest⟩ := h
      cases hfold : foldLenFacetBounds {} fs with
      | none => rw [hfold] at hrest; cases hrest
      | some b =>
        rw [hfold] at hrest
        simp only [natBoundsAcceptAbove, Bool.and_eq_true, decide_eq_true_eq,
          Option.isNone_iff_eq_none] at hrest
        have hcv : checkValue (xsd "base64Binary") (infValue (.b64Above s) k) = true := by
          simp [checkValue, fd_b64, Datatype.contains, infValue]; rfl
        simp only [evalWiderAtom, hcv, Bool.true_and]
        have hcon : b.contains (s + k) := ⟨by omega, by rw [hrest.2]; trivial⟩
        exact ((foldLenFacetBounds_all_facets hfold (v := infValue (.b64Above s) k)
          (t := xsd "base64Binary") (n := s + k) (fun f _ q _ hden hnn lf hlf => by
            simp only [infValue] at hcv ⊢
            simp [checkFacet, hlf, hden, hnn, hcv, List.length_replicate])).mpr hcon).2
    | _ => simp [atomAcceptsInf] at h
  | dateAbove s hasTz =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl]
    have hvalDT : ∀ tz : Bool, DateTimeVal.valid ⟨Rat.ofInt (s + (k : Int)), if tz then some 0 else none⟩ := by
      intro tz; refine ⟨decValue_ofInt _, ?_⟩
      cases tz <;> simp [validTimezoneOffset]
    have hleS : Rat.ofInt s ≤ Rat.ofInt (s + (k : Int)) := rat_ofInt_le_ofInt.mpr (by omega)
    cases a with
    | datatype t =>
      simp only [atomAcceptsInf] at h
      split at h
      · rename_i ht; simp [evalWiderAtom, ht]
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with rfl | ⟨rfl, rfl⟩
        · simp [checkValue, fd_dt, Datatype.contains, DateTimeVal.hasTimezone, hvalDT, infValue]
        · have hvT : DateTimeVal.valid ⟨Rat.ofInt (s + (k : Int)), some 0⟩ := by simpa using hvalDT true
          simp [checkValue, fd_dts, Datatype.contains, DateTimeVal.hasTimezone, hvT, infValue]
    | restriction t fs =>
      simp only [atomAcceptsInf, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨ht, hfs⟩ := h
      have hcv : checkValue t (infValue (.dateAbove s hasTz) k) = true := by
        rcases ht with rfl | ⟨rfl, rfl⟩
        · simp [checkValue, fd_dt, Datatype.contains, DateTimeVal.hasTimezone, hvalDT, infValue]
        · have hvT : DateTimeVal.valid ⟨Rat.ofInt (s + (k : Int)), some 0⟩ := by simpa using hvalDT true
          simp [checkValue, fd_dts, Datatype.contains, DateTimeVal.hasTimezone, hvT, infValue]
      simp only [evalWiderAtom, hcv, Bool.true_and, List.all_eq_true]
      intro f hf
      have h1 := hfs f hf
      cases ho : orderFacet f.name with
      | none => simp [ho] at h1
      | some ord =>
        cases hbd : decodeLiteral f.bound with
        | none => simp [ho, hbd] at h1
        | some bd =>
          cases bd <;> simp only [ho, hbd] at h1
          case dateTime dt =>
            simp only [hbd]
            cases ord with
            | minInclusive =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
              simp only [infValue] at hcv
              simp only [checkFacet, ho, hcv, Bool.true_and, OrderFacet.holdsDateTime, DateTimeVal.le,
                DateTimeVal.hasTimezone, infValue]
              have htz : dt.timezoneOffset.isSome = (if hasTz then some (0 : Int) else none).isSome := by
                cases hasTz <;> simpa using h1.1
              simp [htz, Rat.le_trans h1.2 hleS]
            | minExclusive =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
              simp only [infValue] at hcv
              simp only [checkFacet, ho, hcv, Bool.true_and, OrderFacet.holdsDateTime, DateTimeVal.lt, infValue]
              have hlt := rat_lt_of_lt_of_le h1.2 hleS
              cases htz1 : dt.timezoneOffset <;> cases hasTz <;> simp_all
            | maxInclusive | maxExclusive => simp at h1
          all_goals cases ord <;> contradiction
    | _ => simp [atomAcceptsInf] at h

private theorem atomRejectsInf_sound {w : InfWitness} {a : DataRange}
    (ha : isWiderExactAtom a = true) (h : atomRejectsInf w a = true)
    (i : Interpretation realDatatypeMap) (k : Nat) :
    ¬ dataHolds i (i.embedValue (.inl (infValue w k))) a := by
  cases w with
  | extra =>
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hne
        exact eval_extra_atom_false ha (fun he => hne (by cases he; rfl)) i k
    | restriction t fs => exact eval_extra_atom_false ha (by intro hc; cases hc) i k
    | _ => simp [atomRejectsInf] at h
  | intAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    simp only [infValue]
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        cases hb : integerBounds t with
        | some b =>
          rw [hb] at h; rw [checkValue_integerBounds hb, decide_eq_false_iff_not]
          cases hhi : b.upper with
          | none => simp [intBoundsRejectAbove, hhi] at h
          | some hi =>
            simp only [intBoundsRejectAbove, hhi, decide_eq_true_eq] at h
            intro hc; have := hc.2; simp [hhi] at this; omega
        | none =>
          rw [hb] at h
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
          exact checkValue_number_false (fun he => absurd he h.2) h.1.2 h.1.1
            (fun _ hib => by rw [hb] at hib; cases hib)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | some kb =>
        rw [he] at h; rw [evalWiderAtom_int_eq_num he, decide_eq_false_iff_not]
        cases hhi : kb.2.toIntBounds.upper with
        | none => simp [intBoundsRejectAbove, hhi] at h
        | some hi =>
          simp only [intBoundsRejectAbove, hhi, decide_eq_true_eq] at h
          intro hc; have := hc.2; simp [hhi] at this; omega
      | none =>
        rw [he] at h
        simp [evalWiderAtom, Value.integer,
          checkValue_nonNumeric_false (Option.isNone_iff_eq_none.mp h)]
    | _ => simp [atomRejectsInf] at h
  | intBelow s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    simp only [infValue]
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        cases hb : integerBounds t with
        | some b =>
          rw [hb] at h; rw [checkValue_integerBounds hb, decide_eq_false_iff_not]
          cases hlo : b.lower with
          | none => simp [intBoundsRejectBelow, hlo] at h
          | some lo =>
            simp only [intBoundsRejectBelow, hlo, decide_eq_true_eq] at h
            intro hc; have := hc.1; simp [hlo] at this; omega
        | none =>
          rw [hb] at h
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
          exact checkValue_number_false (fun he => absurd he h.2) h.1.2 h.1.1
            (fun _ hib => by rw [hb] at hib; cases hib)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | some kb =>
        rw [he] at h; rw [evalWiderAtom_int_eq_num he, decide_eq_false_iff_not]
        cases hlo : kb.2.toIntBounds.lower with
        | none => simp [intBoundsRejectBelow, hlo] at h
        | some lo =>
          simp only [intBoundsRejectBelow, hlo, decide_eq_true_eq] at h
          intro hc; have := hc.1; simp [hlo] at this; omega
      | none =>
        rw [he] at h
        simp [evalWiderAtom, Value.integer,
          checkValue_nonNumeric_false (Option.isNone_iff_eq_none.mp h)]
    | _ => simp [atomRejectsInf] at h
  | decAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    simp only [infValue]
    have hqle := mkRat_half_le s k
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact checkValue_number_false (fun he => absurd he h.2) h.1.2 h.1.1
          (fun _ _ hc => by simp [(mkRat_half_den _).1] at hc)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | some kb =>
        rw [he] at h; rw [evalWiderAtom_rat_eq_num he, decide_eq_false_iff_not]
        rcases kb with ⟨k', b⟩
        cases k' with
        | int => rintro ⟨hint, _⟩; simp [NumericKind.holds, (mkRat_half_den _).1] at hint
        | dec | rat =>
          rintro ⟨_, _, hup⟩
          cases hhi : b.upper with
          | none => simp [ratBoundsRejectAbove, hhi] at h
          | some hi =>
            simp only [ratBoundsRejectAbove, hhi] at h
            simp only [hhi, Option.elim, RatEndpoint.holdsUpper] at hup
            split at h <;> rename_i hinc <;> simp only [hinc, ↓reduceIte, decide_eq_true_eq] at h hup
            · exact Rat.not_le.mpr (rat_lt_of_lt_of_le h hqle) hup
            · exact Rat.not_lt.mpr (Rat.le_trans h hqle) hup
      | none =>
        rw [he] at h
        simp [evalWiderAtom,
          checkValue_nonNumeric_false (Option.isNone_iff_eq_none.mp h)]
    | _ => simp [atomRejectsInf] at h
  | ratAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    simp only [infValue]
    have hqle := mkRat_third_le s k
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact checkValue_number_false (fun _ => not_decValue_third _) h.2 h.1
          (fun _ _ hc => by simp [(mkRat_third_den _).1] at hc)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      cases he : extractNumAtom (.restriction t fs) with
      | some kb =>
        rw [he] at h; rw [evalWiderAtom_rat_eq_num he, decide_eq_false_iff_not]
        rcases kb with ⟨k', b⟩
        cases k' with
        | int => rintro ⟨hint, _⟩; simp [NumericKind.holds, (mkRat_third_den _).1] at hint
        | dec => rintro ⟨hdec, _⟩; exact not_decValue_third _ hdec
        | rat =>
          rintro ⟨_, _, hup⟩
          cases hhi : b.upper with
          | none => simp [ratBoundsRejectAbove, hhi] at h
          | some hi =>
            simp only [ratBoundsRejectAbove, hhi] at h
            simp only [hhi, Option.elim, RatEndpoint.holdsUpper] at hup
            split at h <;> rename_i hinc <;> simp only [hinc, ↓reduceIte, decide_eq_true_eq] at h hup
            · exact Rat.not_le.mpr (rat_lt_of_lt_of_le h hqle) hup
            · exact Rat.not_lt.mpr (Rat.le_trans h hqle) hup
      | none =>
        rw [he] at h
        simp [evalWiderAtom,
          checkValue_nonNumeric_false (Option.isNone_iff_eq_none.mp h)]
    | _ => simp [atomRejectsInf] at h
  | strAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hnonStr : ∀ t, (t == xsd "string" || t == rdf "PlainLiteral" || isStringDatatype t) = false →
        checkValue t (infValue (.strAbove s) k) = false := by
      intro t ht; apply checkValue_false_of_ne_family; intro dt hfd
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, infValue, Value.string])
      all_goals (exfalso; revert ht; decide)
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hlang
          rw [beq_iff_eq.mp hlang]
          have hs9 : 9 ≤ s + k := by have := decide_eq_true_eq.mp h; omega
          simp [checkValue, fd_lang, Datatype.contains, StringKind.accepts, infValue, Value.string,
            replicate_a_not_language hs9]
        · exact hnonStr t (by simpa using h)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      split at h
      · rename_i hns; simp [evalWiderAtom, hnonStr t (by simpa using hns)]
      · split at h
        · rename_i hlang
          rw [beq_iff_eq.mp hlang]
          have hs9 : 9 ≤ s + k := by have := decide_eq_true_eq.mp h; omega
          simp [evalWiderAtom, checkValue, fd_lang, Datatype.contains, StringKind.accepts,
            infValue, Value.string, replicate_a_not_language hs9]
        · cases hfold : foldLenFacetBounds {} fs with
          | none => rw [hfold] at h; cases h
          | some b =>
            rw [hfold] at h
            cases hcv : checkValue t (infValue (.strAbove s) k) with
            | false => simp [evalWiderAtom, hcv]
            | true =>
              simp only [evalWiderAtom, hcv, Bool.true_and]
              cases hhi : b.upper with
              | none => simp [natBoundsRejectAbove, hhi] at h
              | some hi =>
                simp only [natBoundsRejectAbove, hhi, decide_eq_true_eq] at h
                have hnot : ¬ b.contains (s + k) := by intro hc; have := hc.2; simp [hhi] at this; omega
                rw [Bool.eq_false_iff]; intro hall
                exact hnot ((foldLenFacetBounds_all_facets hfold (v := infValue (.strAbove s) k) (t := t)
                  (n := s + k) (fun f _ q _ hden hnn lf hlf => by
                    simp only [infValue, Value.string] at hcv ⊢
                    simp [checkFacet, hlf, hden, hnn, hcv, lenFacet_holds_str])).mp
                  ⟨⟨Nat.zero_le _, trivial⟩, hall⟩)
    | _ => simp [atomRejectsInf] at h
  | plainLang len m =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hnonPL : ∀ t, t ≠ rdf "PlainLiteral" → checkValue t (infValue (.plainLang len m) k) = false := by
      intro t ht; apply checkValue_false_of_ne_family; intro dt hfd
      have hneE : (String.ofList (List.replicate (m + k + 1) 'e')).isEmpty = false := by
        cases h0 : (String.ofList (List.replicate (m + k + 1) 'e')).isEmpty with
        | false => rfl
        | true =>
          exfalso
          have := String.isEmpty_iff.mp h0
          have hl := congrArg String.length this
          rw [replicate_str_length] at hl; simp at hl
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, StringKind.accepts, infValue, hneE])
      exact absurd rfl ht
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact hnonPL t (bne_iff_ne.mp h)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      split at h
      · rename_i hne; simp [evalWiderAtom, hnonPL t (bne_iff_ne.mp hne)]
      · rename_i heq
        have hteq : t = rdf "PlainLiteral" := by simpa using heq
        subst hteq
        cases hfold : foldLenFacetBounds {} fs with
        | none => rw [hfold] at h; cases h
        | some b =>
          rw [hfold] at h
          have hcv : checkValue (rdf "PlainLiteral") (infValue (.plainLang len m) k) = true := by
            simp [checkValue, fd_plain, Datatype.contains, StringKind.accepts, infValue]
          simp only [evalWiderAtom, hcv, Bool.true_and, Bool.eq_false_iff]
          intro hall
          have hcon := (foldLenFacetBounds_all_facets hfold (v := infValue (.plainLang len m) k)
            (t := rdf "PlainLiteral") (n := len) (fun f _ q _ hden hnn lf hlf => by
              simp only [infValue] at hcv ⊢
              simp [checkFacet, hlf, hden, hnn, hcv, lenFacet_holds_str])).mp
            ⟨⟨Nat.zero_le _, trivial⟩, hall⟩
          simp [hcon] at h
    | _ => simp [atomRejectsInf] at h
  | uriAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hnon : ∀ t, t ≠ xsd "anyURI" → checkValue t (infValue (.uriAbove s) k) = false := by
      intro t ht; apply checkValue_false_of_ne_family; intro dt hfd
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, infValue])
      exact absurd rfl ht
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact hnon t (bne_iff_ne.mp h)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      split at h
      · rename_i hne; simp [evalWiderAtom, hnon t (bne_iff_ne.mp hne)]
      · rename_i heq
        have hteq : t = xsd "anyURI" := by simpa using heq
        subst hteq
        cases hfold : foldLenFacetBounds {} fs with
        | none => rw [hfold] at h; cases h
        | some b =>
          rw [hfold] at h
          have hcv : checkValue (xsd "anyURI") (infValue (.uriAbove s) k) = true := by
            simp [checkValue, fd_uri, Datatype.contains, infValue]; rfl
          simp only [evalWiderAtom, hcv, Bool.true_and]
          cases hhi : b.upper with
          | none => simp [natBoundsRejectAbove, hhi] at h
          | some hi =>
            simp only [natBoundsRejectAbove, hhi, decide_eq_true_eq] at h
            rw [Bool.eq_false_iff]; intro hall
            have hc := ((foldLenFacetBounds_all_facets hfold (v := infValue (.uriAbove s) k)
              (t := xsd "anyURI") (n := s + k) (fun f _ q _ hden hnn lf hlf => by
                simp only [infValue] at hcv ⊢
                simp [checkFacet, hlf, hden, hnn, hcv, lenFacet_holds_str])).mp
              ⟨⟨Nat.zero_le _, trivial⟩, hall⟩).2
            simp [hhi] at hc; omega
    | _ => simp [atomRejectsInf] at h
  | xmlAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hnon : ∀ t, t ≠ rdf "XMLLiteral" → checkValue t (infValue (.xmlAbove s) k) = false := by
      intro t ht; apply checkValue_false_of_ne_family; intro dt hfd
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, infValue])
      exact absurd rfl ht
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact hnon t (bne_iff_ne.mp h)
    | restriction t fs => simp only [atomRejectsInf] at h; simp [evalWiderAtom, hnon t (bne_iff_ne.mp h)]
    | _ => simp [atomRejectsInf] at h
  | hexAbove s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hnon : ∀ t, t ≠ xsd "hexBinary" → checkValue t (infValue (.hexAbove s) k) = false := by
      intro t ht; apply checkValue_false_of_ne_family; intro dt hfd
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, infValue])
      exact absurd rfl ht
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact hnon t (bne_iff_ne.mp h)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      split at h
      · rename_i hne; simp [evalWiderAtom, hnon t (bne_iff_ne.mp hne)]
      · rename_i heq
        have hteq : t = xsd "hexBinary" := by simpa using heq
        subst hteq
        cases hfold : foldLenFacetBounds {} fs with
        | none => rw [hfold] at h; cases h
        | some b =>
          rw [hfold] at h
          have hcv : checkValue (xsd "hexBinary") (infValue (.hexAbove s) k) = true := by
            simp [checkValue, fd_hex, Datatype.contains, infValue]; rfl
          simp only [evalWiderAtom, hcv, Bool.true_and]
          cases hhi : b.upper with
          | none => simp [natBoundsRejectAbove, hhi] at h
          | some hi =>
            simp only [natBoundsRejectAbove, hhi, decide_eq_true_eq] at h
            rw [Bool.eq_false_iff]; intro hall
            have hc := ((foldLenFacetBounds_all_facets hfold (v := infValue (.hexAbove s) k)
              (t := xsd "hexBinary") (n := s + k) (fun f _ q _ hden hnn lf hlf => by
                simp only [infValue] at hcv ⊢
                simp [checkFacet, hlf, hden, hnn, hcv, List.length_replicate])).mp
              ⟨⟨Nat.zero_le _, trivial⟩, hall⟩).2
            simp [hhi] at hc; omega
    | _ => simp [atomRejectsInf] at h
  | b64Above s =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hnon : ∀ t, t ≠ xsd "base64Binary" → checkValue t (infValue (.b64Above s) k) = false := by
      intro t ht; apply checkValue_false_of_ne_family; intro dt hfd
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, infValue])
      exact absurd rfl ht
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        exact hnon t (bne_iff_ne.mp h)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      split at h
      · rename_i hne; simp [evalWiderAtom, hnon t (bne_iff_ne.mp hne)]
      · rename_i heq
        have hteq : t = xsd "base64Binary" := by simpa using heq
        subst hteq
        cases hfold : foldLenFacetBounds {} fs with
        | none => rw [hfold] at h; cases h
        | some b =>
          rw [hfold] at h
          have hcv : checkValue (xsd "base64Binary") (infValue (.b64Above s) k) = true := by
            simp [checkValue, fd_b64, Datatype.contains, infValue]; rfl
          simp only [evalWiderAtom, hcv, Bool.true_and]
          cases hhi : b.upper with
          | none => simp [natBoundsRejectAbove, hhi] at h
          | some hi =>
            simp only [natBoundsRejectAbove, hhi, decide_eq_true_eq] at h
            rw [Bool.eq_false_iff]; intro hall
            have hc := ((foldLenFacetBounds_all_facets hfold (v := infValue (.b64Above s) k)
              (t := xsd "base64Binary") (n := s + k) (fun f _ q _ hden hnn lf hlf => by
                simp only [infValue] at hcv ⊢
                simp [checkFacet, hlf, hden, hnn, hcv, List.length_replicate])).mp
              ⟨⟨Nat.zero_le _, trivial⟩, hall⟩).2
            simp [hhi] at hc; omega
    | _ => simp [atomRejectsInf] at h
  | dateAbove s hasTz =>
    rw [← real_ordinary_dataHolds_iff ha i _ rfl, Bool.not_eq_true]
    have hleS : Rat.ofInt s ≤ Rat.ofInt (s + (k : Int)) := rat_ofInt_le_ofInt.mpr (by omega)
    have hnon : ∀ t, t ≠ xsd "dateTime" → t ≠ xsd "dateTimeStamp" →
        checkValue t (infValue (.dateAbove s hasTz) k) = false := by
      intro t h1 h2; apply checkValue_false_of_ne_family; intro dt hfd
      rcases findDatatype_eq_some hfd with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨b, rfl, _⟩
      all_goals try (simp [Datatype.contains, infValue])
      · exact absurd rfl h1
      · exact absurd rfl h2
    cases a with
    | datatype t =>
      simp only [atomRejectsInf] at h
      split at h
      · cases h
      · rename_i hnl
        simp only [evalWiderAtom, show (t == literalDatatype) = false from by simpa using hnl,
          Bool.false_eq_true, ↓reduceIte]
        split at h
        · cases h
        · rename_i hndt
          split at h
          · rename_i hts
            have htzf : hasTz = false := by simpa using h
            subst htzf; rw [beq_iff_eq.mp hts]
            simp [checkValue, fd_dts, Datatype.contains, DateTimeVal.hasTimezone, infValue]
          · rename_i hnts
            exact hnon t (by simpa using hndt) (by simpa using hnts)
    | restriction t fs =>
      simp only [atomRejectsInf] at h
      split at h
      · rename_i hne
        simp only [Bool.and_eq_true, bne_iff_ne] at hne
        simp [evalWiderAtom, hnon t hne.1 hne.2]
      · split at h
        · rename_i hts
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hts
          rw [hts.1, hts.2]
          simp [evalWiderAtom, checkValue, fd_dts, Datatype.contains, DateTimeVal.hasTimezone, infValue]
        · obtain ⟨f, hf, h1⟩ := List.any_eq_true.mp h
          simp only [evalWiderAtom, Bool.and_eq_false_iff]
          right
          rw [Bool.eq_false_iff]; intro hall
          have hmf := List.all_eq_true.mp hall f hf
          cases ho : orderFacet f.name with
          | none => simp [ho] at h1
          | some ord =>
            cases hbd : decodeLiteral f.bound with
            | none => simp [ho, hbd] at h1
            | some bd =>
              cases bd <;> simp only [ho, hbd] at h1
              case dateTime dt =>
                simp only [hbd] at hmf
                cases ord with
                | maxInclusive =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
                  simp only [checkFacet, ho, OrderFacet.holdsDateTime, DateTimeVal.le,
                    DateTimeVal.hasTimezone, infValue, Bool.and_eq_true] at hmf
                  have htz : (if hasTz then some (0 : Int) else none).isSome = dt.timezoneOffset.isSome := by
                    cases hasTz <;> simpa using h1.1.symm
                  simp [htz, Rat.not_le.mpr (rat_lt_of_lt_of_le h1.2 hleS)] at hmf
                | maxExclusive =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
                  simp only [checkFacet, ho, OrderFacet.holdsDateTime, DateTimeVal.lt, infValue,
                    Bool.and_eq_true] at hmf
                  have hnl := Rat.not_lt.mpr (Rat.le_trans h1.2 hleS)
                  cases htz1 : dt.timezoneOffset <;> cases hasTz <;> simp_all
                | minInclusive | minExclusive => simp at h1
              all_goals cases ord <;> contradiction
    | _ => simp [atomRejectsInf] at h

private theorem infWitnessValid_sound {concreteVals : List Value} {pos neg : List DataRange}
    {w : InfWitness} (hp : ∀ a ∈ pos, isWiderExactAtom a = true)
    (hn : ∀ a ∈ neg, isWiderExactAtom a = true)
    (hv : infWitnessValid concreteVals pos neg w = true)
    (i : Interpretation realDatatypeMap) (k : Nat) :
    (∀ v ∈ concreteVals, infValue w k ≠ v) ∧
    dataHolds i (i.embedValue (.inl (infValue w k))) (partitionRange pos neg) := by
  simp only [infWitnessValid, Bool.and_eq_true, List.all_eq_true] at hv
  refine ⟨fun v hvm => valAvoidsInf_sound (hv.2 v hvm) k,
    (dataHolds_partitionRange_iff i _ pos neg).mpr
      ⟨fun a ha => atomAcceptsInf_sound (hp a ha) (hv.1.1 a ha) i k,
       fun a ha => atomRejectsInf_sound (hn a ha) (hv.1.2 a ha) i k⟩⟩

/-! ## 4. Validity invariant for `FreeReifyEnc` -/

private structure ValidReifyEnc (p : Problem) (enc : FreeReifyEnc) : Prop where
  noTopBotDP : ∀ dp ∈ p.allDataProps, dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty
  noDataKeys : ∀ k ∈ p.keys, k.dataProps = []
  noTopRules : ∀ rs ∈ p.rules, rs.1.1 ≠ topObjectProperty
  noTopChains : ∀ c ∈ p.chains, ∀ r ∈ c.body, r.1 ≠ topObjectProperty
  avoidsReify : problemAvoidsReify p = true
  atomsAdmissible : ∀ a ∈ p.allDataAtoms, isWiderExactAtom a = true ∨ isFreeDatatypeAtom a = true
  litsEq : enc.lits = problemAllLits p
  litsDecode : ∀ l ∈ enc.lits, (decodeLiteral l).isSome = true
  builtinEq : enc.builtinAtoms = (p.allDataAtoms.filter isBuiltinNonLitAtom).eraseDups
  objPropsEq : enc.objProps = problemObjProps p
  dataPropsEq : enc.dataProps = p.allDataProps
  valsNodup : enc.concreteVals.Nodup
  valsOrdinary : ∀ v ∈ enc.concreteVals, v.isIrrationalWitness = false
  litsInVals : ∀ l ∈ enc.lits, ∀ v, decodeLiteral l = some v → v ∈ enc.concreteVals
  valNamesNodup : ((List.range enc.concreteVals.length).map valInd).Nodup
  cellNamesNodup : (enc.openCells.map fun c => cellCls c.idx).Nodup
  cellsPartsNodup : (enc.openCells.map fun c => (c.pos, c.neg)).Nodup
  cellsInParts : ∀ c ∈ enc.openCells,
    (c.pos, c.neg) ∈ prunedWiderPartitions enc.builtinAtoms ∧
    c.neg.contains (.datatype literalDatatype) = false
  cellsWitnessValid : ∀ c ∈ enc.openCells, ∀ w, c.witness = some w →
    infWitnessValid enc.concreteVals c.pos c.neg w = true
  dataCovered : ∀ (i : Interpretation realDatatypeMap) (y : i.Data),
    (∃ k, ∃ hk : k < enc.concreteVals.length, y = i.embedValue (.inl enc.concreteVals[k])) ∨
    (∃ c ∈ enc.openCells, dataHolds i y (partitionRange c.pos c.neg))

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
      xs[i] = xs[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: rest, hnd, 0, j + 1, _, hj, he => by
    have hj' : j < rest.length := by simp at hj; omega
    have hm : rest[j]'hj' ∈ rest := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
    exact absurd (he ▸ hm) (List.nodup_cons.mp hnd).1
  | _ :: rest, hnd, i + 1, 0, hi, _, he => by
    have hi' : i < rest.length := by simp at hi; omega
    have hm : rest[i]'hi' ∈ rest := List.getElem_mem _
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
    exact absurd (he.symm ▸ hm) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, i + 1, j + 1, _, _, he =>
    congrArg Nat.succ (nodup_getElem_inj (List.nodup_cons.mp hnd).2 _ _ he)

private theorem ValidReifyEnc.builtinAtoms_wider {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) : ∀ a ∈ enc.builtinAtoms, isWiderExactAtom a = true := by
  intro a ha
  rw [hv.builtinEq, List.mem_eraseDups, List.mem_filter] at ha
  cases a <;> simp [isBuiltinNonLitAtom] at ha <;> first | exact ha.2.2 | exact ha.2

private theorem ValidReifyEnc.cell_atoms_wider {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) {c : OpenCell} (hc : c ∈ enc.openCells) :
    (∀ a ∈ c.pos, isWiderExactAtom a = true) ∧ (∀ a ∈ c.neg, isWiderExactAtom a = true) := by
  obtain ⟨hp, hn, _, _⟩ := prunedWiderPartitions_mem_sub (hv.cellsInParts c hc).1
  exact ⟨fun a ha => hv.builtinAtoms_wider a (hp a ha),
    fun a ha => hv.builtinAtoms_wider a (hn a ha)⟩

private theorem ValidReifyEnc.valInd_inj {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) {k1 k2 : Nat} (hk1 : k1 < enc.concreteVals.length)
    (hk2 : k2 < enc.concreteVals.length) (he : valInd k1 = valInd k2) : k1 = k2 := by
  have hge : ((List.range enc.concreteVals.length).map valInd)[k1]'(by simpa using hk1) =
      ((List.range enc.concreteVals.length).map valInd)[k2]'(by simpa using hk2) := by
    simpa using he
  exact nodup_getElem_inj hv.valNamesNodup _ _ hge

private theorem ValidReifyEnc.cell_eq_of_parts {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) {c1 c2 : OpenCell} (h1 : c1 ∈ enc.openCells) (h2 : c2 ∈ enc.openCells)
    (heq : (c1.pos, c1.neg) = (c2.pos, c2.neg)) : c1 = c2 := by
  obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem h2
  have hge : (enc.openCells.map fun c => (c.pos, c.neg))[i1]'(by simpa using hi1) =
      (enc.openCells.map fun c => (c.pos, c.neg))[i2]'(by simpa using hi2) := by simpa using heq
  have := nodup_getElem_inj hv.cellsPartsNodup _ _ hge
  subst this; rfl

private theorem ValidReifyEnc.cell_eq_of_cls {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) {c1 c2 : OpenCell} (h1 : c1 ∈ enc.openCells) (h2 : c2 ∈ enc.openCells)
    (heq : cellCls c1.idx = cellCls c2.idx) : c1 = c2 := by
  obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem h2
  have hge : (enc.openCells.map fun c => cellCls c.idx)[i1]'(by simpa using hi1) =
      (enc.openCells.map fun c => cellCls c.idx)[i2]'(by simpa using hi2) := by simpa using heq
  have := nodup_getElem_inj hv.cellNamesNodup _ _ hge
  subst this; rfl

private theorem conceptObjProps_avoids {c : Concept} (hc : conceptAvoidsReify c = true) :
    ∀ r ∈ conceptObjProps c, iriAvoidsReify r = true := by
  induction c with
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [conceptAvoidsReify, Bool.and_eq_true] at hc
    intro r hr; rcases List.mem_append.mp hr with h1 | h2
    · exact iha hc.1 r h1
    · exact ihb hc.2 r h2
  | some p c ih | all p c ih | min _ p c ih | max _ p c ih =>
    simp only [conceptAvoidsReify, Bool.and_eq_true] at hc
    intro r hr; rcases List.mem_cons.mp hr with rfl | h'
    · exact hc.1
    · exact ih hc.2 r h'
  | self p _ => intro r hr; rw [List.mem_singleton.mp hr]; exact hc
  | _ => intro _ h; cases h

private theorem conceptInds_avoids {c : Concept} (hc : conceptAvoidsReify c = true) :
    ∀ a ∈ c.individuals, indAvoidsReify a = true := by
  induction c with
  | nom a _ => intro x hx; rw [List.mem_singleton.mp hx]; exact hc
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [conceptAvoidsReify, Bool.and_eq_true] at hc
    intro x hx; rcases List.mem_append.mp hx with h1 | h2
    · exact iha hc.1 x h1
    · exact ihb hc.2 x h2
  | some _ c ih | all _ c ih | min _ _ c ih | max _ _ c ih =>
    simp only [conceptAvoidsReify, Bool.and_eq_true] at hc
    exact ih hc.2
  | _ => intro _ h; cases h

private theorem problemAllInds_avoids {p : Problem} (hp : problemAvoidsReify p = true) :
    ∀ a ∈ p.allIndividuals, indAvoidsReify a = true := by
  simp only [problemAvoidsReify, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨havRoot, havTBox⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    havKeys⟩, havCA⟩, havOA⟩, havNOA⟩, havSame⟩, havDiff⟩, havDA⟩, havNDA⟩ := hp
  intro a ha
  rw [Problem.allIndividuals, List.mem_eraseDups] at ha
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ha
  rcases ha with (((((((((hr | ⟨q, hq, hqm⟩) | ⟨k, hk, hkm⟩) | ⟨⟨x, c⟩, hca, hcm⟩) | ⟨⟨r, x, y⟩, hoa, hom⟩) | ⟨⟨r, x, y⟩, hnoa, hnom⟩) | ⟨⟨x, y⟩, hs, hsm⟩) | ⟨⟨x, y⟩, hd, hdm⟩) | ⟨⟨dp, x, l⟩, hda, rfl⟩) | ⟨⟨dp, x, l⟩, hnda, rfl⟩)
  · exact conceptInds_avoids havRoot a hr
  · rcases hqm with h1 | h2
    · exact conceptInds_avoids (havTBox q hq).1 a h1
    · exact conceptInds_avoids (havTBox q hq).2 a h2
  · exact conceptInds_avoids (havKeys k hk).1 a hkm
  · rcases List.mem_cons.mp hcm with rfl | h'
    · exact (havCA (a, c) hca).1
    · exact conceptInds_avoids (havCA (x, c) hca).2 a h'
  · rcases List.mem_cons.mp hom with rfl | h'
    · exact (havOA (r, a, y) hoa).1.2
    · rcases List.mem_singleton.mp h' with rfl; exact (havOA (r, x, a) hoa).2
  · rcases List.mem_cons.mp hnom with rfl | h'
    · exact (havNOA (r, a, y) hnoa).1.2
    · rcases List.mem_singleton.mp h' with rfl; exact (havNOA (r, x, a) hnoa).2
  · rcases List.mem_cons.mp hsm with rfl | h'
    · exact (havSame (a, y) hs).1
    · rcases List.mem_singleton.mp h' with rfl; exact (havSame (x, a) hs).2
  · rcases List.mem_cons.mp hdm with rfl | h'
    · exact (havDiff (a, y) hd).1
    · rcases List.mem_singleton.mp h' with rfl; exact (havDiff (x, a) hd).2
  · exact havDA (dp, x, l) hda
  · exact havNDA (dp, x, l) hnda

private theorem problemObjProps_avoids {p : Problem} (hp : problemAvoidsReify p = true) :
    ∀ r ∈ problemObjProps p, iriAvoidsReify r = true := by
  simp only [problemAvoidsReify, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨havRoot, havTBox⟩, havRules⟩, havChains⟩, havRef⟩, havIrr⟩, havAsym⟩, havDisj⟩,
    havKeys⟩, havCA⟩, havOA⟩, havNOA⟩, _⟩, _⟩, _⟩, _⟩ := hp
  intro r hr
  have hr' := List.mem_eraseDups.mp (List.mem_filter.mp hr).1
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hr'
  rcases hr' with (((((((((⟨c, hc, hrc⟩ | ⟨⟨r1, r2⟩, hrs, hrm⟩) | ⟨ch, hch, hcm⟩) | hrf) | hir) | has) | ⟨⟨r1, r2⟩, hdj, hdm⟩) | ⟨k, hk, hkm⟩) | ⟨⟨r0, a, b⟩, hoa, rfl⟩) | ⟨⟨r0, a, b⟩, hnoa, rfl⟩)
  · have hca : conceptAvoidsReify c = true := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
      rcases hc with rfl | ((⟨q, hq, hqm⟩ | ⟨k, hk, rfl⟩) | ⟨⟨a, c'⟩, hca, rfl⟩)
      · exact havRoot
      · rcases hqm with rfl | rfl | h'
        · exact (havTBox q hq).1
        · exact (havTBox q hq).2
        · cases h'
      · exact (havKeys k hk).1
      · exact (havCA (a, c') hca).2
    exact conceptObjProps_avoids hca r hrc
  · rcases List.mem_cons.mp hrm with rfl | hrm'
    · exact (havRules (r1, r2) hrs).1
    · rcases List.mem_singleton.mp hrm' with rfl; exact (havRules (r1, r2) hrs).2
  · rcases List.mem_cons.mp hcm with rfl | hcm'
    · exact (havChains ch hch).1
    · obtain ⟨ro, hro, rfl⟩ := List.mem_map.mp hcm'
      exact (havChains ch hch).2 ro hro
  · exact havRef r hrf
  · exact havIrr r hir
  · exact havAsym r has
  · rcases List.mem_cons.mp hdm with rfl | hdm'
    · exact (havDisj (r1, r2) hdj).1
    · rcases List.mem_singleton.mp hdm' with rfl; exact (havDisj (r1, r2) hdj).2
  · obtain ⟨ro, hro, rfl⟩ := hkm
    exact (havKeys k hk).2 ro hro
  · exact (havOA (r0, a, b) hoa).1.1
  · exact (havNOA (r0, a, b) hnoa).1.1

private theorem exists_pruned_real {atoms : List DataRange}
    (hadm : ∀ a ∈ atoms, isWiderExactAtom a = true)
    (i : Interpretation realDatatypeMap) (y : i.Data) :
    ∃ pq ∈ prunedWiderPartitions atoms, dataHolds i y (partitionRange pq.1 pq.2) := by
  have hemptyImp : ∀ (ps ns : List DataRange),
      (∀ a ∈ ps, a ∈ atoms) → (∀ a ∈ ns, a ∈ atoms) →
      (∃ a ∈ ps, a ≠ .datatype literalDatatype) →
      (∀ v : Value, evalWiderPartition ps ns v = false) →
      ¬ dataHolds i y (partitionRange ps ns) := by
    intro ps ns hps hns hnonlit hnoval hholds
    obtain ⟨a₀, ha₀, hne⟩ := hnonlit
    obtain ⟨v, rfl, hord⟩ := realEmbedded_of_nonLiteralAtom (hadm a₀ (hps a₀ ha₀)) hne
      ((dataHolds_partitionRange_iff i y ps ns).mp hholds |>.1 a₀ ha₀)
    cases v with
    | inl v =>
      have htag : v.isIrrationalWitness = false := by
        cases v <;> try rfl
        case irrational q => exact (hord q rfl).elim
      obtain ⟨hp', hn'⟩ := (dataHolds_partitionRange_iff i _ ps ns).mp hholds
      have hev : evalWiderPartition ps ns v = true := by
        refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun a ha =>
          (real_ordinary_dataHolds_iff (hadm a (hps a ha)) i v htag).mpr (hp' a ha),
          List.all_eq_true.mpr fun a ha => ?_⟩
        cases he : evalWiderAtom a v
        · rfl
        · exact (hn' a ha ((real_ordinary_dataHolds_iff (hadm a (hns a ha)) i v htag).mp he)).elim
      rw [hnoval v] at hev; cases hev
    | inr c =>
      let endpoints := (ps ++ ns).flatMap rationalEndpoints
      obtain ⟨ws, hlen, _, hw⟩ := cut_has_proxies c endpoints 1
      cases ws with
      | nil => simp at hlen
      | cons q _ =>
        obtain ⟨hqv, hc⟩ := hw q (List.mem_cons_self ..)
        obtain ⟨hp', hn'⟩ := (dataHolds_partitionRange_iff i _ ps ns).mp hholds
        have hev : evalWiderPartition ps ns (.irrational q) = true := by
          refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun a ha =>
            (evalWiderAtom_real_cut (hadm a (hps a ha)) i c q hqv fun bd hbd =>
              hc bd (List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hbd⟩)).mpr (hp' a ha),
            List.all_eq_true.mpr fun a ha => ?_⟩
          cases he : evalWiderAtom a (.irrational q)
          · rfl
          · exact (hn' a ha ((evalWiderAtom_real_cut (hadm a (hns a ha)) i c q hqv fun bd hbd =>
              hc bd (List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hbd⟩)).mp he)).elim
        rw [hnoval (.irrational q)] at hev; cases hev
  have go : ∀ (rem ps ns : List DataRange),
      (∀ a ∈ rem, a ∈ atoms) → (∀ a ∈ ps, a ∈ atoms) → (∀ a ∈ ns, a ∈ atoms) →
      (∀ a ∈ ps, dataHolds i y a) → (∀ a ∈ ns, ¬ dataHolds i y a) →
      ∃ pq ∈ prunedWiderPartitionsAux rem ps ns, dataHolds i y (partitionRange pq.1 pq.2) := by
    intro rem
    induction rem with
    | nil =>
      intro ps ns _ _ _ hps hns
      exact ⟨(ps, ns), List.mem_singleton_self _, (dataHolds_partitionRange_iff i y ps ns).mpr ⟨hps, hns⟩⟩
    | cons a rest ih =>
      intro ps ns hrem hps hns hholdP hholdN
      have haIn : a ∈ atoms := hrem a (List.mem_cons_self ..)
      by_cases ha : dataHolds i y a
      · have hcan : canAddPos a ps ns = true := by
          unfold canAddPos
          split
          · rename_i hemp
            have heq := beq_iff_eq.mp hemp
            subst heq; simp [dataHolds] at ha
          · split
            · rename_i hfam
              obtain ⟨b, hb, hbf⟩ := List.any_eq_true.mp hfam
              cases hfb : atomFamily? b with
              | none => rw [hfb] at hbf; cases hbf
              | some f1 =>
                cases hfa : atomFamily? a with
                | none => rw [hfb, hfa] at hbf; cases hbf
                | some f2 =>
                  rw [hfb, hfa] at hbf
                  have hne : f1 ≠ f2 := bne_iff_ne.mp hbf
                  have hno : ∀ v : Value, evalWiderPartition [b, a] [] v = false := by
                    intro v
                    cases hev : evalWiderPartition [b, a] [] v with
                    | false => rfl
                    | true =>
                      simp only [evalWiderPartition, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hev
                      have h1 := evalWiderAtom_family hfb hev.1
                      have h2 := evalWiderAtom_family hfa hev.2
                      exact (hne (h1.symm.trans h2)).elim
                  exact absurd ((dataHolds_partitionRange_iff i y [b, a] []).mpr
                    ⟨fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hholdP x hb; exact ha,
                     fun _ hx => by cases hx⟩)
                    (hemptyImp [b, a] [] (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hps x hb; exact haIn)
                      (fun _ hx => by cases hx) ⟨b, List.mem_cons_self .., atomFamily_ne_literal hfb⟩ hno)
            · split
              · rename_i hone
                obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hone
                cases b with
                | oneOf ls =>
                  dsimp only at hbo
                  cases hdl : decodeLiteralsList ls with
                  | none => rw [hdl] at hbo; cases hbo
                  | some vs =>
                    rw [hdl] at hbo
                    have hno : ∀ v : Value, evalWiderPartition [.oneOf ls, a] [] v = false := by
                      intro v
                      cases hev : evalWiderPartition [.oneOf ls, a] [] v with
                      | false => rfl
                      | true =>
                        simp only [evalWiderPartition, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hev
                        have hvm : v ∈ vs := by simpa [evalWiderAtom, hdl, List.contains_iff_mem] using hev.1
                        have hnf := List.all_eq_true.mp hbo v hvm
                        simp [hev.2] at hnf
                    exact absurd ((dataHolds_partitionRange_iff i y [.oneOf ls, a] []).mpr
                      ⟨fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hholdP _ hb; exact ha,
                       fun _ hx => by cases hx⟩)
                      (hemptyImp [.oneOf ls, a] [] (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hps _ hb; exact haIn)
                        (fun _ hx => by cases hx) ⟨.oneOf ls, List.mem_cons_self .., by intro h; cases h⟩ hno)
                | _ => simp at hbo
              · split
                · rename_i hint
                  have hps' : ∀ x ∈ a :: ps, x ∈ atoms := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hps x hx'
                  obtain ⟨hne, hno⟩ := intPartitionEmpty_sound
                    (fun x hx => hadm x (hps' x hx))
                    (fun x hx => hadm x (hns x hx)) hint
                  exact absurd ((dataHolds_partitionRange_iff i y (a :: ps) ns).mpr
                    ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdP x hx',
                     hholdN⟩)
                    (hemptyImp (a :: ps) ns hps' hns hne hno)
                · cases hadt : atomDatatype a with
                | none => rfl
                | some sub =>
                  dsimp only
                  split
                  · rename_i hsub
                    obtain ⟨b, hb, hbs⟩ := List.any_eq_true.mp hsub
                    cases b with
                    | datatype sup =>
                      dsimp only at hbs
                      have hneLit : a ≠ .datatype literalDatatype := by
                        intro h; subst h; simp [atomDatatype] at hadt; subst hadt
                        have : dataHolds i y (.datatype literalDatatype) := i.literalDatatypeExt y
                        have hsupEq : sup = literalDatatype := by
                          unfold isSubtypeDatatype at hbs
                          split at hbs
                          · exact (beq_iff_eq.mp ‹_›).symm
                          · split at hbs
                            · simp [datatypeFamily_literal_none] at hbs
                            · split at hbs
                              · simp [datatypeFamily_literal_none] at hbs
                              · split at hbs
                                · simp [datatypeFamily_literal_none] at hbs
                                · split at hbs
                                  · have : integerBounds literalDatatype = none := by decide
                                    simp [this] at hbs
                                  · split at hbs
                                    · simp [datatypeFamily_literal_none] at hbs
                                    · split at hbs
                                      · simp [datatypeFamily_literal_none] at hbs
                                      · split at hbs
                                        · simp [literalDatatype, xsd] at hbs
                                        · have : integerBounds literalDatatype = none := by decide
                                          simp [this] at hbs
                        subst hsupEq; exact hholdN _ hb this
                      have hno : ∀ v : Value, evalWiderPartition [a] [.datatype sup] v = false := by
                        intro v
                        cases hev : evalWiderPartition [a] [.datatype sup] v with
                        | false => rfl
                        | true =>
                          simp only [evalWiderPartition, List.all_cons, List.all_nil, Bool.and_true,
                            Bool.and_eq_true, Bool.not_eq_true'] at hev
                          have hcSub : checkValue sub v = true := by
                            cases a with
                            | datatype t =>
                              simp only [atomDatatype, Option.some.injEq] at hadt; subst hadt
                              have hne' : t ≠ literalDatatype := fun h => hneLit (congrArg DataRange.datatype h)
                              simpa [evalWiderAtom, hne'] using hev.1
                            | restriction t fs =>
                              simp only [atomDatatype, Option.some.injEq] at hadt; subst hadt
                              exact (Bool.and_eq_true_iff.mp hev.1).1
                            | _ => simp [atomDatatype] at hadt
                          have hcSup := checkValue_of_isSubtypeDatatype hbs hcSub
                          have hevSup : evalWiderAtom (.datatype sup) v = true := by
                            simp only [evalWiderAtom]
                            split
                            · rfl
                            · exact hcSup
                          rw [hevSup] at hev; exact absurd hev.2 Bool.false_ne_true.symm
                      exact absurd ((dataHolds_partitionRange_iff i y [a] [.datatype sup]).mpr
                        ⟨fun x hx => by simp at hx; subst hx; exact ha,
                         fun x hx => by simp at hx; subst hx; exact hholdN _ hb⟩)
                        (hemptyImp [a] [.datatype sup]
                          (fun x hx => by simp at hx; subst hx; exact haIn)
                          (fun x hx => by simp at hx; subst hx; exact hns _ hb)
                          ⟨a, List.mem_cons_self .., hneLit⟩ hno)
                    | _ => simp at hbs
                  · rfl
        obtain ⟨pq, hpq, hholds⟩ := ih (a :: ps) ns
          (fun x hx => hrem x (List.mem_cons_of_mem _ hx))
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hps x hx')
          hns
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdP x hx')
          hholdN
        exact ⟨pq, List.mem_append_left _ (by simp [hcan, hpq]), hholds⟩
      · have hcan : canAddNeg a ps ns = true := by
          unfold canAddNeg
          split
          · rename_i hlit
            have heq := beq_iff_eq.mp hlit
            subst heq; exact (ha (i.literalDatatypeExt y)).elim
          · split
            · rename_i hone
              obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hone
              cases b with
              | oneOf ls =>
                dsimp only at hbo
                cases hdl : decodeLiteralsList ls with
                | none => rw [hdl] at hbo; cases hbo
                | some vs =>
                  rw [hdl] at hbo
                  have hno : ∀ v : Value, evalWiderPartition [.oneOf ls] [a] v = false := by
                    intro v
                    cases hev : evalWiderPartition [.oneOf ls] [a] v with
                    | false => rfl
                    | true =>
                      simp only [evalWiderPartition, List.all_cons, List.all_nil, Bool.and_true,
                        Bool.and_eq_true, Bool.not_eq_true'] at hev
                      have hvm : v ∈ vs := by simpa [evalWiderAtom, hdl, List.contains_iff_mem] using hev.1
                      have htf := List.all_eq_true.mp hbo v hvm
                      rw [htf] at hev; exact absurd hev.2 Bool.false_ne_true.symm
                  exact absurd ((dataHolds_partitionRange_iff i y [.oneOf ls] [a]).mpr
                    ⟨fun x hx => by simp at hx; subst hx; exact hholdP _ hb,
                     fun x hx => by simp at hx; subst hx; exact ha⟩)
                    (hemptyImp [.oneOf ls] [a]
                      (fun x hx => by simp at hx; subst hx; exact hps _ hb)
                      (fun x hx => by simp at hx; subst hx; exact haIn)
                      ⟨.oneOf ls, List.mem_cons_self .., by intro h; cases h⟩ hno)
              | _ => simp at hbo
            · split
              · rename_i hint
                have hns' : ∀ x ∈ a :: ns, x ∈ atoms := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hns x hx'
                obtain ⟨hne, hno⟩ := intPartitionEmpty_sound
                  (fun x hx => hadm x (hps x hx))
                  (fun x hx => hadm x (hns' x hx)) hint
                exact absurd ((dataHolds_partitionRange_iff i y ps (a :: ns)).mpr
                  ⟨hholdP,
                   fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdN x hx'⟩)
                  (hemptyImp ps (a :: ns) hps hns' hne hno)
              · cases a with
              | datatype sup =>
                dsimp only
                split
                · rename_i hsub
                  obtain ⟨b, hb, hbs⟩ := List.any_eq_true.mp hsub
                  cases hbdt : atomDatatype b with
                  | none => rw [hbdt] at hbs; cases hbs
                  | some sub =>
                    simp only [hbdt] at hbs
                    have hneLit : b ≠ .datatype literalDatatype := by
                      intro h; subst h; simp [atomDatatype] at hbdt; subst hbdt
                      have hsupEq : sup = literalDatatype := by
                        unfold isSubtypeDatatype at hbs
                        split at hbs
                        · exact (beq_iff_eq.mp ‹_›).symm
                        · split at hbs
                          · simp [datatypeFamily_literal_none] at hbs
                          · split at hbs
                            · simp [datatypeFamily_literal_none] at hbs
                            · split at hbs
                              · simp [datatypeFamily_literal_none] at hbs
                              · split at hbs
                                · have : integerBounds literalDatatype = none := by decide
                                  simp [this] at hbs
                                · split at hbs
                                  · simp [datatypeFamily_literal_none] at hbs
                                  · split at hbs
                                    · simp [datatypeFamily_literal_none] at hbs
                                    · split at hbs
                                      · simp [literalDatatype, xsd] at hbs
                                      · have : integerBounds literalDatatype = none := by decide
                                        simp [this] at hbs
                      subst hsupEq; exact ha (i.literalDatatypeExt y)
                    have hno : ∀ v : Value, evalWiderPartition [b] [.datatype sup] v = false := by
                      intro v
                      cases hev : evalWiderPartition [b] [.datatype sup] v with
                      | false => rfl
                      | true =>
                        simp only [evalWiderPartition, List.all_cons, List.all_nil, Bool.and_true,
                          Bool.and_eq_true, Bool.not_eq_true'] at hev
                        have hcSub : checkValue sub v = true := by
                          cases b with
                          | datatype t =>
                            simp only [atomDatatype, Option.some.injEq] at hbdt; subst hbdt
                            have hne' : t ≠ literalDatatype := fun h => hneLit (congrArg DataRange.datatype h)
                            simpa [evalWiderAtom, hne'] using hev.1
                          | restriction t fs =>
                            simp only [atomDatatype, Option.some.injEq] at hbdt; subst hbdt
                            exact (Bool.and_eq_true_iff.mp hev.1).1
                          | _ => simp [atomDatatype] at hbdt
                        have hcSup := checkValue_of_isSubtypeDatatype hbs hcSub
                        have hevSup : evalWiderAtom (.datatype sup) v = true := by
                          simp only [evalWiderAtom]
                          split
                          · rfl
                          · exact hcSup
                        rw [hevSup] at hev; exact absurd hev.2 Bool.false_ne_true.symm
                    exact absurd ((dataHolds_partitionRange_iff i y [b] [.datatype sup]).mpr
                      ⟨fun x hx => by simp at hx; subst hx; exact hholdP _ hb,
                       fun x hx => by simp at hx; subst hx; exact ha⟩)
                      (hemptyImp [b] [.datatype sup]
                        (fun x hx => by simp at hx; subst hx; exact hps _ hb)
                        (fun x hx => by simp at hx; subst hx; exact haIn)
                        ⟨b, List.mem_cons_self .., hneLit⟩ hno)
                · rfl
              | _ => rfl
        obtain ⟨pq, hpq, hholds⟩ := ih ps (a :: ns)
          (fun x hx => hrem x (List.mem_cons_of_mem _ hx)) hps
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hns x hx')
          hholdP
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdN x hx')
        exact ⟨pq, List.mem_append_right _ (by simp [hcan, hpq]), hholds⟩
  exact go atoms [] [] (fun _ h => h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)

private theorem real_cover_small_cell {K : Nat} {pos neg : List DataRange}
    (hadm : widerAtomsAdmissible (pos ++ neg) = true)
    (hlt : (sampleWiderCell K pos neg).length < K)
    (hpos : ∃ a ∈ pos, a ≠ .datatype literalDatatype)
    (i : Interpretation realDatatypeMap) (y : i.Data)
    (hy : dataHolds i y (partitionRange pos neg)) :
    ∃ v ∈ sampleWiderCell K pos neg, i.embedValue (.inl v) = y := by
  obtain ⟨a₀, ha₀, hne⟩ := hpos
  have adm := List.all_eq_true.mp hadm
  obtain ⟨v, rfl, hord⟩ := realEmbedded_of_nonLiteralAtom
    (adm a₀ (List.mem_append_left _ ha₀)) hne
    ((dataHolds_partitionRange_iff i y pos neg).mp hy |>.1 a₀ ha₀)
  cases v with
  | inl v =>
    have htag : v.isIrrationalWitness = false := by
      cases v <;> try rfl
      case irrational q => exact (hord q rfl).elim
    obtain ⟨hp', hn'⟩ := (dataHolds_partitionRange_iff i _ pos neg).mp hy
    have hev : evalWiderPartition pos neg v = true := by
      refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun a ha =>
        (real_ordinary_dataHolds_iff (adm a (List.mem_append_left _ ha)) i v htag).mpr (hp' a ha),
        List.all_eq_true.mpr fun a ha => ?_⟩
      cases he : evalWiderAtom a v
      · rfl
      · exact (hn' a ha ((real_ordinary_dataHolds_iff (adm a (List.mem_append_right _ ha)) i v htag).mp he)).elim
    exact ⟨v, sampleWiderCell_complete_value_of_lt hadm hlt ⟨a₀, ha₀, hne⟩ hev, rfl⟩
  | inr c =>
    let endpoints := (pos ++ neg).flatMap rationalEndpoints
    obtain ⟨ws, hlen, hnd, hw⟩ := cut_has_proxies c endpoints K
    obtain ⟨hp', hn'⟩ := (dataHolds_partitionRange_iff i _ pos neg).mp hy
    have hsub : ∀ v ∈ ws.map Value.irrational, v ∈ sampleWiderCell K pos neg := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hqv, hc⟩ := hw q hq
      have hev : evalWiderPartition pos neg (.irrational q) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun a ha =>
          (evalWiderAtom_real_cut (adm a (List.mem_append_left _ ha)) i c q hqv fun bd hbd =>
            hc bd (List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hbd⟩)).mpr (hp' a ha),
          List.all_eq_true.mpr fun a ha => ?_⟩
        cases he : evalWiderAtom a (.irrational q)
        · rfl
        · exact (hn' a ha ((evalWiderAtom_real_cut (adm a (List.mem_append_right _ ha)) i c q hqv fun bd hbd =>
            hc bd (List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hbd⟩)).mp he)).elim
      exact sampleWiderCell_complete_value_of_lt hadm hlt ⟨a₀, ha₀, hne⟩ hev
    have hdn : (ws.map Value.irrational).Nodup :=
      hnd.map Value.irrational (fun _ _ hne' he => hne' (Value.irrational.inj he))
    have hle := StringLengthCells.length_le_of_nodup_subset hdn hsub
    simp only [List.length_map, hlen] at hle
    omega

private theorem nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact List.nodup_append.mpr ⟨ih h.2, List.nodup_cons.mpr ⟨by simp, .nil⟩, fun x hx y hy he => by
      rw [List.mem_singleton.mp hy] at he; subst he
      exact h.1 (List.mem_reverse.mp hx)⟩

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ {xs : List α} {x : α} {i k : Nat}, (x, i) ∈ xs.zipIdx k → x ∈ xs
  | [], _, _, _, h => by simp [List.zipIdx] at h
  | a :: rest, x, i, k, h => by
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx hr)

private theorem mem_zipIdx_of_mem {α : Type} :
    ∀ {xs : List α} {x : α} (k : Nat), x ∈ xs → ∃ i, (x, i) ∈ xs.zipIdx k
  | [], _, _, h => by cases h
  | a :: rest, x, k, h => by
    rcases List.mem_cons.mp h with rfl | hr
    · exact ⟨k, List.mem_cons_self ..⟩
    · obtain ⟨i, hi⟩ := mem_zipIdx_of_mem (k + 1) hr
      exact ⟨i, List.mem_cons_of_mem _ hi⟩

private theorem getElem_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (k off : Nat) (hk : k < xs.length), (xs[k], off + k) ∈ xs.zipIdx off
  | [], _, _, hk => by cases hk
  | a :: _, 0, off, _ => by simp [List.zipIdx]
  | _ :: rest, k + 1, off, hk => by
    have hk' : k < rest.length := by simp at hk; omega
    have h1 := getElem_mem_zipIdx rest k (off + 1) hk'
    have hadd : off + 1 + k = off + (k + 1) := by omega
    rw [hadd] at h1
    exact List.mem_cons_of_mem _ h1

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => .nil
  | _ :: rest, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_map f h.2⟩

private theorem buildCells_valid (litVals : List Value) (parts : List (List DataRange × List DataRange))
    (hpartsNodup : parts.Nodup) (hlitOrd : ∀ v ∈ litVals, v.isIrrationalWitness = false) :
    (buildCells litVals parts).1.Nodup ∧
    (∀ v ∈ (buildCells litVals parts).1, v.isIrrationalWitness = false) ∧
    (∀ v ∈ litVals, v ∈ (buildCells litVals parts).1) ∧
    ((buildCells litVals parts).2.map fun c => (c.pos, c.neg)).Nodup ∧
    (∀ c ∈ (buildCells litVals parts).2, (c.pos, c.neg) ∈ parts) ∧
    (∀ c ∈ (buildCells litVals parts).2, ∀ w, c.witness = some w → infWitnessValid (buildCells litVals parts).1 c.pos c.neg w = true) ∧
    (∀ pn ∈ parts,
      (∃ c ∈ (buildCells litVals parts).2, c.pos = pn.1 ∧ c.neg = pn.2) ∨
      (pn.1.all (· == .datatype literalDatatype) = false ∧
       (sampleWiderCell (finiteCellCap + 1) pn.1 pn.2).length ≤ finiteCellCap ∧
       ∀ v ∈ sampleWiderCell (finiteCellCap + 1) pn.1 pn.2, v ∈ (buildCells litVals parts).1)) := by
  let step : (List Value × List (List DataRange × List DataRange)) →
      (List DataRange × List DataRange) → (List Value × List (List DataRange × List DataRange)) :=
    fun (evs, opens) (pos, neg) =>
      if pos.all (· == .datatype literalDatatype) then
        (evs, (pos, neg) :: opens)
      else
        let raw := sampleWiderCell (finiteCellCap + 1) pos neg
        if raw.length ≤ finiteCellCap && raw.all (fun v => !v.isIrrationalWitness) then
          let fresh := raw.filter fun v => !litVals.contains v && !evs.contains v
          (evs ++ fresh, opens)
        else
          (evs, (pos, neg) :: opens)
  have hfold : ∀ (ps : List (List DataRange × List DataRange))
      (evs0 : List Value) (opens0 : List (List DataRange × List DataRange)),
      ps.Nodup → opens0.Nodup → (∀ q ∈ ps, q ∉ opens0) →
      (∀ v ∈ evs0, v.isIrrationalWitness = false) →
      (∀ pn ∈ opens0, pn ∈ parts) →
      (∀ pn ∈ ps, pn ∈ parts) →
      let (evs, opens) := ps.foldl step (evs0, opens0)
      opens.Nodup ∧
      (∀ v ∈ evs, v.isIrrationalWitness = false) ∧
      (∀ pn ∈ opens, pn ∈ parts) ∧
      (∀ pn ∈ ps, pn ∈ opens ∨
        (pn.1.all (· == .datatype literalDatatype) = false ∧
         (sampleWiderCell (finiteCellCap + 1) pn.1 pn.2).length ≤ finiteCellCap ∧
         ∀ v ∈ sampleWiderCell (finiteCellCap + 1) pn.1 pn.2, v ∈ litVals ∨ v ∈ evs)) ∧
      (∀ v ∈ evs0, v ∈ evs) ∧
      (∀ pn ∈ opens0, pn ∈ opens) := by
    intro ps
    induction ps with
    | nil =>
      intro evs0 opens0 _ hnd0 _ he0 ho0 _
      exact ⟨hnd0, he0, ho0, (fun _ h => by cases h), fun _ h => h, fun _ h => h⟩
    | cons pn rest ih =>
      intro evs0 opens0 hndP hnd0 hdisj he0 ho0 hps
      rw [List.nodup_cons] at hndP
      rcases pn with ⟨pos, neg⟩
      have hpnIn : (pos, neg) ∈ parts := hps _ (List.mem_cons_self ..)
      have hrestIn : ∀ q ∈ rest, q ∈ parts := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      have hnotIn0 : (pos, neg) ∉ opens0 := hdisj _ (List.mem_cons_self ..)
      have hdisjCons : ∀ q ∈ rest, q ∉ (pos, neg) :: opens0 := fun q hq hmem => by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact hndP.1 hq
        · exact hdisj q (List.mem_cons_of_mem _ hq) h'
      simp only [List.foldl_cons, step]
      split
      · obtain ⟨hnd', h1, h2, h3, h4, h5⟩ := ih evs0 ((pos, neg) :: opens0) hndP.2
          (List.nodup_cons.mpr ⟨hnotIn0, hnd0⟩) hdisjCons he0
          (fun q hq => by rcases List.mem_cons.mp hq with rfl | h'; exact hpnIn; exact ho0 q h') hrestIn
        refine ⟨hnd', h1, h2, fun q hq => ?_, h4, fun q hq => h5 q (List.mem_cons_of_mem _ hq)⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact .inl (h5 _ (List.mem_cons_self ..))
        · exact h3 q hq'
      · rename_i hnotLit
        split
        · rename_i hfin
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hfin
          let raw := sampleWiderCell (finiteCellCap + 1) pos neg
          let fresh := raw.filter fun v => !litVals.contains v && !evs0.contains v
          have he1 : ∀ v ∈ evs0 ++ fresh, v.isIrrationalWitness = false := by
            intro v hv
            rcases List.mem_append.mp hv with h' | h'
            · exact he0 v h'
            · exact hfin.2 v (List.mem_filter.mp h').1
          obtain ⟨hnd', h1, h2, h3, h4, h5⟩ := ih (evs0 ++ fresh) opens0 hndP.2 hnd0
            (fun q hq => hdisj q (List.mem_cons_of_mem _ hq)) he1 ho0 hrestIn
          refine ⟨hnd', h1, h2, fun q hq => ?_, fun v hv => h4 v (List.mem_append_left _ hv), h5⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · right
            refine ⟨Bool.eq_false_iff.mpr hnotLit, hfin.1, fun v hv => ?_⟩
            by_cases hlv : v ∈ litVals
            · exact .inl hlv
            · by_cases hev0 : v ∈ evs0
              · exact .inr (h4 v (List.mem_append_left _ hev0))
              · exact .inr (h4 v (List.mem_append_right _ (List.mem_filter.mpr
                  ⟨hv, by simp [hlv, hev0]⟩)))
          · exact h3 q hq'
        · obtain ⟨hnd', h1, h2, h3, h4, h5⟩ := ih evs0 ((pos, neg) :: opens0) hndP.2
            (List.nodup_cons.mpr ⟨hnotIn0, hnd0⟩) hdisjCons he0
            (fun q hq => by rcases List.mem_cons.mp hq with rfl | h'; exact hpnIn; exact ho0 q h') hrestIn
          refine ⟨hnd', h1, h2, fun q hq => ?_, h4, fun q hq => h5 q (List.mem_cons_of_mem _ hq)⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact .inl (h5 _ (List.mem_cons_self ..))
          · exact h3 q hq'
  obtain ⟨hopensNodup, hevsOrd, hopensIn, hpartsCov, _, _⟩ :=
    hfold parts [] [] hpartsNodup .nil (fun _ _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => h)
  have hmapParts : ∀ (xs : List (List DataRange × List DataRange)) (k : Nat) (cv : List Value),
      ((xs.zipIdx k).map fun ((pos, neg), idx) =>
        ({ idx := idx, pos := pos, neg := neg, witness := findInfWitness cv pos neg } : OpenCell)).map
          (fun c => (c.pos, c.neg)) = xs := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih => intro k cv; rcases x with ⟨pos, neg⟩; simp [List.zipIdx, ih]
  unfold buildCells
  dsimp only
  refine ⟨nodup_eraseDups_list _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [List.mem_eraseDups, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact hlitOrd v h1
    · exact hevsOrd v h2
  · intro v hv
    exact List.mem_eraseDups.mpr (List.mem_append_left _ hv)
  · rw [hmapParts _ 0 _]; exact nodup_reverse hopensNodup
  · intro c hc
    obtain ⟨⟨⟨pos, neg⟩, idx⟩, hmem, rfl⟩ := List.mem_map.mp hc
    exact hopensIn (pos, neg) (List.mem_reverse.mp (mem_of_mem_zipIdx hmem))
  · intro c hc w hw
    obtain ⟨⟨⟨pos, neg⟩, idx⟩, _, rfl⟩ := List.mem_map.mp hc
    exact List.find?_some hw
  · intro pn hpn
    rcases hpartsCov pn hpn with hopen | ⟨hnotLit, hlenLe, hcov⟩
    · left
      have hrev : pn ∈ (parts.foldl step ([], [])).2.reverse := List.mem_reverse.mpr hopen
      obtain ⟨idx, hzip⟩ := mem_zipIdx_of_mem 0 hrev
      exact ⟨_, List.mem_map.mpr ⟨(pn, idx), hzip, rfl⟩, rfl, rfl⟩
    · right
      exact ⟨hnotLit, hlenLe, fun v hv => List.mem_eraseDups.mpr (List.mem_append.mpr (hcov v hv))⟩

private theorem buildFreeReifyEnc_valid {p : Problem} {enc : FreeReifyEnc}
    (h : buildFreeReifyEnc p = some enc) : ValidReifyEnc p enc := by
  unfold buildFreeReifyEnc at h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hdp hkeys hrules hchains havoid hatoms hfree hlits hdist
  cases h
  simp only [Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_false_iff,
    Bool.not_eq_false', List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hdp hkeys hrules hchains havoid hatoms hlits hdist
  let lits := problemAllLits p
  let builtinAtoms := (p.allDataAtoms.filter isBuiltinNonLitAtom).eraseDups
  let litVals := (lits.filterMap decodeLiteral).eraseDups
  let parts := (prunedWiderPartitions builtinAtoms).filter fun (_, neg) =>
    !neg.contains (.datatype literalDatatype)
  have hbuiltinWider : ∀ a ∈ builtinAtoms, isWiderExactAtom a = true := by
    intro a ha
    rw [List.mem_eraseDups, List.mem_filter] at ha
    cases a <;> simp [isBuiltinNonLitAtom] at ha <;> first | exact ha.2.2 | exact ha.2
  have hpartsNodup : parts.Nodup :=
    List.Nodup.sublist List.filter_sublist (prunedWiderPartitions_nodup (nodup_eraseDups_list _))
  have hlitOrd : ∀ v ∈ litVals, v.isIrrationalWitness = false := by
    intro v hv
    obtain ⟨l, _, hdl⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hv)
    exact decodeLiteral_not_witness hdl
  have hbcValid := buildCells_valid litVals parts hpartsNodup hlitOrd
  change ValidReifyEnc p
    { lits := lits, builtinAtoms := builtinAtoms,
      freeDTs := (p.allDataAtoms.filterMap fun | .datatype t => if t != literalDatatype && !supportedDatatype t then some t else none | _ => none).eraseDups,
      objProps := problemObjProps p, dataProps := p.allDataProps,
      concreteVals := (buildCells litVals parts).1, openCells := (buildCells litVals parts).2 }
  have hdist1 : allDistinct ((List.range (buildCells litVals parts).1.length).map valInd) = true := hdist.1
  have hdist2 : allDistinct ((buildCells litVals parts).2.map fun c => cellCls c.idx) = true := hdist.2
  generalize hbc : buildCells litVals parts = bc at hbcValid hdist1 hdist2 ⊢
  rcases bc with ⟨cv, ocs⟩
  obtain ⟨hcvNd, hcvOrd, hlitSub, hocsNd, hocsIn, hocsWit, hpartsCov⟩ := hbcValid
  refine {
    noTopBotDP := fun dp hdp' => by have := hdp dp hdp'; exact ⟨this.1, this.2⟩
    noDataKeys := fun k hk => List.isEmpty_iff.mp (hkeys k hk)
    noTopRules := hrules
    noTopChains := hchains
    avoidsReify := havoid
    atomsAdmissible := fun a ha => (Bool.or_eq_true _ _).mp (hatoms a ha)
    litsEq := rfl
    litsDecode := hlits
    builtinEq := rfl
    objPropsEq := rfl
    dataPropsEq := rfl
    valsNodup := hcvNd
    valsOrdinary := hcvOrd
    litsInVals := fun l hl v hv => hlitSub v (List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨l, hl, hv⟩))
    valNamesNodup := allDistinct_nodup _ hdist1
    cellNamesNodup := allDistinct_nodup _ hdist2
    cellsPartsNodup := hocsNd
    cellsInParts := fun c hc => by
      have h3 := List.mem_filter.mp (hocsIn c hc)
      exact ⟨h3.1, by simpa using h3.2⟩
    cellsWitnessValid := hocsWit
    dataCovered := fun i y => by
      obtain ⟨⟨pos, neg⟩, hpMem, hholds⟩ := exists_pruned_real hbuiltinWider i y
      have hnoLit : neg.contains (.datatype literalDatatype) = false := by
        cases hc : neg.contains (.datatype literalDatatype) with
        | false => rfl
        | true =>
          exfalso
          have := (dataHolds_partitionRange_iff i y pos neg).mp hholds |>.2 _ (List.contains_iff_mem.mp hc)
          exact this (i.literalDatatypeExt y)
      have hpnIn : (pos, neg) ∈ parts :=
        List.mem_filter.mpr ⟨hpMem, by simp [List.contains_iff_mem] at hnoLit; simp [hnoLit]⟩
      rcases hpartsCov (pos, neg) hpnIn with ⟨oc, hoc, hposEq, hnegEq⟩ | ⟨hnotAllLit, hlenLe, hvalsCov⟩
      · right; exact ⟨oc, hoc, by rw [hposEq, hnegEq]; exact hholds⟩
      · left
        have hposNonLit : ∃ a ∈ pos, a ≠ .datatype literalDatatype := by
          have : ¬ pos.all (· == .datatype literalDatatype) = true := by simp [hnotAllLit]
          rw [List.all_eq_true] at this
          obtain ⟨a, ha⟩ := Classical.not_forall.mp this
          have ⟨ham, hna⟩ := Classical.not_imp.mp ha
          exact ⟨a, ham, fun he => hna (by simp [he])⟩
        obtain ⟨hpSub, hnSub, _, _⟩ := prunedWiderPartitions_mem_sub hpMem
        have hadmPN : widerAtomsAdmissible (pos ++ neg) = true := by
          refine List.all_eq_true.mpr fun a ha => ?_
          rcases List.mem_append.mp ha with h1 | h2
          · exact hbuiltinWider a (hpSub a h1)
          · exact hbuiltinWider a (hnSub a h2)
        obtain ⟨v, hvMem, hvy⟩ := real_cover_small_cell hadmPN (Nat.lt_succ_of_le hlenLe) hposNonLit i y hholds
        have hvIn : v ∈ cv := hvalsCov v hvMem
        exact ⟨idxOfList _ v, idxOfList_lt hvIn, by rw [getElem_idxOfList hvIn]; exact hvy.symm⟩ }

private theorem promoteCell_valid {p : Problem} {enc enc' : FreeReifyEnc} {c : OpenCell}
    {m : SROIQDModel} {freshVals : List Value}
    (hv : ValidReifyEnc p enc) (hc : c ∈ enc.openCells)
    (hchk : checkBoundedCell enc m c = some (.inl freshVals))
    (hprom : promoteCell enc c freshVals = some enc') : ValidReifyEnc p enc' := by
  unfold checkBoundedCell at hchk
  dsimp only at hchk
  split at hchk; · cases hchk
  split at hchk; · cases hchk
  split at hchk
  · rename_i _ _ hfin
    cases hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.any_eq_true, bne_iff_ne] at hfin
    unfold promoteCell at hprom
    dsimp only at hprom
    split at hprom; · cases hprom
    rename_i hdist
    cases hprom
    simp only [Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_false_iff,
      Bool.not_eq_false'] at hdist
    let need := countCellWorlds m c
    let cap := need + enc.concreteVals.length
    let raw := sampleWiderCell (cap + 1) c.pos c.neg
    let fresh := raw.filter fun v => !enc.concreteVals.contains v
    have hpartsRem : ∀ (xs : List OpenCell) (k : Nat),
        ((xs.zipIdx k).map fun (c', _) => (c'.pos, c'.neg)) = xs.map fun c' => (c'.pos, c'.neg) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x rest ih => intro k; simp [List.zipIdx, ih]
    have hndRem : (((enc.openCells.filter fun c' => c'.idx != c.idx).zipIdx.map fun (c', idx) =>
        let w? := match c'.witness with
          | some w => if infWitnessValid (enc.concreteVals ++ fresh).eraseDups c'.pos c'.neg w then some w
              else findInfWitness (enc.concreteVals ++ fresh).eraseDups c'.pos c'.neg
          | none => findInfWitness (enc.concreteVals ++ fresh).eraseDups c'.pos c'.neg
        ({ c' with idx := idx, witness := w? } : OpenCell)).map fun c' => (c'.pos, c'.neg)).Nodup := by
      have h1 : (((enc.openCells.filter fun c' => c'.idx != c.idx).zipIdx.map fun (c', idx) =>
          let w? := match c'.witness with
            | some w => if infWitnessValid (enc.concreteVals ++ fresh).eraseDups c'.pos c'.neg w then some w
                else findInfWitness (enc.concreteVals ++ fresh).eraseDups c'.pos c'.neg
            | none => findInfWitness (enc.concreteVals ++ fresh).eraseDups c'.pos c'.neg
          ({ c' with idx := idx, witness := w? } : OpenCell)).map fun c' => (c'.pos, c'.neg)) =
          (enc.openCells.filter fun c' => c'.idx != c.idx).map fun c' => (c'.pos, c'.neg) := by
        rw [List.map_map]; simp only [Function.comp_def]
        exact hpartsRem (enc.openCells.filter fun c' => c'.idx != c.idx) 0
      rw [h1]
      exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hv.cellsPartsNodup
    refine {
      noTopBotDP := hv.noTopBotDP
      noDataKeys := hv.noDataKeys
      noTopRules := hv.noTopRules
      noTopChains := hv.noTopChains
      avoidsReify := hv.avoidsReify
      atomsAdmissible := hv.atomsAdmissible
      litsEq := hv.litsEq
      litsDecode := hv.litsDecode
      builtinEq := hv.builtinEq
      objPropsEq := hv.objPropsEq
      dataPropsEq := hv.dataPropsEq
      valsNodup := nodup_eraseDups_list _
      valsOrdinary := fun v hv' => by
        rw [List.mem_eraseDups, List.mem_append] at hv'
        rcases hv' with h1 | h2
        · exact hv.valsOrdinary v h1
        · exact hfin.1.2 v (List.mem_filter.mp h2).1
      litsInVals := fun l hl v hv' =>
        List.mem_eraseDups.mpr (List.mem_append_left _ (hv.litsInVals l hl v hv'))
      valNamesNodup := allDistinct_nodup _ hdist.1
      cellNamesNodup := allDistinct_nodup _ hdist.2
      cellsPartsNodup := hndRem
      cellsInParts := fun c' hc' => by
        obtain ⟨⟨c0, idx⟩, hmem, rfl⟩ := List.mem_map.mp hc'
        have h0 := List.mem_filter.mp (mem_of_mem_zipIdx hmem)
        exact hv.cellsInParts c0 h0.1
      cellsWitnessValid := fun c' hc' w hw => by
        obtain ⟨⟨c0, idx⟩, _, rfl⟩ := List.mem_map.mp hc'
        dsimp only at hw
        cases hc0w : c0.witness with
        | none => simp only [hc0w] at hw; exact List.find?_some hw
        | some w0 =>
          simp only [hc0w] at hw
          split at hw
          · rename_i hval; cases hw; exact hval
          · exact List.find?_some hw
      dataCovered := fun i y => by
        rcases hv.dataCovered i y with ⟨k, hk, hyeq⟩ | ⟨c0, hc0, hholds⟩
        · left
          have hmem : enc.concreteVals[k] ∈ (enc.concreteVals ++ fresh).eraseDups :=
            List.mem_eraseDups.mpr (List.mem_append_left _ (List.getElem_mem hk))
          exact ⟨idxOfList _ _, idxOfList_lt hmem, by rw [getElem_idxOfList hmem]; exact hyeq⟩
        · by_cases hidx : c0.idx = c.idx
          · have hce : c0 = c := hv.cell_eq_of_cls hc0 hc (by rw [hidx])
            subst c0
            left
            obtain ⟨hpW, hnW⟩ := hv.cell_atoms_wider hc
            have hadmPN : widerAtomsAdmissible (c.pos ++ c.neg) = true := by
              refine List.all_eq_true.mpr fun a ha => ?_
              rcases List.mem_append.mp ha with h1 | h2
              · exact hpW a h1
              · exact hnW a h2
            obtain ⟨v, hvMem, hvy⟩ := real_cover_small_cell hadmPN (Nat.lt_succ_of_le hfin.1.1) hfin.2 i y hholds
            have hvIn : v ∈ (enc.concreteVals ++ fresh).eraseDups := by
              rw [List.mem_eraseDups, List.mem_append]
              by_cases h1 : v ∈ enc.concreteVals
              · exact .inl h1
              · exact .inr (List.mem_filter.mpr ⟨hvMem, by simp [h1]⟩)
            exact ⟨idxOfList _ v, idxOfList_lt hvIn, by rw [getElem_idxOfList hvIn]; exact hvy.symm⟩
          · right
            have hfilt : c0 ∈ enc.openCells.filter (fun c' => c'.idx != c.idx) :=
              List.mem_filter.mpr ⟨hc0, bne_iff_ne.mpr hidx⟩
            obtain ⟨idx, hzip⟩ := mem_zipIdx_of_mem 0 hfilt
            exact ⟨_, List.mem_map.mpr ⟨(c0, idx), hzip, rfl⟩, hholds⟩ }
  · cases hchk

/-! ## 5. Forward soundness: `p.SatWith realDatatypeMap → (enc.reifyProblem p).Sat` -/

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ a1 ∈ xs, ∀ a2 ∈ xs, f a1 = f a2 → a1 = a2) → (xs.map f).Nodup
  | [], _, _ => .nil
  | a :: rest, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj_on hnd.2 fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    have heq := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hba
    subst heq; exact hnd.1 hb

private theorem atLeast_bij {α β : Type} {n : Nat} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (hinj : ∀ a1 a2, P a1 → P a2 → f a1 = f a2 → a1 = a2)
    (himg : ∀ a, P a → Q (f a)) (hsurj : ∀ b, Q b → ∃ a, P a ∧ f a = b) :
    AtLeast n P ↔ AtLeast n Q := by
  constructor
  · rintro ⟨xs, hlen, hnd, hP⟩
    refine ⟨xs.map f, by simp [hlen], ?_, fun b hb => ?_⟩
    · exact nodup_map_of_inj_on hnd fun a1 ha1 a2 ha2 heq =>
        hinj a1 a2 (hP a1 ha1) (hP a2 ha2) heq
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact himg a (hP a ha)
  · classical
    rintro ⟨ys, hlen, hnd, hQ⟩
    let g : β → Option α := fun b => if h : Q b then some (Classical.choose (hsurj b h)) else none
    have hgspec : ∀ b, (hb : Q b) → ∃ a, g b = some a ∧ P a ∧ f a = b := fun b hb =>
      ⟨Classical.choose (hsurj b hb), by simp [g, hb], Classical.choose_spec (hsurj b hb)⟩
    let xs := ys.filterMap g
    have hxs_len : xs.length = ys.length := by
      clear hlen hnd
      induction ys with
      | nil => rfl
      | cons y rest ih =>
        obtain ⟨a, hgy, _, _⟩ := hgspec y (hQ y (List.mem_cons_self ..))
        simp only [xs, List.filterMap_cons, hgy, List.length_cons]
        exact congrArg (· + 1) (ih (fun b hb => hQ b (List.mem_cons_of_mem _ hb)))
    have hxs_nodup : xs.Nodup := by
      clear hlen hxs_len
      induction ys with
      | nil => exact .nil
      | cons y rest ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨a, hgy, _, hfa⟩ := hgspec y (hQ y (List.mem_cons_self ..))
        simp only [xs, List.filterMap_cons, hgy, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2 (fun b hb => hQ b (List.mem_cons_of_mem _ hb))⟩
        obtain ⟨y', hy', hgy'⟩ := List.mem_filterMap.mp hmem
        obtain ⟨a', hgy'', _, hfa'⟩ := hgspec y' (hQ y' (List.mem_cons_of_mem _ hy'))
        rw [hgy''] at hgy'; cases hgy'
        have hyEq : y = y' := hfa.symm.trans hfa'
        exact hnd.1 (hyEq ▸ hy')
    refine ⟨xs, hxs_len.trans hlen, hxs_nodup, fun a ha => ?_⟩
    obtain ⟨y, hy, hgy⟩ := List.mem_filterMap.mp ha
    obtain ⟨a', hgy', ha'P, _⟩ := hgspec y (hQ y hy)
    rw [hgy'] at hgy; cases hgy; exact ha'P

private theorem reifyProblem_sat_fwd {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc)
    (hsat : p.SatWith realDatatypeMap) : (enc.reifyProblem p).Sat := by
  classical
  obtain ⟨i, hm, x₀, _⟩ := hsat
  let xNamed : i.Object := i.individuals (.named "")
  have hxNamed : i.named xNamed := i.namedIndividual ""
  let valIdxMap (a : IRI) : Option Nat :=
    (List.range enc.concreteVals.length).find? fun k => valInd k == a
  let cellIdxMap (c : IRI) : Option OpenCell :=
    enc.openCells.find? fun oc => cellCls oc.idx == c
  let isValData (y : i.Data) : Prop :=
    ∃ k, ∃ hk : k < enc.concreteVals.length, y = i.embedValue (.inl enc.concreteVals[k])
  let dtTag := reifyPrefix ++ "dt:"
  let dpTag := reifyPrefix ++ "dp:"
  let j : Interpretation datatypeMap := {
    Object := Sum i.Object i.Data
    objectNonempty := ⟨.inl x₀⟩
    Data := Value
    dataNonempty := ⟨.boolean false⟩
    embedValue := id
    embedValue_injective := fun h => h
    classes := fun c u =>
      if c = thing then True
      else if c = nothing then False
      else if c = objCls then match u with | .inl _ => True | .inr _ => False
      else if c = dataCls then match u with | .inl _ => False | .inr _ => True
      else match cellIdxMap c with
      | some oc => match u with
        | .inl _ => False
        | .inr y => ¬ isValData y ∧ dataHolds i y (partitionRange oc.pos oc.neg)
      | none =>
        if dtTag.toList.isPrefixOf c.toList then
          match u with
          | .inl _ => False
          | .inr y => i.datatypes (String.ofList (c.toList.drop dtTag.toList.length)) y
        else
          match u with
          | .inl x => i.classes c x
          | .inr _ => False
    objectProperties := fun r u v =>
      if r = topObjectProperty then True
      else if r = bottomObjectProperty then False
      else if dpTag.toList.isPrefixOf r.toList then
        match u, v with
        | .inl x, .inr y => i.dataProperties (String.ofList (r.toList.drop dpTag.toList.length)) x y
        | _, _ => False
      else
        match u, v with
        | .inl x1, .inl x2 => i.objectProperties r x1 x2
        | .inr y1, .inr y2 => y1 = y2 ∧ ∀ x : i.Object, i.objectProperties r x x
        | _, _ => False
    dataProperties := fun dp _ _ => if dp = topDataProperty then True else False
    individuals := fun ind =>
      match ind with
      | .named a =>
        if a = objWit then .inl xNamed
        else match valIdxMap a with
        | some k =>
          if hk : k < enc.concreteVals.length then .inr (i.embedValue (.inl enc.concreteVals[k]))
          else .inl xNamed
        | none => .inl (i.individuals (.named a))
      | .anonymous doc key => .inl (i.individuals (.anonymous doc key))
    datatypes := fun t v => if t = literalDatatype then True else valueSpace t v
    literalValue := fun l => (decodeLiteral l).getD (.boolean false)
    lexicalAgreement := fun l v h => by simp [datatypeMap] at h; simp [h, Option.getD]; rfl
    named := fun u => match u with
      | .inl x => i.named x
      | .inr y => isValData y
    namedIndividual := fun a => by
      dsimp only
      by_cases hw : a = objWit
      · simp [hw, hxNamed]
      · simp only [hw, ↓reduceIte]
        cases valIdxMap a with
        | none => exact i.namedIndividual a
        | some k =>
          by_cases hk : k < enc.concreteVals.length
          · simp only [hk, ↓reduceDIte]; exact ⟨k, hk, rfl⟩
          · simp only [hk, ↓reduceDIte]; exact hxNamed
    thingExt := fun _ => by simp
    nothingExt := fun _ => by simp [thing, nothing]
    topObjectExt := fun _ _ => by simp
    bottomObjectExt := fun _ _ => by simp [topObjectProperty, bottomObjectProperty]
    topDataExt := fun _ _ => by simp
    bottomDataExt := fun _ _ => by simp [topDataProperty, bottomDataProperty]
    literalDatatypeExt := fun _ => by simp
    datatypeAgreement := fun t ht y => by
      have hnl : t ≠ literalDatatype := fun he => by subst he; exact datatypeMap.literal_not_builtin ht
      simp [hnl, datatypeMap] }
  have hobj_ne_t : objCls ≠ thing := reify_ne_thing "obj"
  have hobj_ne_n : objCls ≠ nothing := reify_ne_nothing "obj"
  have hdata_ne_t : dataCls ≠ thing := reify_ne_thing "data"
  have hdata_ne_n : dataCls ≠ nothing := reify_ne_nothing "data"
  have hobj_inl : ∀ x, j.classes objCls (.inl x) := fun x => by
    simp only [j, hobj_ne_t, hobj_ne_n, ↓reduceIte]
  have hobj_inr : ∀ y, ¬ j.classes objCls (.inr y) := fun y => by
    simp only [j, hobj_ne_t, hobj_ne_n, ↓reduceIte]; exact id
  have hdata_inl : ∀ x, ¬ j.classes dataCls (.inl x) := fun x => by
    simp only [j, hdata_ne_t, hdata_ne_n, objCls_ne_dataCls.symm, ↓reduceIte]; exact id
  have hdata_inr : ∀ y, j.classes dataCls (.inr y) := fun y => by
    simp only [j, hdata_ne_t, hdata_ne_n, objCls_ne_dataCls.symm, ↓reduceIte]
  have hnoDP : ∀ r, iriAvoidsReify r = true → dpTag.toList.isPrefixOf r.toList = false :=
    fun r hr => avoids_no_subtag r "dp:" hr
  have hvalIdx : ∀ k (hk : k < enc.concreteVals.length), valIdxMap (valInd k) = some k := by
    intro k hk
    cases hfind : valIdxMap (valInd k) with
    | none =>
      exfalso; have := List.find?_eq_none.mp hfind k (List.mem_range.mpr hk); simp at this
    | some k' =>
      dsimp only [valIdxMap] at hfind
      have hm1 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hpred := List.find?_some hfind
      rw [hv.valInd_inj hm1 hk (beq_iff_eq.mp hpred)]
  have hval_ind : ∀ k (hk : k < enc.concreteVals.length),
      j.individuals (.named (valInd k)) = .inr (i.embedValue (.inl enc.concreteVals[k])) := by
    intro k hk; simp [j, valInd_ne_objWit k, hvalIdx k hk, hk]
  have horig_ind : ∀ a, indAvoidsReify a = true → j.individuals a = .inl (i.individuals a) := by
    intro a ha
    cases a with
    | anonymous _ _ => rfl
    | named nm =>
      have hneWit : nm ≠ objWit := iriAvoidsReify_ne nm "wit" ha
      have hnoVal : valIdxMap nm = none := by
        apply List.find?_eq_none.mpr; intro k _
        simpa [valInd, String.append_assoc] using (iriAvoidsReify_ne nm ("val:" ++ toString k) ha).symm
      change (if nm = objWit then _ else match valIdxMap nm with | some _ => _ | none => _) = _
      simp only [hneWit, hnoVal, ↓reduceIte]
  have hcellMap : ∀ oc ∈ enc.openCells, cellIdxMap (cellCls oc.idx) = some oc := by
    intro oc hoc
    cases hfind : cellIdxMap (cellCls oc.idx) with
    | none => exfalso; have := List.find?_eq_none.mp hfind oc hoc; simp at this
    | some oc' =>
      dsimp only [cellIdxMap] at hfind
      have hmem' := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      rw [hv.cell_eq_of_cls hmem' hoc (beq_iff_eq.mp hpred)]
  have hcell_inr : ∀ oc ∈ enc.openCells, ∀ y,
      j.classes (cellCls oc.idx) (.inr y) ↔ ¬ isValData y ∧ dataHolds i y (partitionRange oc.pos oc.neg) := by
    intro oc hoc y
    have hct : cellCls oc.idx ≠ thing := reify_ne_thing ("cell:" ++ toString oc.idx)
    have hcn : cellCls oc.idx ≠ nothing := reify_ne_nothing ("cell:" ++ toString oc.idx)
    simp only [j, hct, hcn, (objCls_ne_cellCls _).symm, (dataCls_ne_cellCls _).symm,
      hcellMap oc hoc, ↓reduceIte]
  have hcell_inl : ∀ oc ∈ enc.openCells, ∀ x, ¬ j.classes (cellCls oc.idx) (.inl x) := by
    intro oc hoc x
    have hct : cellCls oc.idx ≠ thing := reify_ne_thing ("cell:" ++ toString oc.idx)
    have hcn : cellCls oc.idx ≠ nothing := reify_ne_nothing ("cell:" ++ toString oc.idx)
    simp only [j, hct, hcn, (objCls_ne_cellCls _).symm, (dataCls_ne_cellCls _).symm,
      hcellMap oc hoc, ↓reduceIte]; exact id
  have hdt_inr : ∀ t y, j.classes (dtCls t) (.inr y) ↔ i.datatypes t y := by
    intro t y
    have hnoCell : cellIdxMap (dtCls t) = none := by
      apply List.find?_eq_none.mpr; intro oc _
      simpa using (dtCls_ne_cellCls t oc.idx).symm
    have hsw : dtTag.toList.isPrefixOf (dtCls t).toList = true := by
      have : dtCls t = dtTag ++ t := by simp only [dtCls, dtTag, String.append_assoc]
      rw [this]; exact str_prefix_append dtTag t
    have hdrop : String.ofList ((dtCls t).toList.drop dtTag.toList.length) = t := by
      have : dtCls t = dtTag ++ t := by simp only [dtCls, dtTag, String.append_assoc]
      rw [this]; exact drop_prefix_str dtTag t
    have hdt : dtCls t ≠ thing := reify_ne_thing ("dt:" ++ t)
    have hdn : dtCls t ≠ nothing := reify_ne_nothing ("dt:" ++ t)
    simp only [j, hdt, hdn, (objCls_ne_dtCls t).symm, (dataCls_ne_dtCls t).symm,
      hnoCell, hsw, hdrop, ↓reduceIte]
  have hdp_rel : ∀ dp u v,
      j.objectProperties (dpProp dp) u v ↔ ∃ x y, u = .inl x ∧ v = .inr y ∧ i.dataProperties dp x y := by
    intro dp u v
    have hsw : dpTag.toList.isPrefixOf (dpProp dp).toList = true := by
      have : dpProp dp = dpTag ++ dp := by simp only [dpProp, dpTag, String.append_assoc]
      rw [this]; exact str_prefix_append dpTag dp
    have hdrop : String.ofList ((dpProp dp).toList.drop dpTag.toList.length) = dp := by
      have : dpProp dp = dpTag ++ dp := by simp only [dpProp, dpTag, String.append_assoc]
      rw [this]; exact drop_prefix_str dpTag dp
    have hpt : dpProp dp ≠ topObjectProperty := reify_ne_topObj ("dp:" ++ dp)
    have hpb : dpProp dp ≠ bottomObjectProperty := reify_ne_botObj ("dp:" ++ dp)
    simp only [j, hpt, hpb, hsw, hdrop, ↓reduceIte]
    cases u <;> cases v <;> simp
  have horig_cls : ∀ c, iriAvoidsReify c = true → ∀ x, j.classes c (.inl x) ↔ i.classes c x := by
    intro c hc x
    by_cases ht : c = thing
    · subst ht; simp [j, i.thingExt]
    by_cases hn : c = nothing
    · subst hn; simp [j, ht, i.nothingExt]
    have hnoObj : c ≠ objCls := iriAvoidsReify_ne c "obj" hc
    have hnoData : c ≠ dataCls := iriAvoidsReify_ne c "data" hc
    have hnoCell : cellIdxMap c = none := by
      apply List.find?_eq_none.mpr; intro oc _
      simpa [cellCls, String.append_assoc] using (iriAvoidsReify_ne c ("cell:" ++ toString oc.idx) hc).symm
    have hnoDT : dtTag.toList.isPrefixOf c.toList = false := avoids_no_subtag c "dt:" hc
    simp only [j, ht, hn, hnoObj, hnoData, hnoCell, hnoDT, Bool.false_eq_true, ↓reduceIte]
  have horig_prop : ∀ r, iriAvoidsReify r = true →
      (∀ x1 x2, j.objectProperties r (.inl x1) (.inl x2) ↔ i.objectProperties r x1 x2) ∧
      (r ≠ topObjectProperty → ∀ x y, ¬ j.objectProperties r (.inl x) (.inr y) ∧
        ¬ j.objectProperties r (.inr y) (.inl x)) := by
    intro r hr
    have hnoDPr : dpTag.toList.isPrefixOf r.toList = false := hnoDP r hr
    refine ⟨fun x1 x2 => ?_, fun hnt x y => ?_⟩
    · by_cases ht : r = topObjectProperty
      · subst ht; simp [j, i.topObjectExt]
      by_cases hb : r = bottomObjectProperty
      · subst hb; simp [j, ht, i.bottomObjectExt]
      simp only [j, ht, hb, hnoDPr, Bool.false_eq_true, ↓reduceIte]
    · by_cases hb : r = bottomObjectProperty
      · subst hb; dsimp only [j]; simp [hnt]
      · simp only [j, hnt, hb, hnoDPr, Bool.false_eq_true, ↓reduceIte]; exact ⟨id, id⟩
  have hencBuiltin : ∀ (a : DataRange) (ha : a ∈ enc.builtinAtoms) (b : Bool) (y : i.Data),
      holds j (.inr y) (enc.encodeBuiltinAtom b a) ↔ (if b then dataHolds i y a else ¬ dataHolds i y a) := by
    intro a ha b y
    have haAtom : (∀ a' ∈ atomsOfDataRange a, a' = a) ∧
        (∀ ps : List DataRange, evalOnPartition ps a = ps.contains a) := by
      cases a with
      | datatype _ | restriction _ _ | oneOf _ =>
        exact ⟨fun _ h => List.mem_singleton.mp h, fun _ => rfl⟩
      | _ =>
        have hbw := hv.builtinAtoms_wider _ ha
        simp [isWiderExactAtom, base_isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom] at hbw
    unfold FreeReifyEnc.encodeBuiltinAtom
    rw [disjList_holds_iff]
    constructor
    · rintro ⟨c, hc, hhold⟩
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨⟨v, k⟩, hkv, hcEq⟩ := List.mem_filterMap.mp h1
        dsimp only at hcEq
        split at hcEq
        · rename_i hev; cases hcEq
          have hget : enc.concreteVals[k]? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp hkv
          obtain ⟨hklt, hvget⟩ := List.getElem?_eq_some_iff.mp hget
          simp only [holds, hval_ind k hklt] at hhold
          have hy := Sum.inr.inj hhold
          subst hvget; rw [hy]
          have hiff := real_ordinary_dataHolds_iff (hv.builtinAtoms_wider a ha) i _ (hv.valsOrdinary _ (List.getElem_mem hklt))
          cases b <;> simp [← hiff, beq_iff_eq.mp hev]
        · cases hcEq
      · obtain ⟨oc, hoc, hcEq⟩ := List.mem_filterMap.mp h2
        split at hcEq
        · rename_i hposEq; cases hcEq
          simp only [holds] at hhold
          have ⟨_, hpart⟩ := (hcell_inr oc hoc y).mp hhold
          have hev := evalOnPartition_iff_pruned (hv.cellsInParts oc hoc).1 hpart (d := a)
            (fun a' ha' => by rw [haAtom.1 a' ha']; exact ha)
          rw [haAtom.2 oc.pos] at hev
          have hpe := beq_iff_eq.mp hposEq
          cases b <;> simp only [← hev, hpe, Bool.false_eq_true, ↓reduceIte, not_false_eq_true]
        · cases hcEq
    · intro hgoal
      by_cases hval : isValData y
      · obtain ⟨k, hk, hyeq⟩ := hval
        have hiff := real_ordinary_dataHolds_iff (hv.builtinAtoms_wider a ha) i _ (hv.valsOrdinary _ (List.getElem_mem hk))
        have hev : evalWiderAtom a enc.concreteVals[k] = b := by
          rw [hyeq] at hgoal
          cases b with
          | true => exact hiff.mpr hgoal
          | false =>
            cases he : evalWiderAtom a enc.concreteVals[k]
            · rfl
            · exact (hgoal (hiff.mp he)).elim
        refine ⟨.nom (.named (valInd k)) true, List.mem_append_left _ ?_, ?_⟩
        · refine List.mem_filterMap.mpr ⟨(enc.concreteVals[k], k), ?_, by simp [hev]⟩
          simpa using getElem_mem_zipIdx enc.concreteVals k 0 hk
        · simp [holds, hval_ind k hk, hyeq]
      · rcases hv.dataCovered i y with hval' | ⟨oc, hoc, hpart⟩
        · exact (hval hval').elim
        · have hev := evalOnPartition_iff_pruned (hv.cellsInParts oc hoc).1 hpart (d := a)
            (fun a' ha' => by rw [haAtom.1 a' ha']; exact ha)
          rw [haAtom.2 oc.pos] at hev
          have hcb : oc.pos.contains a = b := by
            cases b with
            | true => exact hev.mpr hgoal
            | false =>
              cases hc' : oc.pos.contains a
              · rfl
              · exact (hgoal (hev.mp hc')).elim
          refine ⟨.lit (cellCls oc.idx) true, List.mem_append_right _ ?_, ?_⟩
          · exact List.mem_filterMap.mpr ⟨oc, hoc, by simp only [hcb, beq_self_eq_true, ↓reduceIte]⟩
          · exact (hcell_inr oc hoc y).mpr ⟨hval, hpart⟩
  have hencDR : ∀ (d : DataRange) (hd : ∀ a ∈ atomsOfDataRange d, a ∈ p.allDataAtoms)
      (hl : ∀ l ∈ dataRangeOneOfLits d, l ∈ enc.lits) (pos : Bool) (y : i.Data),
      holds j (.inr y) (enc.encodeDR pos d) ↔ (if pos then dataHolds i y d else ¬ dataHolds i y d) := by
    intro d
    induction d with
    | complement r ih =>
      intro hd hl pos y
      simp only [FreeReifyEnc.encodeDR]
      rw [ih hd hl (!pos) y]
      cases pos <;> simp [dataHolds]
    | intersection a b iha ihb =>
      intro hd hl pos y
      have hda : ∀ x ∈ atomsOfDataRange a, x ∈ p.allDataAtoms :=
        fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_left _ hx))
      have hdb : ∀ x ∈ atomsOfDataRange b, x ∈ p.allDataAtoms :=
        fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_right _ hx))
      have hla : ∀ l ∈ dataRangeOneOfLits a, l ∈ enc.lits := fun l h => hl l (List.mem_append_left _ h)
      have hlb : ∀ l ∈ dataRangeOneOfLits b, l ∈ enc.lits := fun l h => hl l (List.mem_append_right _ h)
      cases pos with
      | true => simp [FreeReifyEnc.encodeDR, holds, iha hda hla, ihb hdb hlb, dataHolds]
      | false =>
        simp only [FreeReifyEnc.encodeDR, holds, iha hda hla, ihb hdb hlb, dataHolds, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : dataHolds i y a <;> simp [h1]
    | union a b iha ihb =>
      intro hd hl pos y
      have hda : ∀ x ∈ atomsOfDataRange a, x ∈ p.allDataAtoms :=
        fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_left _ hx))
      have hdb : ∀ x ∈ atomsOfDataRange b, x ∈ p.allDataAtoms :=
        fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_right _ hx))
      have hla : ∀ l ∈ dataRangeOneOfLits a, l ∈ enc.lits := fun l h => hl l (List.mem_append_left _ h)
      have hlb : ∀ l ∈ dataRangeOneOfLits b, l ∈ enc.lits := fun l h => hl l (List.mem_append_right _ h)
      cases pos <;> simp [FreeReifyEnc.encodeDR, holds, iha hda hla, ihb hdb hlb, dataHolds, not_or]
    | oneOf ls =>
      intro _ hl pos y
      have hid : ∀ k, k ∈ ((ls.filterMap decodeLiteral).map enc.valIdxOf).eraseDups ↔
          ∃ l ∈ ls, ∃ v, decodeLiteral l = some v ∧ enc.valIdxOf v = k := by
        intro k; simp only [List.mem_eraseDups, List.mem_map, List.mem_filterMap]
        exact ⟨fun ⟨v, ⟨l, hl', hdl⟩, hk⟩ => ⟨l, hl', v, hdl, hk⟩,
          fun ⟨l, hl', v, hdl, hk⟩ => ⟨v, ⟨l, hl', hdl⟩, hk⟩⟩
      have hmemIff : (∃ k ∈ ((ls.filterMap decodeLiteral).map enc.valIdxOf).eraseDups,
          .inr y = j.individuals (.named (valInd k))) ↔ dataHolds i y (.oneOf ls) := by
        constructor
        · rintro ⟨k, hk, hyeq⟩
          obtain ⟨l, hls, v, hdl, rfl⟩ := (hid k).mp hk
          have hvIn := hv.litsInVals l (hl l hls) v hdl
          simp only [FreeReifyEnc.valIdxOf] at hyeq
          rw [hval_ind _ (idxOfList_lt hvIn), Sum.inr.injEq, getElem_idxOfList hvIn] at hyeq
          refine ⟨l, hls, ?_⟩
          rw [i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl), hyeq]
        · rintro ⟨l, hls, hly⟩
          obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode l (hl l hls))
          have hvIn := hv.litsInVals l (hl l hls) v hdl
          refine ⟨enc.valIdxOf v, (hid _).mpr ⟨l, hls, v, hdl, rfl⟩, ?_⟩
          simp only [FreeReifyEnc.valIdxOf]
          rw [hval_ind _ (idxOfList_lt hvIn), getElem_idxOfList hvIn,
            ← i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl), hly]
      cases pos with
      | true =>
        simp only [FreeReifyEnc.encodeDR, ↓reduceIte, disjList_holds_iff, List.mem_map, holds]
        rw [← hmemIff]
        exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, he⟩ => ⟨k, hk, he⟩, fun ⟨k, hk, he⟩ => ⟨_, ⟨k, hk, rfl⟩, he⟩⟩
      | false =>
        simp only [FreeReifyEnc.encodeDR, Bool.false_eq_true, ↓reduceIte, conjList_holds_iff,
          List.mem_map, holds]
        rw [← hmemIff]
        simp only [not_exists, not_and]
        exact ⟨fun h k hk => h _ ⟨k, hk, rfl⟩, fun h _ ⟨k, hk, hceq⟩ => by subst hceq; exact h k hk⟩
    | datatype t =>
      intro hd _ pos y
      simp only [FreeReifyEnc.encodeDR]
      by_cases hlit : t = literalDatatype
      · subst hlit; cases pos <;> simp [holds, dataHolds, i.literalDatatypeExt]
      · simp only [beq_false_of_ne hlit, ↓reduceIte]
        by_cases hsup : supportedDatatype t = true
        · simp only [hsup, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hmemA : .datatype t ∈ p.allDataAtoms := hd _ (List.mem_singleton_self _)
          have hwid : isWiderExactAtom (.datatype t) = true := by
            rcases hv.atomsAdmissible _ hmemA with h1 | h2
            · exact h1
            · simp [isFreeDatatypeAtom, hsup] at h2
          have hbi : .datatype t ∈ enc.builtinAtoms := by
            rw [hv.builtinEq, List.mem_eraseDups, List.mem_filter]
            exact ⟨hmemA, by simp [isBuiltinNonLitAtom, hlit, hwid]⟩
          exact hencBuiltin (.datatype t) hbi pos y
        · have hsf : supportedDatatype t = false := Bool.eq_false_iff.mpr hsup
          simp only [hsf, Bool.not_false, ↓reduceIte]
          cases pos <;> simp [holds, hdt_inr, dataHolds]
    | restriction t fs =>
      intro hd _ pos y
      have hmemA : .restriction t fs ∈ p.allDataAtoms := hd _ (List.mem_singleton_self _)
      have hwid : isWiderExactAtom (.restriction t fs) = true := by
        rcases hv.atomsAdmissible _ hmemA with h1 | h2
        · exact h1
        · simp [isFreeDatatypeAtom] at h2
      have hbi : .restriction t fs ∈ enc.builtinAtoms := by
        rw [hv.builtinEq, List.mem_eraseDups, List.mem_filter]
        exact ⟨hmemA, by simp [isBuiltinNonLitAtom, hwid]⟩
      exact hencBuiltin (.restriction t fs) hbi pos y
  have hencConcept : ∀ (c : Concept), conceptAvoidsReify c = true →
      (∀ d ∈ c.dataRangesOf, ∀ a ∈ atomsOfDataRange d, a ∈ p.allDataAtoms) →
      (∀ d ∈ c.dataRangesOf, ∀ l ∈ dataRangeOneOfLits d, l ∈ enc.lits) →
      (∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits) →
      ∀ x, holds j (.inl x) (enc.encodeConcept c) ↔ holds i x c := by
    intro c
    induction c with
    | top => intro _ _ _ _ _; simp [FreeReifyEnc.encodeConcept, holds]
    | bottom => intro _ _ _ _ _; simp [FreeReifyEnc.encodeConcept, holds]
    | lit a b => intro hav _ _ _ x; cases b <;> simp [FreeReifyEnc.encodeConcept, holds, horig_cls a hav x]
    | nom a b =>
      intro hav _ _ _ x
      have heq : (Sum.inl x : Sum i.Object i.Data) = Sum.inl (i.individuals a) ↔ x = i.individuals a :=
        ⟨Sum.inl.inj, congrArg Sum.inl⟩
      cases b with
      | true => simp only [FreeReifyEnc.encodeConcept, holds, horig_ind a hav]; exact heq
      | false => simp only [FreeReifyEnc.encodeConcept, holds, horig_ind a hav]; exact not_congr heq
    | self r b =>
      intro hav _ _ _ x
      have hr := (horig_prop r.1 hav).1 x x
      cases r.2 <;> cases b <;> simp [FreeReifyEnc.encodeConcept, holds, holdsOriented, hr]
    | conj a b iha ihb =>
      intro hav hdr hdl hl x
      simp only [conceptAvoidsReify, Bool.and_eq_true] at hav
      simp only [FreeReifyEnc.encodeConcept, holds]
      exact and_congr
        (iha hav.1 (fun d hd => hdr d (List.mem_append_left _ hd))
          (fun d hd => hdl d (List.mem_append_left _ hd)) (fun l h => hl l (List.mem_append_left _ h)) x)
        (ihb hav.2 (fun d hd => hdr d (List.mem_append_right _ hd))
          (fun d hd => hdl d (List.mem_append_right _ hd)) (fun l h => hl l (List.mem_append_right _ h)) x)
    | disj a b iha ihb =>
      intro hav hdr hdl hl x
      simp only [conceptAvoidsReify, Bool.and_eq_true] at hav
      simp only [FreeReifyEnc.encodeConcept, holds]
      exact or_congr
        (iha hav.1 (fun d hd => hdr d (List.mem_append_left _ hd))
          (fun d hd => hdl d (List.mem_append_left _ hd)) (fun l h => hl l (List.mem_append_left _ h)) x)
        (ihb hav.2 (fun d hd => hdr d (List.mem_append_right _ hd))
          (fun d hd => hdl d (List.mem_append_right _ hd)) (fun l h => hl l (List.mem_append_right _ h)) x)
    | some r c ih =>
      intro hav hdr hdl hl x
      rcases r with ⟨r, dir⟩
      simp only [conceptAvoidsReify, Bool.and_eq_true] at hav
      simp only [FreeReifyEnc.encodeConcept, holds]
      by_cases ht : r = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        constructor
        · rintro ⟨u, _, huObj, huc⟩
          cases u with
          | inl y => exact ⟨y, by cases dir <;> simp [holdsOriented, ht, i.topObjectExt], (ih hav.2 hdr hdl hl y).mp huc⟩
          | inr y => exact (hobj_inr y huObj).elim
        · rintro ⟨y, _, hyc⟩
          exact ⟨.inl y, by cases dir <;> simp [holdsOriented, j, ht], hobj_inl y, (ih hav.2 hdr hdl hl y).mpr hyc⟩
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have ⟨hpr, hnoCross⟩ := horig_prop r hav.1
        constructor
        · rintro ⟨u, hru, huc⟩
          cases u with
          | inl y =>
            refine ⟨y, ?_, (ih hav.2 hdr hdl hl y).mp huc⟩
            cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru ⊢ <;> exact (hpr _ _).mp hru
          | inr y =>
            cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru
            · exact ((hnoCross ht x y).1 hru).elim
            · exact ((hnoCross ht x y).2 hru).elim
        · rintro ⟨y, hry, hyc⟩
          refine ⟨.inl y, ?_, (ih hav.2 hdr hdl hl y).mpr hyc⟩
          cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hry ⊢ <;> exact (hpr _ _).mpr hry
    | all r c ih =>
      intro hav hdr hdl hl x
      rcases r with ⟨r, dir⟩
      simp only [conceptAvoidsReify, Bool.and_eq_true] at hav
      simp only [FreeReifyEnc.encodeConcept, holds]
      by_cases ht : r = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        constructor
        · intro hall y _
          rcases hall (.inl y) (by cases dir <;> simp [holdsOriented, j, ht]) with hno | hyc
          · exact (hno (hobj_inl y)).elim
          · exact (ih hav.2 hdr hdl hl y).mp hyc
        · intro hall u _
          cases u with
          | inl y => exact .inr ((ih hav.2 hdr hdl hl y).mpr (hall y (by cases dir <;> simp [holdsOriented, ht, i.topObjectExt])))
          | inr y => exact .inl (hobj_inr y)
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have ⟨hpr, hnoCross⟩ := horig_prop r hav.1
        constructor
        · intro hall y hry
          have h1 : holdsOriented j (r, dir) (.inl x) (.inl y) := by
            cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hry ⊢ <;> exact (hpr _ _).mpr hry
          exact (ih hav.2 hdr hdl hl y).mp (hall (.inl y) h1)
        · intro hall u hru
          cases u with
          | inl y =>
            have h1 : holdsOriented i (r, dir) x y := by
              cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru ⊢ <;> exact (hpr _ _).mp hru
            exact (ih hav.2 hdr hdl hl y).mpr (hall y h1)
          | inr y =>
            cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru
            · exact ((hnoCross ht x y).1 hru).elim
            · exact ((hnoCross ht x y).2 hru).elim
    | min n r c ih =>
      intro hav hdr hdl hl x
      rcases r with ⟨r, dir⟩
      simp only [conceptAvoidsReify, Bool.and_eq_true] at hav
      simp only [FreeReifyEnc.encodeConcept, holds]
      by_cases ht : r = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        exact (atLeast_bij Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
          (fun y ⟨_, hyc⟩ => ⟨by cases dir <;> simp [holdsOriented, j, ht], hobj_inl y, (ih hav.2 hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨_, huObj, huc⟩ => by
            cases u with
            | inl y => exact ⟨y, ⟨by cases dir <;> simp [holdsOriented, ht, i.topObjectExt], (ih hav.2 hdr hdl hl y).mp huc⟩, rfl⟩
            | inr y => exact (hobj_inr y huObj).elim)).symm
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have ⟨hpr, hnoCross⟩ := horig_prop r hav.1
        exact (atLeast_bij Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
          (fun y ⟨hry, hyc⟩ => ⟨by cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hry ⊢ <;> exact (hpr _ _).mpr hry,
            (ih hav.2 hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨hru, huc⟩ => by
            cases u with
            | inl y => exact ⟨y, ⟨by cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru ⊢ <;> exact (hpr _ _).mp hru,
                (ih hav.2 hdr hdl hl y).mp huc⟩, rfl⟩
            | inr y =>
              cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru
              · exact ((hnoCross ht x y).1 hru).elim
              · exact ((hnoCross ht x y).2 hru).elim)).symm
    | max n r c ih =>
      intro hav hdr hdl hl x
      rcases r with ⟨r, dir⟩
      simp only [conceptAvoidsReify, Bool.and_eq_true] at hav
      simp only [FreeReifyEnc.encodeConcept, holds]
      apply not_congr
      by_cases ht : r = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        exact (atLeast_bij Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
          (fun y ⟨_, hyc⟩ => ⟨by cases dir <;> simp [holdsOriented, j, ht], hobj_inl y, (ih hav.2 hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨_, huObj, huc⟩ => by
            cases u with
            | inl y => exact ⟨y, ⟨by cases dir <;> simp [holdsOriented, ht, i.topObjectExt], (ih hav.2 hdr hdl hl y).mp huc⟩, rfl⟩
            | inr y => exact (hobj_inr y huObj).elim)).symm
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have ⟨hpr, hnoCross⟩ := horig_prop r hav.1
        exact (atLeast_bij Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
          (fun y ⟨hry, hyc⟩ => ⟨by cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hry ⊢ <;> exact (hpr _ _).mpr hry,
            (ih hav.2 hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨hru, huc⟩ => by
            cases u with
            | inl y => exact ⟨y, ⟨by cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru ⊢ <;> exact (hpr _ _).mp hru,
                (ih hav.2 hdr hdl hl y).mp huc⟩, rfl⟩
            | inr y =>
              cases dir <;> simp only [holdsOriented, Bool.false_eq_true, ↓reduceIte] at hru
              · exact ((hnoCross ht x y).1 hru).elim
              · exact ((hnoCross ht x y).2 hru).elim)).symm
    | dataSome dp d =>
      intro _ hdr hdl _ x
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, hdp_rel]
      exact ⟨fun ⟨_, ⟨_, y, hx', hy', hdp⟩, huc⟩ => by cases hx'; cases hy'; exact ⟨y, hdp, (hencDR d hd hl' true y).mp huc⟩,
        fun ⟨y, hdp, hyd⟩ => ⟨.inr y, ⟨x, y, rfl, rfl, hdp⟩, (hencDR d hd hl' true y).mpr hyd⟩⟩
    | dataAll dp d =>
      intro _ hdr hdl _ x
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, hdp_rel]
      exact ⟨fun hall y hdp => (hencDR d hd hl' true y).mp (hall (.inr y) ⟨x, y, rfl, rfl, hdp⟩),
        fun hall _ ⟨_, y, hx', hy', hdp⟩ => by cases hx'; cases hy'; exact (hencDR d hd hl' true y).mpr (hall y hdp)⟩
    | dataValue dp l b =>
      intro _ _ _ hl x
      have hlIn := hl l (List.mem_singleton_self _)
      obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode l hlIn)
      have hvIn := hv.litsInVals l hlIn v hdl
      have hidx : enc.litIdxOf l = enc.valIdxOf v := by simp [FreeReifyEnc.litIdxOf, hdl]
      have hvalEq : j.individuals (.named (valInd (enc.litIdxOf l))) = .inr (i.literalValue l) := by
        rw [hidx, FreeReifyEnc.valIdxOf, hval_ind _ (idxOfList_lt hvIn), getElem_idxOfList hvIn,
          i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl)]
      cases b with
      | true =>
        simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, hdp_rel, hvalEq]
        exact ⟨fun ⟨_, ⟨_, _, hx', hy', hdp⟩, heq⟩ => by cases hx'; cases hy'; cases heq; exact hdp,
          fun hdp => ⟨.inr (i.literalValue l), ⟨x, _, rfl, rfl, hdp⟩, rfl⟩⟩
      | false =>
        simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, hdp_rel, hvalEq]
        exact ⟨fun hall hdp => hall (.inr (i.literalValue l)) ⟨x, _, rfl, rfl, hdp⟩ rfl,
          fun hall _ ⟨_, _, hx', hy', hdp⟩ heq => by cases hx'; cases hy'; cases heq; exact hall hdp⟩
    | dataMin n dp d =>
      intro _ hdr hdl _ x
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, hdp_rel]
      exact (atLeast_bij Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
        (fun y ⟨hdp, hyd⟩ => ⟨⟨x, y, rfl, rfl, hdp⟩, (hencDR d hd hl' true y).mpr hyd⟩)
        (fun u ⟨⟨_, y, hx', hy', hdp⟩, huc⟩ => by cases hx'; cases hy'; exact ⟨y, ⟨hdp, (hencDR d hd hl' true y).mp huc⟩, rfl⟩)).symm
    | dataMax n dp d =>
      intro _ hdr hdl _ x
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, hdp_rel]
      apply not_congr
      exact (atLeast_bij Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
        (fun y ⟨hdp, hyd⟩ => ⟨⟨x, y, rfl, rfl, hdp⟩, (hencDR d hd hl' true y).mpr hyd⟩)
        (fun u ⟨⟨_, y, hx', hy', hdp⟩, huc⟩ => by cases hx'; cases hy'; exact ⟨y, ⟨hdp, (hencDR d hd hl' true y).mp huc⟩, rfl⟩)).symm
  have hmemAtoms : ∀ d ∈ p.allDataRanges, ∀ a ∈ atomsOfDataRange d, a ∈ p.allDataAtoms :=
    fun d hd a ha => List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d, hd, ha⟩)
  have hmemOneOfLits : ∀ d ∈ p.allDataRanges, ∀ l ∈ dataRangeOneOfLits d, l ∈ enc.lits :=
    fun d hd l hl => by
      rw [hv.litsEq]; exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, hl⟩))
  have hmemConcLits : ∀ c ∈ p.allConcepts, ∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits :=
    fun c hc l hl => by
      rw [hv.litsEq]
      exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hl⟩)))))
  have hmemConcDR : ∀ c ∈ p.allConcepts, ∀ d ∈ c.dataRangesOf, d ∈ p.allDataRanges :=
    fun c hc d hd => List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
  have havAll := hv.avoidsReify
  simp only [problemAvoidsReify, Bool.and_eq_true, List.all_eq_true] at havAll
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨havRoot, havTBox⟩, havRules⟩, havChains⟩, havRef⟩, havIrr⟩, havAsym⟩, havDisj⟩,
    havKeys⟩, havCA⟩, havOA⟩, havNOA⟩, havSame⟩, havDiff⟩, havDA⟩, havNDA⟩ := havAll
  refine ⟨j, ?_, .inl x₀, trivial⟩
  refine {
    tbox := fun q hq u hsub => ?_
    rules := fun rs hrs u v h1 => ?_
    chains := fun c hc u v hpath => ?_
    reflexive := fun r hr u => ?_
    irreflexive := fun r hr u hu => ?_
    asymmetric := fun r hr u v h1 h2 => ?_
    disjoint := fun rs hrs u v ⟨h1, h2⟩ => ?_
    subData := fun _ h => by cases h
    disjointData := fun _ h => by cases h
    funcData := fun _ h => by cases h
    dataRanges := fun _ h => by cases h
    keys := fun k hk u v hku hkv hnu hnv hobj _ => ?_
    classAssertions := fun ac hac => ?_
    objAssertions := fun rab hrab => ?_
    negObjAssertions := fun rab hrab => ?_
    sameInds := fun ab hab => ?_
    diffInds := fun ab hab => ?_
    dataAssertions := fun _ h => by cases h
    negDataAssertions := fun _ h => by cases h }
  · -- tbox
    simp only [FreeReifyEnc.reifyProblem, List.mem_append] at hq
    rcases hq with (((((((hdom | hcsd) | hcdj) | hocl) | hdpt) | hfn) | hrng) | hrt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdom
      rcases hdom with rfl | rfl | rfl
      · cases u with
        | inl x => exact hdata_inl x hsub.2
        | inr y => exact hobj_inr y hsub.1
      · cases u with
        | inl x => exact .inl (hobj_inl x)
        | inr y => exact .inr (hdata_inr y)
      · cases u with
        | inl x => exact (hdata_inl x hsub).elim
        | inr y =>
          rw [disjList_holds_iff]
          by_cases hval : isValData y
          · obtain ⟨k, hk, hyeq⟩ := hval
            exact ⟨.nom (.named (valInd k)) true,
              List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩),
              by simp [holds, hval_ind k hk, hyeq]⟩
          · rcases hv.dataCovered i y with hval' | ⟨oc, hoc, hpart⟩
            · exact (hval hval').elim
            · exact ⟨.lit (cellCls oc.idx) true,
                List.mem_append_right _ (List.mem_map.mpr ⟨oc, hoc, rfl⟩),
                (hcell_inr oc hoc y).mpr ⟨hval, hpart⟩⟩
    · obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp hcsd
      cases u with
      | inl x => exact (hcell_inl oc hoc x hsub).elim
      | inr y => exact hdata_inr y
    · obtain ⟨⟨c1, c2⟩, hp12, rfl⟩ := List.mem_map.mp hcdj
      have ⟨hc1, hc2, hne12⟩ := pairsOf_mem hp12
      cases u with
      | inl x => exact hcell_inl c1 hc1 x hsub.1
      | inr y =>
        have h1 := ((hcell_inr c1 hc1 y).mp hsub.1).2
        have h2 := ((hcell_inr c2 hc2 y).mp hsub.2).2
        have hpEq := prunedWiderPartitions_unique (hv.cellsInParts c1 hc1).1 (hv.cellsInParts c2 hc2).1 h1 h2
        exact hne12 (nodup_of_map _ hv.cellsPartsNodup) (hv.cell_eq_of_parts hc1 hc2 hpEq)
    · obtain ⟨r, hr, hpair⟩ := List.mem_flatMap.mp hocl
      have hnt : r ≠ topObjectProperty := by
        rw [hv.objPropsEq] at hr
        exact bne_iff_ne.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hr).2).1
      have hrav : iriAvoidsReify r = true := problemObjProps_avoids hv.avoidsReify r (hv.objPropsEq ▸ hr)
      rcases List.mem_cons.mp hpair with rfl | hpair'
      · cases u with
        | inr y => exact (hobj_inr y hsub).elim
        | inl x =>
          intro v hv'
          cases v with
          | inl x' => exact hobj_inl x'
          | inr y => exact ((horig_prop r hrav).2 hnt x y |>.1 hv').elim
      · rcases List.mem_singleton.mp hpair' with rfl
        cases u with
        | inr y => exact (hobj_inr y hsub).elim
        | inl x =>
          intro v hv'
          cases v with
          | inl x' => exact hobj_inl x'
          | inr y => exact ((horig_prop r hrav).2 hnt x y |>.2 hv').elim
    · obtain ⟨dp, _, rfl⟩ := List.mem_map.mp hdpt
      cases u with
      | inr y => exact (hobj_inr y hsub).elim
      | inl x =>
        intro v hv'; obtain ⟨_, y, _, rfl, _⟩ := (hdp_rel dp (.inl x) v).mp hv'; exact hdata_inr y
    · obtain ⟨dp, hdp, rfl⟩ := List.mem_map.mp hfn
      cases u with
      | inr y => exact (hobj_inr y hsub).elim
      | inl x =>
        rintro ⟨ys, hlen, hnd, hP⟩
        cases ys with
        | nil => simp at hlen
        | cons y1 rest =>
          cases rest with
          | nil => simp at hlen
          | cons y2 _ =>
            rw [List.nodup_cons] at hnd
            obtain ⟨_, z1, hx1, rfl, hz1⟩ := (hdp_rel dp (.inl x) y1).mp (hP y1 (List.mem_cons_self ..)).1
            obtain ⟨_, z2, hx2, rfl, hz2⟩ := (hdp_rel dp (.inl x) y2).mp (hP y2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
            cases hx1; cases hx2
            have := hm.funcData dp hdp x z1 z2 hz1 hz2
            subst this; exact hnd.1 (List.mem_cons_self ..)
    · obtain ⟨⟨dp, d⟩, hdr, rfl⟩ := List.mem_map.mp hrng
      cases u with
      | inr y => exact (hobj_inr y hsub).elim
      | inl x =>
        intro v hv'; obtain ⟨_, y, hx', rfl, hdp⟩ := (hdp_rel dp (.inl x) v).mp hv'
        cases hx'
        have hdIn : d ∈ p.allDataRanges := List.mem_append_right _ (List.mem_map.mpr ⟨(dp, d), hdr, rfl⟩)
        exact (hencDR d (hmemAtoms d hdIn) (hmemOneOfLits d hdIn) true y).mpr (hm.dataRanges (dp, d) hdr x y hdp)
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hrt
      cases u with
      | inr y => exact (hobj_inr y hsub.1).elim
      | inl x =>
        have hsubIn : q0.sub ∈ p.allConcepts :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨q0, hq0, List.mem_cons_self ..⟩)))
        have hsupIn : q0.sup ∈ p.allConcepts :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨q0, hq0, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)))
        have hsub' := (hencConcept q0.sub (havTBox q0 hq0).1 (fun d hd => hmemAtoms d (hmemConcDR _ hsubIn d hd))
          (fun d hd => hmemOneOfLits d (hmemConcDR _ hsubIn d hd)) (hmemConcLits _ hsubIn) x).mp hsub.2
        exact (hencConcept q0.sup (havTBox q0 hq0).2 (fun d hd => hmemAtoms d (hmemConcDR _ hsupIn d hd))
          (fun d hd => hmemOneOfLits d (hmemConcDR _ hsupIn d hd)) (hmemConcLits _ hsupIn) x).mpr (hm.tbox q0 hq0 x hsub')
  · -- rules
    rcases List.mem_append.mp hrs with hr | hdp
    · have ⟨h1a, h2a⟩ := havRules rs hr
      have ht1 : rs.1.1 ≠ topObjectProperty := hv.noTopRules rs hr
      cases u <;> cases v
      · rename_i x1 x2
        have hm1 : holdsOriented i rs.1 x1 x2 := by
          cases h1b : rs.1.2 <;> simp [holdsOriented, h1b] at h1 ⊢
          · exact (horig_prop rs.1.1 h1a).1 x1 x2 |>.mp h1
          · exact (horig_prop rs.1.1 h1a).1 x2 x1 |>.mp h1
        have hm2 := hm.rules rs hr x1 x2 hm1
        cases h2b : rs.2.2 <;> simp [holdsOriented, h2b] at hm2 ⊢
        · exact (horig_prop rs.2.1 h2a).1 x1 x2 |>.mpr hm2
        · exact (horig_prop rs.2.1 h2a).1 x2 x1 |>.mpr hm2
      · rename_i x y; exfalso
        cases h1b : rs.1.2 <;> simp [holdsOriented, h1b] at h1
        · exact (horig_prop rs.1.1 h1a).2 ht1 x y |>.1 h1
        · exact (horig_prop rs.1.1 h1a).2 ht1 x y |>.2 h1
      · rename_i y x; exfalso
        cases h1b : rs.1.2 <;> simp [holdsOriented, h1b] at h1
        · exact (horig_prop rs.1.1 h1a).2 ht1 x y |>.2 h1
        · exact (horig_prop rs.1.1 h1a).2 ht1 x y |>.1 h1
      · rename_i y1 y2
        by_cases ht2 : rs.2.1 = topObjectProperty
        · cases rs.2.2 <;> simp [holdsOriented, j, ht2]
        by_cases hb1 : rs.1.1 = bottomObjectProperty
        · cases rs.1.2 <;> simp [holdsOriented, j, hb1, topObjectProperty, bottomObjectProperty] at h1
        have h1' : y1 = y2 ∧ ∀ x, holdsOriented i rs.1 x x := by
          cases h1b : rs.1.2 <;> simp only [holdsOriented, j, ht1, hb1, hnoDP rs.1.1 h1a,
            h1b, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          · exact h1
          · exact ⟨h1.1.symm, h1.2⟩
        by_cases hb2 : rs.2.1 = bottomObjectProperty
        · exfalso
          have h2x := hm.rules rs hr x₀ x₀ (h1'.2 x₀)
          cases rs.2.2 <;> simp [holdsOriented, hb2, i.bottomObjectExt] at h2x
        · cases h2b : rs.2.2 <;> simp only [holdsOriented, j, ht2, hb2, hnoDP rs.2.1 h2a,
            h2b, Bool.false_eq_true, ↓reduceIte]
          · exact ⟨h1'.1, fun x => by simpa [holdsOriented, h2b] using hm.rules rs hr x x (h1'.2 x)⟩
          · exact ⟨h1'.1.symm, fun x => by simpa [holdsOriented, h2b] using hm.rules rs hr x x (h1'.2 x)⟩
    · obtain ⟨⟨r, s⟩, hrs', rfl⟩ := List.mem_map.mp hdp
      obtain ⟨x, y, rfl, rfl, hxy⟩ := (hdp_rel r u v).mp h1
      exact (hdp_rel s (.inl x) (.inr y)).mpr ⟨x, y, rfl, rfl, hm.subData (r, s) hrs' x y hxy⟩
  · -- chains
    have ⟨hheadAv, hbodyAv⟩ := havChains c hc
    have hbodyNoTop := hv.noTopChains c hc
    have hpathSpec : ∀ (bs : List OrientedRole),
        (∀ r ∈ bs, iriAvoidsReify r.1 = true) → (∀ r ∈ bs, r.1 ≠ topObjectProperty) →
        ∀ u v, objPath j bs u v →
          (∃ x1 x2, u = .inl x1 ∧ v = .inl x2 ∧ objPath i bs x1 x2) ∨
          (∃ y, u = .inr y ∧ v = .inr y ∧ ∀ x, objPath i bs x x) := by
      intro bs
      induction bs with
      | nil =>
        intro _ _ u v hp
        simp only [objPath] at hp; subst hp
        cases u with
        | inl x => exact .inl ⟨x, x, rfl, rfl, rfl⟩
        | inr y => exact .inr ⟨y, rfl, rfl, fun _ => rfl⟩
      | cons r rest ih =>
        intro havB hntB u v ⟨w, hrw, hrest⟩
        have hrav := havB r (List.mem_cons_self ..)
        have hrnt := hntB r (List.mem_cons_self ..)
        rcases ih (fun r' hr' => havB r' (List.mem_cons_of_mem _ hr'))
            (fun r' hr' => hntB r' (List.mem_cons_of_mem _ hr')) w v hrest with
          ⟨x2, x3, rfl, rfl, hpi⟩ | ⟨y, rfl, rfl, hpi⟩
        · cases u with
          | inl x1 =>
            have hr1 : holdsOriented i r x1 x2 := by
              cases hb : r.2 <;> simp [holdsOriented, hb] at hrw ⊢
              · exact (horig_prop r.1 hrav).1 x1 x2 |>.mp hrw
              · exact (horig_prop r.1 hrav).1 x2 x1 |>.mp hrw
            exact .inl ⟨x1, x3, rfl, rfl, ⟨x2, hr1, hpi⟩⟩
          | inr y =>
            exfalso
            cases hb : r.2 <;> simp [holdsOriented, hb] at hrw
            · exact (horig_prop r.1 hrav).2 hrnt x2 y |>.2 hrw
            · exact (horig_prop r.1 hrav).2 hrnt x2 y |>.1 hrw
        · cases u with
          | inl x1 =>
            exfalso
            cases hb : r.2 <;> simp [holdsOriented, hb] at hrw
            · exact (horig_prop r.1 hrav).2 hrnt x1 y |>.1 hrw
            · exact (horig_prop r.1 hrav).2 hrnt x1 y |>.2 hrw
          | inr y1 =>
            by_cases hbot : r.1 = bottomObjectProperty
            · cases r.2 <;> simp [holdsOriented, j, hbot, topObjectProperty, bottomObjectProperty] at hrw
            · have hr' : y1 = y ∧ ∀ x, holdsOriented i r x x := by
                cases hb : r.2 <;> simp only [holdsOriented, j, hrnt, hbot, hnoDP r.1 hrav,
                  hb, Bool.false_eq_true, ↓reduceIte] at hrw ⊢
                · exact hrw
                · exact ⟨hrw.1.symm, hrw.2⟩
              exact .inr ⟨y, congrArg Sum.inr hr'.1, rfl, fun x => ⟨x, hr'.2 x, hpi x⟩⟩
    rcases hpathSpec c.body hbodyAv hbodyNoTop u v hpath with ⟨x1, x2, rfl, rfl, hpi⟩ | ⟨y, rfl, rfl, hpi⟩
    · exact (horig_prop c.head hheadAv).1 x1 x2 |>.mpr (hm.chains c hc x1 x2 hpi)
    · by_cases ht : c.head = topObjectProperty
      · simp [j, ht]
      by_cases hb : c.head = bottomObjectProperty
      · exfalso; have := hm.chains c hc x₀ x₀ (hpi x₀); rw [hb] at this; exact i.bottomObjectExt x₀ x₀ this
      · simp only [j, ht, hb, hnoDP c.head hheadAv, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun x => hm.chains c hc x x (hpi x)⟩
  · -- reflexive
    have hrav := havRef r hr
    cases u with
    | inl x => exact (horig_prop r hrav).1 x x |>.mpr (hm.reflexive r hr x)
    | inr y =>
      by_cases ht : r = topObjectProperty
      · simp [j, ht]
      by_cases hb : r = bottomObjectProperty
      · exfalso; have := hm.reflexive r hr x₀; rw [hb] at this; exact i.bottomObjectExt x₀ x₀ this
      · simp only [j, ht, hb, hnoDP r hrav, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun x => hm.reflexive r hr x⟩
  · -- irreflexive
    have hrav := havIrr r hr
    cases u with
    | inl x => exact hm.irreflexive r hr x ((horig_prop r hrav).1 x x |>.mp hu)
    | inr y =>
      by_cases ht : r = topObjectProperty
      · exact hm.irreflexive r hr x₀ (by rw [ht]; exact i.topObjectExt x₀ x₀)
      by_cases hb : r = bottomObjectProperty
      · simp only [j, ht, hb, ↓reduceIte] at hu; exact hu
      · simp only [j, ht, hb, hnoDP r hrav, Bool.false_eq_true, ↓reduceIte] at hu
        exact hm.irreflexive r hr x₀ (hu.2 x₀)
  · -- asymmetric
    have hrav := havAsym r hr
    by_cases ht : r = topObjectProperty
    · exact hm.asymmetric r hr x₀ x₀ (by rw [ht]; exact i.topObjectExt x₀ x₀) (by rw [ht]; exact i.topObjectExt x₀ x₀)
    by_cases hb : r = bottomObjectProperty
    · simp only [j, ht, hb, ↓reduceIte] at h1; exact h1
    cases u <;> cases v
    · exact hm.asymmetric r hr _ _ ((horig_prop r hrav).1 _ _ |>.mp h1) ((horig_prop r hrav).1 _ _ |>.mp h2)
    · exact (horig_prop r hrav).2 ht _ _ |>.1 h1
    · exact (horig_prop r hrav).2 ht _ _ |>.2 h1
    · simp only [j, ht, hb, hnoDP r hrav, Bool.false_eq_true, ↓reduceIte] at h1
      exact hm.asymmetric r hr x₀ x₀ (h1.2 x₀) (h1.2 x₀)
  · -- disjoint
    rcases List.mem_append.mp hrs with hdj | hdp
    · have ⟨h1a, h2a⟩ := havDisj rs hdj
      rcases u with x1 | y1 <;> rcases v with x2 | y2
      · have hm1 : holdsOriented i rs.1 x1 x2 := by
          cases hb : rs.1.2 <;> simp [holdsOriented, hb] at h1 ⊢
          · exact (horig_prop rs.1.1 h1a).1 _ _ |>.mp h1
          · exact (horig_prop rs.1.1 h1a).1 _ _ |>.mp h1
        have hm2 : holdsOriented i rs.2 x1 x2 := by
          cases hb : rs.2.2 <;> simp [holdsOriented, hb] at h2 ⊢
          · exact (horig_prop rs.2.1 h2a).1 _ _ |>.mp h2
          · exact (horig_prop rs.2.1 h2a).1 _ _ |>.mp h2
        exact hm.disjoint rs hdj x1 x2 ⟨hm1, hm2⟩
      · by_cases ht1 : rs.1.1 = topObjectProperty
        · by_cases ht2 : rs.2.1 = topObjectProperty
          · exact hm.disjoint rs hdj x₀ x₀ ⟨by cases rs.1.2 <;> simp [holdsOriented, ht1, i.topObjectExt],
              by cases rs.2.2 <;> simp [holdsOriented, ht2, i.topObjectExt]⟩
          · cases hb : rs.2.2 <;> simp [holdsOriented, hb] at h2
            · exact (horig_prop rs.2.1 h2a).2 ht2 x1 y2 |>.1 h2
            · exact (horig_prop rs.2.1 h2a).2 ht2 x1 y2 |>.2 h2
        · cases hb : rs.1.2 <;> simp [holdsOriented, hb] at h1
          · exact (horig_prop rs.1.1 h1a).2 ht1 x1 y2 |>.1 h1
          · exact (horig_prop rs.1.1 h1a).2 ht1 x1 y2 |>.2 h1
      · by_cases ht1 : rs.1.1 = topObjectProperty
        · by_cases ht2 : rs.2.1 = topObjectProperty
          · exact hm.disjoint rs hdj x₀ x₀ ⟨by cases rs.1.2 <;> simp [holdsOriented, ht1, i.topObjectExt],
              by cases rs.2.2 <;> simp [holdsOriented, ht2, i.topObjectExt]⟩
          · cases hb : rs.2.2 <;> simp [holdsOriented, hb] at h2
            · exact (horig_prop rs.2.1 h2a).2 ht2 x2 y1 |>.2 h2
            · exact (horig_prop rs.2.1 h2a).2 ht2 x2 y1 |>.1 h2
        · cases hb : rs.1.2 <;> simp [holdsOriented, hb] at h1
          · exact (horig_prop rs.1.1 h1a).2 ht1 x2 y1 |>.2 h1
          · exact (horig_prop rs.1.1 h1a).2 ht1 x2 y1 |>.1 h1
      · have h1x : holdsOriented i rs.1 x₀ x₀ := by
          by_cases ht1 : rs.1.1 = topObjectProperty
          · cases rs.1.2 <;> simp [holdsOriented, ht1, i.topObjectExt]
          by_cases hb1 : rs.1.1 = bottomObjectProperty
          · cases rs.1.2 <;> simp [holdsOriented, j, hb1, topObjectProperty, bottomObjectProperty] at h1
          · cases hb : rs.1.2 <;> simp only [holdsOriented, j, ht1, hb1, hnoDP rs.1.1 h1a,
              hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> exact h1.2 x₀
        have h2x : holdsOriented i rs.2 x₀ x₀ := by
          by_cases ht2 : rs.2.1 = topObjectProperty
          · cases rs.2.2 <;> simp [holdsOriented, ht2, i.topObjectExt]
          by_cases hb2 : rs.2.1 = bottomObjectProperty
          · cases rs.2.2 <;> simp [holdsOriented, j, hb2, topObjectProperty, bottomObjectProperty] at h2
          · cases hb : rs.2.2 <;> simp only [holdsOriented, j, ht2, hb2, hnoDP rs.2.1 h2a,
              hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> exact h2.2 x₀
        exact hm.disjoint rs hdj x₀ x₀ ⟨h1x, h2x⟩
    · obtain ⟨⟨r, s⟩, hdj, rfl⟩ := List.mem_map.mp hdp
      obtain ⟨x, y, rfl, rfl, hr⟩ := (hdp_rel r u v).mp h1
      obtain ⟨_, _, hx', hy', hs⟩ := (hdp_rel s (.inl x) (.inr y)).mp h2
      cases hx'; cases hy'
      exact hm.disjointData (r, s) hdj x y ⟨hr, hs⟩
  · -- keys
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk
    cases u with
    | inr y => exact (hobj_inr y hku.1).elim
    | inl x1 =>
      cases v with
      | inr y => exact (hobj_inr y hkv.1).elim
      | inl x2 =>
        have hkclsIn : k0.cls ∈ p.allConcepts :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨k0, hk0, rfl⟩)))
        have hx1 := (hencConcept k0.cls (havKeys k0 hk0).1 (fun d hd => hmemAtoms d (hmemConcDR _ hkclsIn d hd))
          (fun d hd => hmemOneOfLits d (hmemConcDR _ hkclsIn d hd)) (hmemConcLits _ hkclsIn) x1).mp hku.2
        have hx2 := (hencConcept k0.cls (havKeys k0 hk0).1 (fun d hd => hmemAtoms d (hmemConcDR _ hkclsIn d hd))
          (fun d hd => hmemOneOfLits d (hmemConcDR _ hkclsIn d hd)) (hmemConcLits _ hkclsIn) x2).mp hkv.2
        have hEq : x1 = x2 := hm.keys k0 hk0 x1 x2 hx1 hx2 hnu hnv (fun r hr => by
          by_cases ht : r.1 = topObjectProperty
          · exact ⟨xNamed, hxNamed, by cases r.2 <;> simp [holdsOriented, ht, i.topObjectExt],
              by cases r.2 <;> simp [holdsOriented, ht, i.topObjectExt]⟩
          · obtain ⟨z, hnz, h1z, h2z⟩ := hobj r hr
            have hrav := (havKeys k0 hk0).2 r hr
            cases z with
            | inl x3 =>
              refine ⟨x3, hnz, ?_, ?_⟩
              · cases hb : r.2 <;> simp [holdsOriented, hb] at h1z ⊢
                · exact (horig_prop r.1 hrav).1 _ _ |>.mp h1z
                · exact (horig_prop r.1 hrav).1 _ _ |>.mp h1z
              · cases hb : r.2 <;> simp [holdsOriented, hb] at h2z ⊢
                · exact (horig_prop r.1 hrav).1 _ _ |>.mp h2z
                · exact (horig_prop r.1 hrav).1 _ _ |>.mp h2z
            | inr y =>
              exfalso
              cases hb : r.2 <;> simp [holdsOriented, hb] at h1z
              · exact (horig_prop r.1 hrav).2 ht x1 y |>.1 h1z
              · exact (horig_prop r.1 hrav).2 ht x1 y |>.2 h1z)
          (fun dp hdp => by rw [hv.noDataKeys k0 hk0] at hdp; cases hdp)
        rw [hEq]
  · -- classAssertions
    simp only [FreeReifyEnc.reifyProblem, List.mem_append] at hac
    rcases hac with (horig | hvt) | hrca
    · rcases List.mem_cons.mp horig with rfl | hinds
      · have hwit : j.individuals (.named objWit) = .inl xNamed := by dsimp only [j]; simp
        rw [holds, hwit]; exact hobj_inl xNamed
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hinds
        rw [holds, horig_ind a (problemAllInds_avoids hv.avoidsReify a ha)]; exact hobj_inl _
    · obtain ⟨k, hk, hitem⟩ := List.mem_flatMap.mp hvt
      have hklt := List.mem_range.mp hk
      rcases List.mem_cons.mp hitem with rfl | hnegC
      · rw [holds, hval_ind k hklt]; exact hdata_inr _
      · obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp hnegC
        rw [holds, hval_ind k hklt]; intro hcl
        exact ((hcell_inr oc hoc _).mp hcl).1 ⟨k, hklt, rfl⟩
    · obtain ⟨⟨a, c⟩, hac', rfl⟩ := List.mem_map.mp hrca
      have hcIn : c ∈ p.allConcepts :=
        List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨(a, c), hac', rfl⟩))
      rw [horig_ind a (havCA (a, c) hac').1]
      exact (hencConcept c (havCA (a, c) hac').2 (fun d hd => hmemAtoms d (hmemConcDR _ hcIn d hd))
        (fun d hd => hmemOneOfLits d (hmemConcDR _ hcIn d hd)) (hmemConcLits _ hcIn) _).mpr
        (hm.classAssertions (a, c) hac')
  · -- objAssertions
    rcases List.mem_append.mp hrab with hoa | hda
    · obtain ⟨⟨hr, ha⟩, hb⟩ := havOA rab hoa
      rw [horig_ind _ ha, horig_ind _ hb]
      exact (horig_prop _ hr).1 _ _ |>.mpr (hm.objAssertions rab hoa)
    · obtain ⟨⟨dp, a, l⟩, hda', rfl⟩ := List.mem_map.mp hda
      have hlIn : l ∈ enc.lits := by
        rw [hv.litsEq]
        exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(dp, a, l), hda', rfl⟩)))))
      obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode l hlIn)
      have hvIn := hv.litsInVals l hlIn v hdl
      have hidx : enc.litIdxOf l = enc.valIdxOf v := by simp [FreeReifyEnc.litIdxOf, hdl]
      dsimp only
      rw [horig_ind a (havDA (dp, a, l) hda'), hidx, FreeReifyEnc.valIdxOf, hval_ind _ (idxOfList_lt hvIn),
        getElem_idxOfList hvIn, ← i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl)]
      exact (hdp_rel dp _ _).mpr ⟨_, _, rfl, rfl, hm.dataAssertions (dp, a, l) hda'⟩
  · -- negObjAssertions
    rcases List.mem_append.mp hrab with hnoa | hnda
    · obtain ⟨⟨hr, ha⟩, hb⟩ := havNOA rab hnoa
      rw [horig_ind _ ha, horig_ind _ hb]
      intro h; exact hm.negObjAssertions rab hnoa ((horig_prop _ hr).1 _ _ |>.mp h)
    · obtain ⟨⟨dp, a, l⟩, hnda', rfl⟩ := List.mem_map.mp hnda
      have hlIn : l ∈ enc.lits := by
        rw [hv.litsEq]
        exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
          (List.mem_append_right _ (List.mem_map.mpr ⟨(dp, a, l), hnda', rfl⟩))))
      obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode l hlIn)
      have hvIn := hv.litsInVals l hlIn v hdl
      have hidx : enc.litIdxOf l = enc.valIdxOf v := by simp [FreeReifyEnc.litIdxOf, hdl]
      dsimp only
      rw [horig_ind a (havNDA (dp, a, l) hnda'), hidx, FreeReifyEnc.valIdxOf, hval_ind _ (idxOfList_lt hvIn),
        getElem_idxOfList hvIn, ← i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl)]
      intro h; obtain ⟨_, _, hx', hy', hdp⟩ := (hdp_rel dp _ _).mp h
      cases hx'; cases hy'; exact hm.negDataAssertions (dp, a, l) hnda' hdp
  · -- sameInds
    have ⟨ha, hb⟩ := havSame ab hab
    rw [horig_ind _ ha, horig_ind _ hb, hm.sameInds ab hab]
  · -- diffInds
    rcases List.mem_append.mp hab with hd | hv'
    · have ⟨ha, hb⟩ := havDiff ab hd
      rw [horig_ind _ ha, horig_ind _ hb]
      intro h; exact hm.diffInds ab hd (Sum.inl.inj h)
    · obtain ⟨⟨k1, k2⟩, hp12, rfl⟩ := List.mem_map.mp hv'
      have ⟨hk1, hk2, hne⟩ := pairsOf_mem hp12
      have hk1' := List.mem_range.mp hk1
      have hk2' := List.mem_range.mp hk2
      have hne' : k1 ≠ k2 := hne List.nodup_range
      rw [hval_ind k1 hk1', hval_ind k2 hk2']
      intro he
      have hvEq : enc.concreteVals[k1] = enc.concreteVals[k2] :=
        Sum.inl.inj (i.embedValue_injective (Sum.inr.inj he))
      exact hne' (nodup_getElem_inj hv.valsNodup hk1' hk2' hvEq)

/-! ## 6. Backward soundness: embedding a reified model back into `realDatatypeMap` -/

private theorem reifyProblem_sat_bwd {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) (hrootTop : p.root = .top)
    {j : Interpretation datatypeMap} (hmj : (enc.reifyProblem p).Models j)
    (dataEmbed : { d : j.Object // j.classes dataCls d } → RealValue)
    (hinj : Function.Injective dataEmbed)
    (hvals : ∀ (k : Nat) (hk : k < enc.concreteVals.length)
      (hd : j.classes dataCls (j.individuals (.named (valInd k)))),
      dataEmbed ⟨j.individuals (.named (valInd k)), hd⟩ = .inl enc.concreteVals[k])
    (hcells : ∀ oc ∈ enc.openCells, ∀ (d : { d : j.Object // j.classes dataCls d }),
      j.classes (cellCls oc.idx) d.1 →
      (∀ v ∈ enc.concreteVals, dataEmbed d ≠ .inl v) ∧
      ∀ (i : Interpretation realDatatypeMap), dataHolds i (i.embedValue (dataEmbed d)) (partitionRange oc.pos oc.neg)) :
    p.SatWith realDatatypeMap := by
  classical
  have hWitObj : j.classes objCls (j.individuals (.named objWit)) := by
    have hmem : (.named objWit, .lit objCls true) ∈ (enc.reifyProblem p).classAssertions := by
      simp [FreeReifyEnc.reifyProblem]
    exact hmj.classAssertions _ hmem
  have hIndObj : ∀ a ∈ p.allIndividuals, j.classes objCls (j.individuals a) := by
    intro a ha
    have hmem : (a, .lit objCls true) ∈ (enc.reifyProblem p).classAssertions := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_cons, List.mem_map]
      left; left; right; exact ⟨a, ha, rfl⟩
    exact hmj.classAssertions _ hmem
  have hValData : ∀ (k : Nat), k < enc.concreteVals.length →
      j.classes dataCls (j.individuals (.named (valInd k))) := by
    intro k hk
    have hmem : (.named (valInd k), .lit dataCls true) ∈ (enc.reifyProblem p).classAssertions := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_flatMap, List.mem_cons]
      left; right; exact ⟨k, List.mem_range.mpr hk, .inl rfl⟩
    exact hmj.classAssertions _ hmem
  have hValNotCell : ∀ (k : Nat), k < enc.concreteVals.length → ∀ oc ∈ enc.openCells,
      ¬ j.classes (cellCls oc.idx) (j.individuals (.named (valInd k))) := by
    intro k hk oc hoc
    have hmem : (.named (valInd k), .lit (cellCls oc.idx) false) ∈ (enc.reifyProblem p).classAssertions := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map]
      left; right; exact ⟨k, List.mem_range.mpr hk, .inr ⟨oc, hoc, rfl⟩⟩
    exact hmj.classAssertions _ hmem
  have hValNe : ∀ (k1 k2 : Nat), k1 < enc.concreteVals.length → k2 < enc.concreteVals.length →
      k1 ≠ k2 → j.individuals (.named (valInd k1)) ≠ j.individuals (.named (valInd k2)) := by
    intro k1 k2 hk1 hk2 hne
    rcases mem_pairsOf List.nodup_range (List.mem_range.mpr hk1) (List.mem_range.mpr hk2) hne with h12 | h21
    · have hmem : (.named (valInd k1), .named (valInd k2)) ∈ (enc.reifyProblem p).diffInds :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(k1, k2), h12, rfl⟩)
      exact hmj.diffInds _ hmem
    · have hmem : (.named (valInd k2), .named (valInd k1)) ∈ (enc.reifyProblem p).diffInds :=
        List.mem_append_right _ (List.mem_map.mpr ⟨(k2, k1), h21, rfl⟩)
      exact (hmj.diffInds _ hmem).symm
  have hCellDisj : ∀ c1 ∈ enc.openCells, ∀ c2 ∈ enc.openCells, c1 ≠ c2 → ∀ u,
      ¬ (j.classes (cellCls c1.idx) u ∧ j.classes (cellCls c2.idx) u) := by
    intro c1 hc1 c2 hc2 hne u ⟨h1, h2⟩
    have hndOC : enc.openCells.Nodup := nodup_of_map _ hv.cellsPartsNodup
    rcases mem_pairsOf hndOC hc1 hc2 hne with h12 | h21
    · have hmem : ⟨.conj (.lit (cellCls c1.idx) true) (.lit (cellCls c2.idx) true), .bottom⟩ ∈
          (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨(c1, c2), h12, rfl⟩
      exact hmj.tbox _ hmem u ⟨h1, h2⟩
    · have hmem : ⟨.conj (.lit (cellCls c2.idx) true) (.lit (cellCls c1.idx) true), .bottom⟩ ∈
          (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨(c2, c1), h21, rfl⟩
      exact hmj.tbox _ hmem u ⟨h2, h1⟩
  have hDataPartition : ∀ u, j.classes dataCls u →
      (∃ k, ∃ _ : k < enc.concreteVals.length, u = j.individuals (.named (valInd k))) ∨
      (∃ oc ∈ enc.openCells, j.classes (cellCls oc.idx) u) := by
    intro u hu
    have hmem : ⟨.lit dataCls true, disjList
        (((List.range enc.concreteVals.length).map fun k => .nom (.named (valInd k)) true) ++
         (enc.openCells.map fun c => .lit (cellCls c.idx) true))⟩ ∈ (enc.reifyProblem p).tbox := by
      simp [FreeReifyEnc.reifyProblem]
    have hdisj := (disjList_holds_iff j u _).mp (hmj.tbox _ hmem u hu)
    obtain ⟨c, hc, hh⟩ := hdisj
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
      exact .inl ⟨k, List.mem_range.mp hk, hh⟩
    · obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp h2
      exact .inr ⟨oc, hoc, hh⟩
  have hObjClosed : ∀ r ∈ enc.objProps, ∀ x u, j.classes objCls x →
      (j.objectProperties r x u → j.classes objCls u) ∧
      (j.objectProperties r u x → j.classes objCls u) := by
    intro r hr x u hx
    have hmem1 : ⟨.lit objCls true, .all (r, false) (.lit objCls true)⟩ ∈ (enc.reifyProblem p).tbox := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨r, hr, List.mem_cons_self ..⟩
    have hmem2 : ⟨.lit objCls true, .all (r, true) (.lit objCls true)⟩ ∈ (enc.reifyProblem p).tbox := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨r, hr, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    exact ⟨fun h => hmj.tbox _ hmem1 x hx u h, fun h => hmj.tbox _ hmem2 x hx u h⟩
  have hDPData : ∀ dp ∈ enc.dataProps, ∀ x u, j.classes objCls x →
      j.objectProperties (dpProp dp) x u → j.classes dataCls u := by
    intro dp hdp x u hx hru
    have hmem : ⟨.lit objCls true, .all (dpProp dp, false) (.lit dataCls true)⟩ ∈ (enc.reifyProblem p).tbox := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
      left; left; left; right; exact ⟨dp, hdp, rfl⟩
    exact hmj.tbox _ hmem x hx u hru
  -- Construct `i : Interpretation realDatatypeMap`
  let i : Interpretation realDatatypeMap := {
    Object := { x : j.Object // j.classes objCls x }
    objectNonempty := ⟨⟨j.individuals (.named objWit), hWitObj⟩⟩
    Data := RealValue
    dataNonempty := ⟨.inl (.boolean false)⟩
    embedValue := id
    embedValue_injective := fun h => h
    classes := fun c x =>
      if c = thing then True
      else if c = nothing then False
      else j.classes c x.1
    objectProperties := fun r x y =>
      if r = topObjectProperty then True
      else if r = bottomObjectProperty then False
      else j.objectProperties r x.1 y.1
    dataProperties := fun dp x y =>
      if dp = topDataProperty then True
      else if dp = bottomDataProperty then False
      else ∃ d : { d : j.Object // j.classes dataCls d }, dataEmbed d = y ∧ j.objectProperties (dpProp dp) x.1 d.1
    individuals := fun ind =>
      if h : j.classes objCls (j.individuals ind) then ⟨j.individuals ind, h⟩
      else ⟨j.individuals (.named objWit), hWitObj⟩
    datatypes := fun t y =>
      if t = literalDatatype then True
      else if realDatatypeMap.builtin t then realDatatypeMap.valueSpace t y
      else ∃ d : { d : j.Object // j.classes dataCls d }, dataEmbed d = y ∧ j.classes (dtCls t) d.1
    literalValue := fun l =>
      match realDatatypeMap.lexicalValue l with
      | some v => v
      | none => .inl (.boolean false)
    lexicalAgreement := fun l v h => by simp only [h]; rfl
    named := fun x => j.named x.1
    namedIndividual := fun a => by
      by_cases h : j.classes objCls (j.individuals (.named a)) <;> simp [h, j.namedIndividual]
    thingExt := fun _ => by simp
    nothingExt := fun _ => by simp [thing, nothing]
    topObjectExt := fun _ _ => by simp
    bottomObjectExt := fun _ _ => by simp [topObjectProperty, bottomObjectProperty]
    topDataExt := fun _ _ => by simp
    bottomDataExt := fun _ _ => by simp [topDataProperty, bottomDataProperty]
    literalDatatypeExt := fun _ => by simp
    datatypeAgreement := fun t ht y => by
      have hnl : t ≠ literalDatatype := fun he => by subst he; exact realDatatypeMap.literal_not_builtin ht
      simp only [hnl, ht, ↓reduceIte]
      exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨_, hv', he⟩ => he ▸ hv'⟩ }
  have hi_ind : ∀ a ∈ p.allIndividuals, (i.individuals a).1 = j.individuals a := fun a ha => by
    simp [i, hIndObj a ha]
  have hi_cls : ∀ c (x : i.Object), i.classes c x ↔ j.classes c x.1 := fun c x => by
    by_cases ht : c = thing
    · subst ht; simp [i, j.thingExt]
    by_cases hn : c = nothing
    · subst hn; simp [i, ht, j.nothingExt]
    simp [i, ht, hn]
  have hi_prop : ∀ r (x y : i.Object), i.objectProperties r x y ↔ j.objectProperties r x.1 y.1 := fun r x y => by
    by_cases ht : r = topObjectProperty
    · subst ht; simp [i, j.topObjectExt]
    by_cases hb : r = bottomObjectProperty
    · subst hb; simp [i, ht, j.bottomObjectExt]
    simp [i, ht, hb]
  have hi_oriented : ∀ r (x y : i.Object), holdsOriented i r x y ↔ holdsOriented j r x.1 y.1 := fun r x y => by
    cases r.2 <;> simp [holdsOriented, hi_prop]
  have hdecBuiltin : ∀ (a : DataRange) (ha : a ∈ enc.builtinAtoms) (b : Bool)
      (d : { d : j.Object // j.classes dataCls d }),
      holds j d.1 (enc.encodeBuiltinAtom b a) ↔ (if b then dataHolds i (dataEmbed d) a else ¬ dataHolds i (dataEmbed d) a) := by
    intro a ha b d
    have haAtom : (∀ a' ∈ atomsOfDataRange a, a' = a) ∧
        (∀ ps : List DataRange, evalOnPartition ps a = ps.contains a) := by
      cases a with
      | datatype _ | restriction _ _ | oneOf _ =>
        exact ⟨fun _ h => List.mem_singleton.mp h, fun _ => rfl⟩
      | _ =>
        have hbw := hv.builtinAtoms_wider _ ha
        simp [isWiderExactAtom, base_isWiderExactAtom, isOrderedExactAtom, isStringFacetExactAtom] at hbw
    unfold FreeReifyEnc.encodeBuiltinAtom
    rw [disjList_holds_iff]
    rcases hDataPartition d.1 d.2 with ⟨k, hk, hdeq⟩ | ⟨oc, hoc, hcell⟩
    · have hdval : dataEmbed d = .inl enc.concreteVals[k] := by
        have hEq : d = ⟨j.individuals (.named (valInd k)), hValData k hk⟩ := Subtype.ext hdeq
        rw [hEq]; exact hvals k hk (hValData k hk)
      have hiff := real_ordinary_dataHolds_iff (hv.builtinAtoms_wider a ha) i _ (hv.valsOrdinary _ (List.getElem_mem hk))
      have hdHolds : dataHolds i (dataEmbed d) a ↔ evalWiderAtom a enc.concreteVals[k] = true := by
        rw [hdval]; exact hiff.symm
      constructor
      · rintro ⟨c, hc, hh⟩
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨⟨v, k'⟩, hkv, hcEq⟩ := List.mem_filterMap.mp h1
          dsimp only at hcEq
          split at hcEq
          · rename_i hev; cases hcEq
            have hget : enc.concreteVals[k']? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp hkv
            obtain ⟨hk'lt, hvget⟩ := List.getElem?_eq_some_iff.mp hget
            simp only [holds, hdeq] at hh
            have hkk' : k = k' := Classical.byContradiction fun hne => hValNe k k' hk hk'lt hne hh
            subst hkk'; subst hvget
            cases b <;> simp [hdHolds, beq_iff_eq.mp hev]
          · cases hcEq
        · obtain ⟨oc', hoc', hcEq⟩ := List.mem_filterMap.mp h2
          split at hcEq
          · cases hcEq; simp only [holds, hdeq] at hh; exact (hValNotCell k hk oc' hoc' hh).elim
          · cases hcEq
      · intro hgoal
        have hev : evalWiderAtom a enc.concreteVals[k] = b := by
          cases b with
          | true => exact hdHolds.mp hgoal
          | false =>
            cases he : evalWiderAtom a enc.concreteVals[k]
            · rfl
            · exact (hgoal (hdHolds.mpr he)).elim
        refine ⟨.nom (.named (valInd k)) true, List.mem_append_left _ ?_, by simp [holds, hdeq]⟩
        refine List.mem_filterMap.mpr ⟨(enc.concreteVals[k], k), ?_, by simp [hev]⟩
        simpa using getElem_mem_zipIdx enc.concreteVals k 0 hk
    · have hpart := (hcells oc hoc d hcell).2 i
      have hev := evalOnPartition_iff_pruned (hv.cellsInParts oc hoc).1 hpart (d := a)
        (fun a' ha' => by rw [haAtom.1 a' ha']; exact ha)
      rw [haAtom.2 oc.pos] at hev
      constructor
      · rintro ⟨c, hc, hh⟩
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨⟨v, k'⟩, hkv, hcEq⟩ := List.mem_filterMap.mp h1
          dsimp only at hcEq
          split at hcEq
          · cases hcEq
            have hget : enc.concreteVals[k']? = some v := by simpa using List.mem_zipIdx_iff_getElem?.mp hkv
            obtain ⟨hk'lt, _⟩ := List.getElem?_eq_some_iff.mp hget
            simp only [holds] at hh
            rw [hh] at hcell; exact (hValNotCell k' hk'lt oc hoc hcell).elim
          · cases hcEq
        · obtain ⟨oc', hoc', hcEq⟩ := List.mem_filterMap.mp h2
          split at hcEq
          · rename_i hposEq; cases hcEq
            simp only [holds] at hh
            have hocEq : oc = oc' := Classical.byContradiction fun hne => hCellDisj oc hoc oc' hoc' hne d.1 ⟨hcell, hh⟩
            subst hocEq
            have hpe := beq_iff_eq.mp hposEq
            cases b with
            | true => exact hev.mp hpe
            | false => exact fun h => Bool.noConfusion (hpe.symm.trans (hev.mpr h))
          · cases hcEq
      · intro hgoal
        have hcb : oc.pos.contains a = b := by
          cases b with
          | true => exact hev.mpr hgoal
          | false =>
            cases hc' : oc.pos.contains a
            · rfl
            · exact (hgoal (hev.mp hc')).elim
        refine ⟨.lit (cellCls oc.idx) true, List.mem_append_right _ ?_, hcell⟩
        exact List.mem_filterMap.mpr ⟨oc, hoc, by simp only [hcb, beq_self_eq_true, ↓reduceIte]⟩
  have hdecDR : ∀ (r : DataRange) (hr : ∀ a ∈ atomsOfDataRange r, a ∈ p.allDataAtoms)
      (hl : ∀ l ∈ dataRangeOneOfLits r, l ∈ enc.lits) (pos : Bool)
      (d : { d : j.Object // j.classes dataCls d }),
      holds j d.1 (enc.encodeDR pos r) ↔ (if pos then dataHolds i (dataEmbed d) r else ¬ dataHolds i (dataEmbed d) r) := by
    intro r
    induction r with
    | complement r' ih =>
      intro hr hl pos d; simp only [FreeReifyEnc.encodeDR]
      rw [ih hr hl (!pos) d]; cases pos <;> simp [dataHolds]
    | intersection a b iha ihb =>
      intro hr hl pos d
      have ha : ∀ x ∈ atomsOfDataRange a, x ∈ p.allDataAtoms := fun x hx => hr x (List.mem_eraseDups.mpr (List.mem_append_left _ hx))
      have hb : ∀ x ∈ atomsOfDataRange b, x ∈ p.allDataAtoms := fun x hx => hr x (List.mem_eraseDups.mpr (List.mem_append_right _ hx))
      have hla : ∀ l ∈ dataRangeOneOfLits a, l ∈ enc.lits := fun l h => hl l (List.mem_append_left _ h)
      have hlb : ∀ l ∈ dataRangeOneOfLits b, l ∈ enc.lits := fun l h => hl l (List.mem_append_right _ h)
      cases pos with
      | true => simp [FreeReifyEnc.encodeDR, holds, iha ha hla, ihb hb hlb, dataHolds]
      | false =>
        simp only [FreeReifyEnc.encodeDR, holds, iha ha hla, ihb hb hlb, dataHolds, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : dataHolds i (dataEmbed d) a <;> simp [h1]
    | union a b iha ihb =>
      intro hr hl pos d
      have ha : ∀ x ∈ atomsOfDataRange a, x ∈ p.allDataAtoms := fun x hx => hr x (List.mem_eraseDups.mpr (List.mem_append_left _ hx))
      have hb : ∀ x ∈ atomsOfDataRange b, x ∈ p.allDataAtoms := fun x hx => hr x (List.mem_eraseDups.mpr (List.mem_append_right _ hx))
      have hla : ∀ l ∈ dataRangeOneOfLits a, l ∈ enc.lits := fun l h => hl l (List.mem_append_left _ h)
      have hlb : ∀ l ∈ dataRangeOneOfLits b, l ∈ enc.lits := fun l h => hl l (List.mem_append_right _ h)
      cases pos <;> simp [FreeReifyEnc.encodeDR, holds, iha ha hla, ihb hb hlb, dataHolds, not_or]
    | oneOf ls =>
      intro _ hl pos d
      have hid : ∀ k, k ∈ ((ls.filterMap decodeLiteral).map enc.valIdxOf).eraseDups ↔
          ∃ l ∈ ls, ∃ v, decodeLiteral l = some v ∧ enc.valIdxOf v = k := by
        intro k; simp only [List.mem_eraseDups, List.mem_map, List.mem_filterMap]
        exact ⟨fun ⟨v, ⟨l, hl', hdl⟩, hk⟩ => ⟨l, hl', v, hdl, hk⟩,
          fun ⟨l, hl', v, hdl, hk⟩ => ⟨v, ⟨l, hl', hdl⟩, hk⟩⟩
      have hmemIff : (∃ k ∈ ((ls.filterMap decodeLiteral).map enc.valIdxOf).eraseDups,
          d.1 = j.individuals (.named (valInd k))) ↔ dataHolds i (dataEmbed d) (.oneOf ls) := by
        constructor
        · rintro ⟨k, hk, hdeq⟩
          obtain ⟨l, hls, v, hdl, rfl⟩ := (hid k).mp hk
          have hvIn := hv.litsInVals l (hl l hls) v hdl
          have hEq : d = ⟨j.individuals (.named (valInd (idxOfList enc.concreteVals v))),
              hValData _ (idxOfList_lt hvIn)⟩ := Subtype.ext hdeq
          refine ⟨l, hls, ?_⟩
          have hlv : i.literalValue l = .inl v := i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl)
          rw [hEq, hlv, hvals _ (idxOfList_lt hvIn), getElem_idxOfList hvIn]
        · rintro ⟨l, hls, hly⟩
          obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode l (hl l hls))
          have hvIn := hv.litsInVals l (hl l hls) v hdl
          have hlv : i.literalValue l = .inl v := i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl)
          have hEmb : dataEmbed ⟨j.individuals (.named (valInd (idxOfList enc.concreteVals v))),
              hValData _ (idxOfList_lt hvIn)⟩ = dataEmbed d := by
            rw [hvals _ (idxOfList_lt hvIn), getElem_idxOfList hvIn, ← hlv, hly]
          have hdEq := congrArg Subtype.val (hinj hEmb)
          exact ⟨enc.valIdxOf v, (hid _).mpr ⟨l, hls, v, hdl, rfl⟩, hdEq.symm⟩
      cases pos with
      | true =>
        simp only [FreeReifyEnc.encodeDR, ↓reduceIte, disjList_holds_iff, List.mem_map, holds]
        rw [← hmemIff]
        exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, he⟩ => ⟨k, hk, he⟩, fun ⟨k, hk, he⟩ => ⟨_, ⟨k, hk, rfl⟩, he⟩⟩
      | false =>
        simp only [FreeReifyEnc.encodeDR, Bool.false_eq_true, ↓reduceIte, conjList_holds_iff,
          List.mem_map, holds]
        rw [← hmemIff]
        simp only [not_exists, not_and]
        exact ⟨fun h k hk => h _ ⟨k, hk, rfl⟩, fun h _ ⟨k, hk, hceq⟩ => by subst hceq; exact h k hk⟩
    | datatype t =>
      intro hr _ pos d
      simp only [FreeReifyEnc.encodeDR]
      by_cases hlit : t = literalDatatype
      · subst hlit; cases pos <;> simp [holds, dataHolds, i.literalDatatypeExt]
      · simp only [beq_false_of_ne hlit, ↓reduceIte]
        by_cases hsup : supportedDatatype t = true
        · simp only [hsup, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hmemA : .datatype t ∈ p.allDataAtoms := hr _ (List.mem_singleton_self _)
          have hwid : isWiderExactAtom (.datatype t) = true := by
            rcases hv.atomsAdmissible _ hmemA with h1 | h2
            · exact h1
            · simp [isFreeDatatypeAtom, hsup] at h2
          have hbi : .datatype t ∈ enc.builtinAtoms := by
            rw [hv.builtinEq, List.mem_eraseDups, List.mem_filter]
            exact ⟨hmemA, by simp [isBuiltinNonLitAtom, hlit, hwid]⟩
          exact hdecBuiltin (.datatype t) hbi pos d
        · have hsf : supportedDatatype t = false := Bool.eq_false_iff.mpr hsup
          simp only [hsf, Bool.not_false, ↓reduceIte]
          have hnb : ¬ realDatatypeMap.builtin t := by
            change ¬ (supportedDatatype t = true); simp [hsf]
          have hdtIff : i.datatypes t (dataEmbed d) ↔ j.classes (dtCls t) d.1 := by
            simp only [i, hlit, ↓reduceIte, hnb]
            exact ⟨fun ⟨d', hde, hdt⟩ => hinj hde ▸ hdt, fun hdt => ⟨d, rfl, hdt⟩⟩
          cases pos <;> simp [holds, dataHolds, hdtIff]
    | restriction t fs =>
      intro hr _ pos d
      have hmemA : .restriction t fs ∈ p.allDataAtoms := hr _ (List.mem_singleton_self _)
      have hwid : isWiderExactAtom (.restriction t fs) = true := by
        rcases hv.atomsAdmissible _ hmemA with h1 | h2
        · exact h1
        · simp [isFreeDatatypeAtom] at h2
      have hbi : .restriction t fs ∈ enc.builtinAtoms := by
        rw [hv.builtinEq, List.mem_eraseDups, List.mem_filter]
        exact ⟨hmemA, by simp [isBuiltinNonLitAtom, hwid]⟩
      exact hdecBuiltin (.restriction t fs) hbi pos d
  -- Key Concept transfer lemma on `x : i.Object`
  have hdecConcept : ∀ (c : Concept),
      (∀ r ∈ conceptObjProps c, r ≠ topObjectProperty → r ≠ bottomObjectProperty → r ∈ enc.objProps) →
      (∀ a ∈ c.individuals, a ∈ p.allIndividuals) →
      (∀ dp ∈ c.dataPropsOf, dp ∈ enc.dataProps) →
      (∀ d ∈ c.dataRangesOf, ∀ a ∈ atomsOfDataRange d, a ∈ p.allDataAtoms) →
      (∀ d ∈ c.dataRangesOf, ∀ l ∈ dataRangeOneOfLits d, l ∈ enc.lits) →
      (∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits) →
      ∀ x : i.Object, holds j x.1 (enc.encodeConcept c) ↔ holds i x c := by
    intro c
    induction c with
    | top => intro _ _ _ _ _ _ _; simp [FreeReifyEnc.encodeConcept, holds]
    | bottom => intro _ _ _ _ _ _ _; simp [FreeReifyEnc.encodeConcept, holds]
    | lit a b => intro _ _ _ _ _ _ x; cases b <;> simp [FreeReifyEnc.encodeConcept, holds, hi_cls]
    | nom a b =>
      intro _ hiA _ _ _ _ x
      have h1 := hi_ind a (hiA a (List.mem_singleton_self _))
      have heq : x.1 = j.individuals a ↔ x = i.individuals a :=
        ⟨fun h => Subtype.ext (h.trans h1.symm), fun h => by rw [h, h1]⟩
      cases b with
      | true => exact heq
      | false => exact not_congr heq
    | self r b =>
      intro _ _ _ _ _ _ x
      cases b <;> simp [FreeReifyEnc.encodeConcept, holds, hi_oriented]
    | conj a b iha ihb =>
      intro hop hiA hdp hdr hdl hl x
      simp only [FreeReifyEnc.encodeConcept, holds]
      exact and_congr
        (iha (fun r hr => hop r (List.mem_append_left _ hr)) (fun a' h => hiA a' (List.mem_append_left _ h))
          (fun dp h => hdp dp (List.mem_append_left _ h)) (fun d h => hdr d (List.mem_append_left _ h))
          (fun d h => hdl d (List.mem_append_left _ h)) (fun l h => hl l (List.mem_append_left _ h)) x)
        (ihb (fun r hr => hop r (List.mem_append_right _ hr)) (fun a' h => hiA a' (List.mem_append_right _ h))
          (fun dp h => hdp dp (List.mem_append_right _ h)) (fun d h => hdr d (List.mem_append_right _ h))
          (fun d h => hdl d (List.mem_append_right _ h)) (fun l h => hl l (List.mem_append_right _ h)) x)
    | disj a b iha ihb =>
      intro hop hiA hdp hdr hdl hl x
      simp only [FreeReifyEnc.encodeConcept, holds]
      exact or_congr
        (iha (fun r hr => hop r (List.mem_append_left _ hr)) (fun a' h => hiA a' (List.mem_append_left _ h))
          (fun dp h => hdp dp (List.mem_append_left _ h)) (fun d h => hdr d (List.mem_append_left _ h))
          (fun d h => hdl d (List.mem_append_left _ h)) (fun l h => hl l (List.mem_append_left _ h)) x)
        (ihb (fun r hr => hop r (List.mem_append_right _ hr)) (fun a' h => hiA a' (List.mem_append_right _ h))
          (fun dp h => hdp dp (List.mem_append_right _ h)) (fun d h => hdr d (List.mem_append_right _ h))
          (fun d h => hdl d (List.mem_append_right _ h)) (fun l h => hl l (List.mem_append_right _ h)) x)
    | some r c ih =>
      intro hop hiA hdp hdr hdl hl x
      have hop' : ∀ r' ∈ conceptObjProps c, r' ≠ topObjectProperty → r' ≠ bottomObjectProperty → r' ∈ enc.objProps :=
        fun r' hr' => hop r' (List.mem_cons_of_mem _ hr')
      simp only [FreeReifyEnc.encodeConcept, holds]
      by_cases ht : r.1 = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        exact ⟨fun ⟨u, hu, huObj, huc⟩ => ⟨⟨u, huObj⟩, (hi_oriented r x ⟨u, huObj⟩).mpr hu,
            (ih hop' hiA hdp hdr hdl hl ⟨u, huObj⟩).mp huc⟩,
          fun ⟨y, hy, hyc⟩ => ⟨y.1, (hi_oriented r x y).mp hy, y.2, (ih hop' hiA hdp hdr hdl hl y).mpr hyc⟩⟩
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have hclose : ∀ u, holdsOriented j r x.1 u → j.classes objCls u := by
          intro u hru
          by_cases hb : r.1 = bottomObjectProperty
          · exfalso; cases r.2 <;> simp [holdsOriented, hb, j.bottomObjectExt] at hru
          · have hrIn := hop r.1 (List.mem_cons_self ..) ht hb
            cases hdir : r.2 <;> simp only [holdsOriented, hdir, Bool.false_eq_true, ↓reduceIte] at hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).1 hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).2 hru
        exact ⟨fun ⟨u, hu, huc⟩ => ⟨⟨u, hclose u hu⟩, (hi_oriented r x ⟨u, hclose u hu⟩).mpr hu,
            (ih hop' hiA hdp hdr hdl hl ⟨u, hclose u hu⟩).mp huc⟩,
          fun ⟨y, hy, hyc⟩ => ⟨y.1, (hi_oriented r x y).mp hy, (ih hop' hiA hdp hdr hdl hl y).mpr hyc⟩⟩
    | all r c ih =>
      intro hop hiA hdp hdr hdl hl x
      have hop' : ∀ r' ∈ conceptObjProps c, r' ≠ topObjectProperty → r' ≠ bottomObjectProperty → r' ∈ enc.objProps :=
        fun r' hr' => hop r' (List.mem_cons_of_mem _ hr')
      simp only [FreeReifyEnc.encodeConcept, holds]
      by_cases ht : r.1 = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        exact ⟨fun hall y hy => (ih hop' hiA hdp hdr hdl hl y).mp ((hall y.1 ((hi_oriented r x y).mp hy)).resolve_left (fun h => h y.2)),
          fun hall u hu => by
            by_cases huObj : j.classes objCls u
            · exact .inr ((ih hop' hiA hdp hdr hdl hl ⟨u, huObj⟩).mpr (hall ⟨u, huObj⟩ ((hi_oriented r x ⟨u, huObj⟩).mpr hu)))
            · exact .inl huObj⟩
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have hclose : ∀ u, holdsOriented j r x.1 u → j.classes objCls u := by
          intro u hru
          by_cases hb : r.1 = bottomObjectProperty
          · exfalso; cases r.2 <;> simp [holdsOriented, hb, j.bottomObjectExt] at hru
          · have hrIn := hop r.1 (List.mem_cons_self ..) ht hb
            cases hdir : r.2 <;> simp only [holdsOriented, hdir, Bool.false_eq_true, ↓reduceIte] at hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).1 hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).2 hru
        exact ⟨fun hall y hy => (ih hop' hiA hdp hdr hdl hl y).mp (hall y.1 ((hi_oriented r x y).mp hy)),
          fun hall u hu => (ih hop' hiA hdp hdr hdl hl ⟨u, hclose u hu⟩).mpr (hall ⟨u, hclose u hu⟩ ((hi_oriented r x ⟨u, hclose u hu⟩).mpr hu))⟩
    | min n r c ih =>
      intro hop hiA hdp hdr hdl hl x
      have hop' : ∀ r' ∈ conceptObjProps c, r' ≠ topObjectProperty → r' ≠ bottomObjectProperty → r' ∈ enc.objProps :=
        fun r' hr' => hop r' (List.mem_cons_of_mem _ hr')
      simp only [FreeReifyEnc.encodeConcept, holds]
      by_cases ht : r.1 = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        exact (atLeast_bij Subtype.val (fun _ _ _ _ h => Subtype.ext h)
          (fun y ⟨hy, hyc⟩ => ⟨(hi_oriented r x y).mp hy, y.2, (ih hop' hiA hdp hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨hu, huObj, huc⟩ => ⟨⟨u, huObj⟩, ⟨(hi_oriented r x ⟨u, huObj⟩).mpr hu,
            (ih hop' hiA hdp hdr hdl hl ⟨u, huObj⟩).mp huc⟩, rfl⟩)).symm
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have hclose : ∀ u, holdsOriented j r x.1 u → j.classes objCls u := by
          intro u hru
          by_cases hb : r.1 = bottomObjectProperty
          · exfalso; cases r.2 <;> simp [holdsOriented, hb, j.bottomObjectExt] at hru
          · have hrIn := hop r.1 (List.mem_cons_self ..) ht hb
            cases hdir : r.2 <;> simp only [holdsOriented, hdir, Bool.false_eq_true, ↓reduceIte] at hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).1 hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).2 hru
        exact (atLeast_bij Subtype.val (fun _ _ _ _ h => Subtype.ext h)
          (fun y ⟨hy, hyc⟩ => ⟨(hi_oriented r x y).mp hy, (ih hop' hiA hdp hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨hu, huc⟩ => ⟨⟨u, hclose u hu⟩, ⟨(hi_oriented r x ⟨u, hclose u hu⟩).mpr hu,
            (ih hop' hiA hdp hdr hdl hl ⟨u, hclose u hu⟩).mp huc⟩, rfl⟩)).symm
    | max n r c ih =>
      intro hop hiA hdp hdr hdl hl x
      have hop' : ∀ r' ∈ conceptObjProps c, r' ≠ topObjectProperty → r' ≠ bottomObjectProperty → r' ∈ enc.objProps :=
        fun r' hr' => hop r' (List.mem_cons_of_mem _ hr')
      simp only [FreeReifyEnc.encodeConcept, holds]
      apply not_congr
      by_cases ht : r.1 = topObjectProperty
      · simp only [ht, beq_self_eq_true, ↓reduceIte, holds]
        exact (atLeast_bij Subtype.val (fun _ _ _ _ h => Subtype.ext h)
          (fun y ⟨hy, hyc⟩ => ⟨(hi_oriented r x y).mp hy, y.2, (ih hop' hiA hdp hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨hu, huObj, huc⟩ => ⟨⟨u, huObj⟩, ⟨(hi_oriented r x ⟨u, huObj⟩).mpr hu,
            (ih hop' hiA hdp hdr hdl hl ⟨u, huObj⟩).mp huc⟩, rfl⟩)).symm
      · simp only [beq_false_of_ne ht, ↓reduceIte]
        have hclose : ∀ u, holdsOriented j r x.1 u → j.classes objCls u := by
          intro u hru
          by_cases hb : r.1 = bottomObjectProperty
          · exfalso; cases r.2 <;> simp [holdsOriented, hb, j.bottomObjectExt] at hru
          · have hrIn := hop r.1 (List.mem_cons_self ..) ht hb
            cases hdir : r.2 <;> simp only [holdsOriented, hdir, Bool.false_eq_true, ↓reduceIte] at hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).1 hru
            · exact (hObjClosed r.1 hrIn x.1 u x.2).2 hru
        exact (atLeast_bij Subtype.val (fun _ _ _ _ h => Subtype.ext h)
          (fun y ⟨hy, hyc⟩ => ⟨(hi_oriented r x y).mp hy, (ih hop' hiA hdp hdr hdl hl y).mpr hyc⟩)
          (fun u ⟨hu, huc⟩ => ⟨⟨u, hclose u hu⟩, ⟨(hi_oriented r x ⟨u, hclose u hu⟩).mpr hu,
            (ih hop' hiA hdp hdr hdl hl ⟨u, hclose u hu⟩).mp huc⟩, rfl⟩)).symm
    | dataSome dp d =>
      intro _ _ hdp hdr hdl _ x
      have hdpIn := hdp dp (List.mem_singleton_self _)
      have ⟨hnt, hnb⟩ := hv.noTopBotDP dp (hv.dataPropsEq ▸ hdpIn)
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, i, hnt, hnb, ↓reduceIte]
      exact ⟨fun ⟨u, hu, huc⟩ => ⟨dataEmbed ⟨u, hDPData dp hdpIn x.1 u x.2 hu⟩,
          ⟨⟨u, hDPData dp hdpIn x.1 u x.2 hu⟩, rfl, hu⟩,
          (hdecDR d hd hl' true ⟨u, hDPData dp hdpIn x.1 u x.2 hu⟩).mp huc⟩,
        fun ⟨_, ⟨d', rfl, hd'⟩, hdh⟩ => ⟨d'.1, hd', (hdecDR d hd hl' true d').mpr hdh⟩⟩
    | dataAll dp d =>
      intro _ _ hdp hdr hdl _ x
      have hdpIn := hdp dp (List.mem_singleton_self _)
      have ⟨hnt, hnb⟩ := hv.noTopBotDP dp (hv.dataPropsEq ▸ hdpIn)
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, i, hnt, hnb, ↓reduceIte]
      exact ⟨fun hall _ ⟨d', hde, hd'⟩ => by subst hde; exact (hdecDR d hd hl' true d').mp (hall d'.1 hd'),
        fun hall u hu => (hdecDR d hd hl' true ⟨u, hDPData dp hdpIn x.1 u x.2 hu⟩).mpr
          (hall _ ⟨⟨u, hDPData dp hdpIn x.1 u x.2 hu⟩, rfl, hu⟩)⟩
    | dataValue dp l b =>
      intro _ _ hdp _ _ hl x
      have hdpIn := hdp dp (List.mem_singleton_self _)
      have ⟨hnt, hnb⟩ := hv.noTopBotDP dp (hv.dataPropsEq ▸ hdpIn)
      have hlIn := hl l (List.mem_singleton_self _)
      obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode l hlIn)
      have hvIn := hv.litsInVals l hlIn v hdl
      have hidx : enc.litIdxOf l = idxOfList enc.concreteVals v := by
        simp [FreeReifyEnc.litIdxOf, FreeReifyEnc.valIdxOf, hdl]
      have hklt : enc.litIdxOf l < enc.concreteVals.length := by rw [hidx]; exact idxOfList_lt hvIn
      have hlv : i.literalValue l = .inl v := by
        rw [i.lexicalAgreement l (.inl v) (realDatatypeMap_lexical l v hdl)]; rfl
      have hValEmb : dataEmbed ⟨j.individuals (.named (valInd (enc.litIdxOf l))), hValData _ hklt⟩ =
          i.literalValue l := by
        rw [hlv]
        have h1 := hvals (enc.litIdxOf l) hklt (hValData _ hklt)
        rw [h1]; congr 1
        have hget : ∀ {a b : Nat} (ha : a < enc.concreteVals.length) (hb : b < enc.concreteVals.length),
            a = b → enc.concreteVals[a] = enc.concreteVals[b] := fun _ _ h => by subst h; rfl
        exact (hget hklt (idxOfList_lt hvIn) hidx).trans (getElem_idxOfList hvIn)
      cases b with
      | true =>
        simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, i, hnt, hnb, ↓reduceIte]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨⟨_, hValData _ hklt⟩, hValEmb, hu⟩
        · rintro ⟨d', hde, hd'⟩
          have hdEq : d' = ⟨_, hValData _ hklt⟩ := hinj (hde.trans hValEmb.symm)
          rw [hdEq] at hd'
          exact ⟨_, hd', rfl⟩
      | false =>
        simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, i, hnt, hnb, ↓reduceIte]
        constructor
        · rintro hall ⟨d', hde, hd'⟩
          have hdEq : d' = ⟨_, hValData _ hklt⟩ := hinj (hde.trans hValEmb.symm)
          rw [hdEq] at hd'
          exact hall _ hd' rfl
        · intro hall u hu heq
          subst heq
          exact hall ⟨⟨_, hValData _ hklt⟩, hValEmb, hu⟩
    | dataMin n dp d =>
      intro _ _ hdp hdr hdl _ x
      have hdpIn := hdp dp (List.mem_singleton_self _)
      have ⟨hnt, hnb⟩ := hv.noTopBotDP dp (hv.dataPropsEq ▸ hdpIn)
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, i, hnt, hnb, ↓reduceIte]
      have h1 : AtLeast n (fun u : j.Object =>
            j.objectProperties (dpProp dp) x.1 u ∧ holds j u (enc.encodeDR true d)) ↔
          AtLeast n (fun u : { u : j.Object // j.classes dataCls u } =>
            j.objectProperties (dpProp dp) x.1 u.1 ∧ holds j u.1 (enc.encodeDR true d)) :=
        (atLeast_bij Subtype.val (fun _ _ _ _ h => Subtype.ext h)
          (fun _ hu => hu)
          (fun u hu => ⟨⟨u, hDPData dp hdpIn x.1 u x.2 hu.1⟩, hu, rfl⟩)).symm
      have h2 : AtLeast n (fun u : { u : j.Object // j.classes dataCls u } =>
            j.objectProperties (dpProp dp) x.1 u.1 ∧ holds j u.1 (enc.encodeDR true d)) ↔
          AtLeast n (fun y : RealValue =>
            (∃ d', dataEmbed d' = y ∧ j.objectProperties (dpProp dp) x.1 d'.1) ∧ dataHolds i y d) :=
        atLeast_bij dataEmbed (fun _ _ _ _ h => hinj h)
          (fun u ⟨hu, huc⟩ => ⟨⟨u, rfl, hu⟩, (hdecDR d hd hl' true u).mp huc⟩)
          (fun _ ⟨⟨u, hde, hu⟩, hyd⟩ => ⟨u, ⟨hu, (hdecDR d hd hl' true u).mpr (hde.symm ▸ hyd)⟩, hde⟩)
      exact h1.trans h2
    | dataMax n dp d =>
      intro _ _ hdp hdr hdl _ x
      have hdpIn := hdp dp (List.mem_singleton_self _)
      have ⟨hnt, hnb⟩ := hv.noTopBotDP dp (hv.dataPropsEq ▸ hdpIn)
      have hd := hdr d (List.mem_singleton_self _)
      have hl' := hdl d (List.mem_singleton_self _)
      simp only [FreeReifyEnc.encodeConcept, holds, holdsOriented, i, hnt, hnb, ↓reduceIte]
      apply not_congr
      have h1 : AtLeast (n + 1) (fun u : j.Object =>
            j.objectProperties (dpProp dp) x.1 u ∧ holds j u (enc.encodeDR true d)) ↔
          AtLeast (n + 1) (fun u : { u : j.Object // j.classes dataCls u } =>
            j.objectProperties (dpProp dp) x.1 u.1 ∧ holds j u.1 (enc.encodeDR true d)) :=
        (atLeast_bij Subtype.val (fun _ _ _ _ h => Subtype.ext h)
          (fun _ hu => hu)
          (fun u hu => ⟨⟨u, hDPData dp hdpIn x.1 u x.2 hu.1⟩, hu, rfl⟩)).symm
      have h2 : AtLeast (n + 1) (fun u : { u : j.Object // j.classes dataCls u } =>
            j.objectProperties (dpProp dp) x.1 u.1 ∧ holds j u.1 (enc.encodeDR true d)) ↔
          AtLeast (n + 1) (fun y : RealValue =>
            (∃ d', dataEmbed d' = y ∧ j.objectProperties (dpProp dp) x.1 d'.1) ∧ dataHolds i y d) :=
        atLeast_bij dataEmbed (fun _ _ _ _ h => hinj h)
          (fun u ⟨hu, huc⟩ => ⟨⟨u, rfl, hu⟩, (hdecDR d hd hl' true u).mp huc⟩)
          (fun _ ⟨⟨u, hde, hu⟩, hyd⟩ => ⟨u, ⟨hu, (hdecDR d hd hl' true u).mpr (hde.symm ▸ hyd)⟩, hde⟩)
      exact h1.trans h2
  -- Membership helpers for `p.allConcepts`, `enc.objProps`, `enc.dataProps`, `p.allIndividuals`, `enc.lits`
  have hmemAtoms : ∀ d ∈ p.allDataRanges, ∀ a ∈ atomsOfDataRange d, a ∈ p.allDataAtoms :=
    fun d hd a ha => List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d, hd, ha⟩)
  have hmemOneOfLits : ∀ d ∈ p.allDataRanges, ∀ l ∈ dataRangeOneOfLits d, l ∈ enc.lits := fun d hd l hl => by
    rw [hv.litsEq]; exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, hl⟩))
  have hmemConcLits : ∀ c ∈ p.allConcepts, ∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits := fun c hc l hl => by
    rw [hv.litsEq]
    exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hl⟩)))))
  have hmemConcDR : ∀ c ∈ p.allConcepts, ∀ d ∈ c.dataRangesOf, d ∈ p.allDataRanges :=
    fun c hc d hd => List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
  have hmemConcDP : ∀ c ∈ p.allConcepts, ∀ dp ∈ c.dataPropsOf, dp ∈ enc.dataProps := fun c hc dp hdp => by
    rw [hv.dataPropsEq]
    exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨c, hc, hdp⟩))))))))
  have hmemConcOP : ∀ c ∈ p.allConcepts, ∀ r ∈ conceptObjProps c,
      r ≠ topObjectProperty → r ≠ bottomObjectProperty → r ∈ enc.objProps := fun c hc r hr hnt hnb => by
    rw [hv.objPropsEq]
    refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ?_, by simp [hnt, hnb]⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hr⟩)))))))))
  have hmemAllInds : ∀ a ∈ p.allIndividuals, a ∈ p.allIndividuals := fun _ h => h
  have hconcInds : ∀ c ∈ p.allConcepts, ∀ a ∈ c.individuals, a ∈ p.allIndividuals := by
    intro c hc a ha
    rw [Problem.allIndividuals, List.mem_eraseDups]
    simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with rfl | ((⟨q, hq, hqm⟩ | ⟨k, hk, rfl⟩) | ⟨⟨b, c'⟩, hca, rfl⟩)
    · simp only [List.mem_append]; left; left; left; left; left; left; left; left; left; exact ha
    · simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; left; left; right
      refine ⟨q, hq, ?_⟩
      rcases hqm with rfl | rfl | hnil
      · exact .inl ha
      · exact .inr ha
      · cases hnil
    · simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; left; right; exact ⟨k, hk, ha⟩
    · simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; right; exact ⟨(b, c'), hca, List.mem_cons_of_mem _ ha⟩
  -- Build `p.Models i`
  refine ⟨i, ?_, ⟨j.individuals (.named objWit), hWitObj⟩, by rw [hrootTop]; trivial⟩
  refine {
    tbox := fun q hq x hx => ?_
    rules := fun rs hrs x y hxy => ?_
    chains := fun c hc x y hpath => ?_
    reflexive := fun r hr x => ?_
    irreflexive := fun r hr x hx => ?_
    asymmetric := fun r hr x y h1 h2 => ?_
    disjoint := fun rs hrs x y ⟨h1, h2⟩ => ?_
    subData := fun rs hrs x y hxy => ?_
    disjointData := fun rs hrs x y ⟨h1, h2⟩ => ?_
    funcData := fun dp hdp x y z h1 h2 => ?_
    dataRanges := fun rd hrd x y hxy => ?_
    keys := fun k hk x y hkx hky hnx hny hobj _ => ?_
    classAssertions := fun ac hac => ?_
    objAssertions := fun rab hrab => ?_
    negObjAssertions := fun rab hrab h => ?_
    sameInds := fun ab hab => ?_
    diffInds := fun ab hab h => ?_
    dataAssertions := fun ral hral => ?_
    negDataAssertions := fun ral hral h => ?_ }
  · -- tbox
    have hsubIn : q.sub ∈ p.allConcepts :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_self ..⟩)))
    have hsupIn : q.sup ∈ p.allConcepts :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨q, hq, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)))
    have hmem : ⟨.conj (.lit objCls true) (enc.encodeConcept q.sub), enc.encodeConcept q.sup⟩ ∈
        (enc.reifyProblem p).tbox := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
      right; exact ⟨q, hq, rfl⟩
    have hsubJ := (hdecConcept q.sub (hmemConcOP _ hsubIn) (hconcInds _ hsubIn) (hmemConcDP _ hsubIn)
      (fun d hd => hmemAtoms d (hmemConcDR _ hsubIn d hd)) (fun d hd => hmemOneOfLits d (hmemConcDR _ hsubIn d hd))
      (hmemConcLits _ hsubIn) x).mpr hx
    exact (hdecConcept q.sup (hmemConcOP _ hsupIn) (hconcInds _ hsupIn) (hmemConcDP _ hsupIn)
      (fun d hd => hmemAtoms d (hmemConcDR _ hsupIn d hd)) (fun d hd => hmemOneOfLits d (hmemConcDR _ hsupIn d hd))
      (hmemConcLits _ hsupIn) x).mp (hmj.tbox _ hmem x.1 ⟨x.2, hsubJ⟩)
  · -- rules
    exact (hi_oriented rs.2 x y).mpr (hmj.rules rs (List.mem_append_left _ hrs) x.1 y.1 ((hi_oriented rs.1 x y).mp hxy))
  · -- chains
    have hpathJ : ∀ (bs : List OrientedRole) (x y : i.Object), objPath i bs x y → objPath j bs x.1 y.1 := by
      intro bs; induction bs with
      | nil => intro x y h; rw [h]; rfl
      | cons r rest ih =>
        intro x y ⟨z, hxz, hzy⟩; exact ⟨z.1, (hi_oriented r x z).mp hxz, ih z y hzy⟩
    exact (hi_prop c.head x y).mpr (hmj.chains c hc x.1 y.1 (hpathJ c.body x y hpath))
  · -- reflexive
    exact (hi_prop r x x).mpr (hmj.reflexive r hr x.1)
  · -- irreflexive
    exact hmj.irreflexive r hr x.1 ((hi_prop r x x).mp hx)
  · -- asymmetric
    exact hmj.asymmetric r hr x.1 y.1 ((hi_prop r x y).mp h1) ((hi_prop r y x).mp h2)
  · -- disjoint
    exact hmj.disjoint rs (List.mem_append_left _ hrs) x.1 y.1
      ⟨(hi_oriented rs.1 x y).mp h1, (hi_oriented rs.2 x y).mp h2⟩
  · -- subData
    have h1In : rs.1 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rs, hrs, List.mem_cons_self ..⟩)))))))
    have h2In : rs.2 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rs, hrs, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)))))))
    have ⟨hnt1, hnb1⟩ := hv.noTopBotDP rs.1 h1In
    have ⟨hnt2, hnb2⟩ := hv.noTopBotDP rs.2 h2In
    simp only [i, hnt1, hnb1, hnt2, hnb2, ↓reduceIte] at hxy ⊢
    obtain ⟨d, rfl, hd⟩ := hxy
    have hmem : ((dpProp rs.1, false), (dpProp rs.2, false)) ∈ (enc.reifyProblem p).rules :=
      List.mem_append_right _ (List.mem_map.mpr ⟨rs, hrs, rfl⟩)
    exact ⟨d, rfl, hmj.rules _ hmem x.1 d.1 hd⟩
  · -- disjointData
    have h1In : rs.1 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rs, hrs, List.mem_cons_self ..⟩))))))
    have h2In : rs.2 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rs, hrs, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩))))))
    have ⟨hnt1, hnb1⟩ := hv.noTopBotDP rs.1 h1In
    have ⟨hnt2, hnb2⟩ := hv.noTopBotDP rs.2 h2In
    simp only [i, hnt1, hnb1, hnt2, hnb2, ↓reduceIte] at h1 h2
    obtain ⟨d1, hde1, hd1⟩ := h1
    obtain ⟨d2, hde2, hd2⟩ := h2
    have hdeq : d1 = d2 := hinj (hde1.trans hde2.symm)
    subst hdeq
    have hmem : ((dpProp rs.1, false), (dpProp rs.2, false)) ∈ (enc.reifyProblem p).chars.disjoint :=
      List.mem_append_right _ (List.mem_map.mpr ⟨rs, hrs, rfl⟩)
    exact hmj.disjoint _ hmem x.1 d1.1 ⟨hd1, hd2⟩
  · -- funcData
    have hdpIn : dp ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hdp))))
    have ⟨hnt, hnb⟩ := hv.noTopBotDP dp hdpIn
    simp only [i, hnt, hnb, ↓reduceIte] at h1 h2
    obtain ⟨d1, rfl, hd1⟩ := h1
    obtain ⟨d2, rfl, hd2⟩ := h2
    by_cases he : d1 = d2
    · rw [he]
    · exfalso
      have hmem : ⟨.lit objCls true, .max 1 (dpProp dp, false) .top⟩ ∈ (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; right; exact ⟨dp, hdp, rfl⟩
      have hmax := hmj.tbox _ hmem x.1 x.2
      apply hmax
      refine ⟨[d1.1, d2.1], rfl, ?_, fun u hu => ?_⟩
      · simp [List.nodup_cons]; exact fun h => he (Subtype.ext h)
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨hd1, trivial⟩
        · rw [List.mem_singleton.mp hu']; exact ⟨hd2, trivial⟩
  · -- dataRanges
    have hdpIn : rd.1 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨rd, hrd, rfl⟩))))))))
    have ⟨hnt, hnb⟩ := hv.noTopBotDP rd.1 hdpIn
    simp only [i, hnt, hnb, ↓reduceIte] at hxy
    obtain ⟨d, rfl, hd⟩ := hxy
    have hmem : ⟨.lit objCls true, .all (dpProp rd.1, false) (enc.encodeDR true rd.2)⟩ ∈
        (enc.reifyProblem p).tbox := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
      left; right; exact ⟨rd, hrd, rfl⟩
    have hdIn : rd.2 ∈ p.allDataRanges := List.mem_append_right _ (List.mem_map.mpr ⟨rd, hrd, rfl⟩)
    exact (hdecDR rd.2 (hmemAtoms _ hdIn) (hmemOneOfLits _ hdIn) true d).mp (hmj.tbox _ hmem x.1 x.2 d.1 hd)
  · -- keys
    have hkclsIn : k.cls ∈ p.allConcepts :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, hk, rfl⟩)))
    have hmem : { k with cls := .conj (.lit objCls true) (enc.encodeConcept k.cls), dataProps := [] } ∈
        (enc.reifyProblem p).keys := List.mem_map.mpr ⟨k, hk, rfl⟩
    have hkxJ := (hdecConcept k.cls (hmemConcOP _ hkclsIn) (hconcInds _ hkclsIn) (hmemConcDP _ hkclsIn)
      (fun d hd => hmemAtoms d (hmemConcDR _ hkclsIn d hd)) (fun d hd => hmemOneOfLits d (hmemConcDR _ hkclsIn d hd))
      (hmemConcLits _ hkclsIn) x).mpr hkx
    have hkyJ := (hdecConcept k.cls (hmemConcOP _ hkclsIn) (hconcInds _ hkclsIn) (hmemConcDP _ hkclsIn)
      (fun d hd => hmemAtoms d (hmemConcDR _ hkclsIn d hd)) (fun d hd => hmemOneOfLits d (hmemConcDR _ hkclsIn d hd))
      (hmemConcLits _ hkclsIn) y).mpr hky
    have hEq := hmj.keys _ hmem x.1 y.1 ⟨x.2, hkxJ⟩ ⟨y.2, hkyJ⟩ hnx hny
      (fun r hr => by
        obtain ⟨z, hnz, h1, h2⟩ := hobj r hr
        exact ⟨z.1, hnz, (hi_oriented r x z).mp h1, (hi_oriented r y z).mp h2⟩)
      (fun _ h => by cases h)
    exact Subtype.ext hEq
  · -- classAssertions
    have hcIn : ac.2 ∈ p.allConcepts :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨ac, hac, rfl⟩))
    have haIn : ac.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; right; exact ⟨ac, hac, List.mem_cons_self ..⟩
    have hmem : (ac.1, enc.encodeConcept ac.2) ∈ (enc.reifyProblem p).classAssertions :=
      List.mem_append_right _ (List.mem_map.mpr ⟨ac, hac, rfl⟩)
    have hh := hmj.classAssertions _ hmem
    rw [← hi_ind ac.1 haIn] at hh
    exact (hdecConcept ac.2 (hmemConcOP _ hcIn) (hconcInds _ hcIn) (hmemConcDP _ hcIn)
      (fun d hd => hmemAtoms d (hmemConcDR _ hcIn d hd)) (fun d hd => hmemOneOfLits d (hmemConcDR _ hcIn d hd))
      (hmemConcLits _ hcIn) (i.individuals ac.1)).mp hh
  · -- objAssertions
    have haIn : rab.2.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rab, hrab, List.mem_cons_self ..⟩
    have hbIn : rab.2.2 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rab, hrab, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    rw [hi_prop, hi_ind _ haIn, hi_ind _ hbIn]
    exact hmj.objAssertions rab (List.mem_append_left _ hrab)
  · -- negObjAssertions
    have haIn : rab.2.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rab, hrab, List.mem_cons_self ..⟩
    have hbIn : rab.2.2 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rab, hrab, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    rw [hi_prop, hi_ind _ haIn, hi_ind _ hbIn] at h
    exact hmj.negObjAssertions rab (List.mem_append_left _ hrab) h
  · -- sameInds
    have haIn : ab.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; right; exact ⟨ab, hab, List.mem_cons_self ..⟩
    have hbIn : ab.2 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; left; right; exact ⟨ab, hab, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    exact Subtype.ext (by rw [hi_ind _ haIn, hi_ind _ hbIn]; exact hmj.sameInds ab hab)
  · -- diffInds
    have haIn : ab.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; right; exact ⟨ab, hab, List.mem_cons_self ..⟩
    have hbIn : ab.2 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_flatMap]
      left; left; right; exact ⟨ab, hab, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
    have h1 := congrArg Subtype.val h
    rw [hi_ind _ haIn, hi_ind _ hbIn] at h1
    exact hmj.diffInds ab (List.mem_append_left _ hab) h1
  · -- dataAssertions
    have hdpIn : ral.1 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ral, hral, rfl⟩)))
    have ⟨hnt, hnb⟩ := hv.noTopBotDP ral.1 hdpIn
    have haIn : ral.2.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_map]
      left; right; exact ⟨ral, hral, rfl⟩
    have hlIn : ral.2.2 ∈ enc.lits := by
      rw [hv.litsEq]
      exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ral, hral, rfl⟩)))))
    obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode _ hlIn)
    have hvIn := hv.litsInVals _ hlIn v hdl
    have hidx : enc.litIdxOf ral.2.2 = idxOfList enc.concreteVals v := by
      simp [FreeReifyEnc.litIdxOf, FreeReifyEnc.valIdxOf, hdl]
    have hklt : enc.litIdxOf ral.2.2 < enc.concreteVals.length := by rw [hidx]; exact idxOfList_lt hvIn
    have hmem : (dpProp ral.1, ral.2.1, .named (valInd (enc.litIdxOf ral.2.2))) ∈ (enc.reifyProblem p).objAssertions :=
      List.mem_append_right _ (List.mem_map.mpr ⟨ral, hral, rfl⟩)
    have hoa := hmj.objAssertions _ hmem
    simp only [i, hnt, hnb, ↓reduceIte]
    refine ⟨⟨j.individuals (.named (valInd (enc.litIdxOf ral.2.2))), hValData _ hklt⟩, ?_, ?_⟩
    · rw [realDatatypeMap_lexical _ v hdl]
      have h1 := hvals (enc.litIdxOf ral.2.2) hklt (hValData _ hklt)
      rw [h1]; congr 1
      have hget : ∀ {a b : Nat} (ha : a < enc.concreteVals.length) (hb : b < enc.concreteVals.length),
          a = b → enc.concreteVals[a] = enc.concreteVals[b] := fun _ _ h => by subst h; rfl
      exact (hget hklt (idxOfList_lt hvIn) hidx).trans (getElem_idxOfList hvIn)
    · rw [hi_ind _ haIn]; exact hoa
  · -- negDataAssertions
    have hdpIn : ral.1 ∈ p.allDataProps :=
      List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨ral, hral, rfl⟩))
    have ⟨hnt, hnb⟩ := hv.noTopBotDP ral.1 hdpIn
    have haIn : ral.2.1 ∈ p.allIndividuals := by
      rw [Problem.allIndividuals, List.mem_eraseDups]
      simp only [List.mem_append, List.mem_map]
      right; exact ⟨ral, hral, rfl⟩
    have hlIn : ral.2.2 ∈ enc.lits := by
      rw [hv.litsEq]
      exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨ral, hral, rfl⟩))))
    obtain ⟨v, hdl⟩ := Option.isSome_iff_exists.mp (hv.litsDecode _ hlIn)
    have hvIn := hv.litsInVals _ hlIn v hdl
    have hidx : enc.litIdxOf ral.2.2 = idxOfList enc.concreteVals v := by
      simp [FreeReifyEnc.litIdxOf, FreeReifyEnc.valIdxOf, hdl]
    have hklt : enc.litIdxOf ral.2.2 < enc.concreteVals.length := by rw [hidx]; exact idxOfList_lt hvIn
    have hmem : (dpProp ral.1, ral.2.1, .named (valInd (enc.litIdxOf ral.2.2))) ∈ (enc.reifyProblem p).negObjAssertions :=
      List.mem_append_right _ (List.mem_map.mpr ⟨ral, hral, rfl⟩)
    simp only [i, hnt, hnb, ↓reduceIte] at h
    obtain ⟨d', hde, hd'⟩ := h
    rw [realDatatypeMap_lexical _ v hdl] at hde
    have hValEmb : dataEmbed ⟨j.individuals (.named (valInd (enc.litIdxOf ral.2.2))), hValData _ hklt⟩ = .inl v := by
      have h1 := hvals (enc.litIdxOf ral.2.2) hklt (hValData _ hklt)
      rw [h1]; congr 1
      have hget : ∀ {a b : Nat} (ha : a < enc.concreteVals.length) (hb : b < enc.concreteVals.length),
          a = b → enc.concreteVals[a] = enc.concreteVals[b] := fun _ _ h => by subst h; rfl
      exact (hget hklt (idxOfList_lt hvIn) hidx).trans (getElem_idxOfList hvIn)
    have hdEq : d' = ⟨j.individuals (.named (valInd (enc.litIdxOf ral.2.2))), hValData _ hklt⟩ :=
      hinj (hde.trans hValEmb.symm)
    rw [hdEq, hi_ind _ haIn] at hd'
    exact hmj.negObjAssertions _ hmem hd'

/-- A dummy `Interpretation realDatatypeMap` used purely to apply `prunedWiderPartitions_unique`
    on concrete `RealValue`s. -/
private def realDummyInterp : Interpretation realDatatypeMap where
  Object := Unit
  objectNonempty := ⟨()⟩
  Data := RealValue
  dataNonempty := ⟨.inl (.boolean false)⟩
  embedValue := id
  embedValue_injective := fun h => h
  classes := fun c _ => c = thing
  objectProperties := fun r _ _ => r = topObjectProperty
  dataProperties := fun dp _ _ => dp = topDataProperty
  individuals := fun _ => ()
  datatypes := fun t y => if t = literalDatatype then True else realDatatypeMap.valueSpace t y
  literalValue := fun l => (realDatatypeMap.lexicalValue l).getD (.inl (.boolean false))
  lexicalAgreement := fun l v h => by simp only [h, Option.getD]; rfl
  named := fun _ => True
  namedIndividual := fun _ => trivial
  thingExt := fun _ => rfl
  nothingExt := fun _ h => by revert h; decide
  topObjectExt := fun _ _ => rfl
  bottomObjectExt := fun _ _ h => by revert h; decide
  topDataExt := fun _ _ => rfl
  bottomDataExt := fun _ _ h => by revert h; decide
  literalDatatypeExt := fun _ => by simp
  datatypeAgreement := fun t ht y => by
    have hnl : t ≠ literalDatatype := fun he => by subst he; exact realDatatypeMap.literal_not_builtin ht
    simp only [hnl, ↓reduceIte]
    exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨_, hv', he⟩ => he ▸ hv'⟩

private theorem reifyProblem_sat_bwd_countable {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) (hrootTop : p.root = .top)
    (hnoBnd : enc.hasBoundedCells = false)
    {j : Interpretation datatypeMap} (hmj : (enc.reifyProblem p).Models j)
    (code : j.Object → Nat) (hcode : Function.Injective code) :
    p.SatWith realDatatypeMap := by
  classical
  have hAllWit : ∀ oc ∈ enc.openCells, ∃ w, oc.witness = some w := by
    intro oc hoc
    unfold FreeReifyEnc.hasBoundedCells at hnoBnd
    cases hw : oc.witness with
    | some w => exact ⟨w, rfl⟩
    | none =>
      exfalso
      have : (enc.openCells.any fun c => c.witness.isNone) = true :=
        List.any_eq_true.mpr ⟨oc, hoc, by simp [hw]⟩
      rw [this] at hnoBnd; cases hnoBnd
  have hValNotCell : ∀ (k : Nat), k < enc.concreteVals.length → ∀ oc ∈ enc.openCells,
      ¬ j.classes (cellCls oc.idx) (j.individuals (.named (valInd k))) := by
    intro k hk oc hoc
    have hmem : (.named (valInd k), .lit (cellCls oc.idx) false) ∈ (enc.reifyProblem p).classAssertions := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map]
      left; right; exact ⟨k, List.mem_range.mpr hk, .inr ⟨oc, hoc, rfl⟩⟩
    exact hmj.classAssertions _ hmem
  have hValNe : ∀ (k1 k2 : Nat), k1 < enc.concreteVals.length → k2 < enc.concreteVals.length →
      k1 ≠ k2 → j.individuals (.named (valInd k1)) ≠ j.individuals (.named (valInd k2)) := by
    intro k1 k2 hk1 hk2 hne
    rcases mem_pairsOf List.nodup_range (List.mem_range.mpr hk1) (List.mem_range.mpr hk2) hne with h12 | h21
    · exact hmj.diffInds _ (List.mem_append_right _ (List.mem_map.mpr ⟨(k1, k2), h12, rfl⟩))
    · exact (hmj.diffInds _ (List.mem_append_right _ (List.mem_map.mpr ⟨(k2, k1), h21, rfl⟩))).symm
  have hCellDisj : ∀ c1 ∈ enc.openCells, ∀ c2 ∈ enc.openCells, c1 ≠ c2 → ∀ u,
      ¬ (j.classes (cellCls c1.idx) u ∧ j.classes (cellCls c2.idx) u) := by
    intro c1 hc1 c2 hc2 hne u ⟨h1, h2⟩
    have hndOC : enc.openCells.Nodup := nodup_of_map _ hv.cellsPartsNodup
    rcases mem_pairsOf hndOC hc1 hc2 hne with h12 | h21
    · have hmem : ⟨.conj (.lit (cellCls c1.idx) true) (.lit (cellCls c2.idx) true), .bottom⟩ ∈
          (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨(c1, c2), h12, rfl⟩
      exact hmj.tbox _ hmem u ⟨h1, h2⟩
    · have hmem : ⟨.conj (.lit (cellCls c2.idx) true) (.lit (cellCls c1.idx) true), .bottom⟩ ∈
          (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨(c2, c1), h21, rfl⟩
      exact hmj.tbox _ hmem u ⟨h2, h1⟩
  have hDataPartition : ∀ u, j.classes dataCls u →
      (∃ k, ∃ _ : k < enc.concreteVals.length, u = j.individuals (.named (valInd k))) ∨
      (∃ oc ∈ enc.openCells, j.classes (cellCls oc.idx) u) := by
    intro u hu
    have hmem : ⟨.lit dataCls true, disjList
        (((List.range enc.concreteVals.length).map fun k => .nom (.named (valInd k)) true) ++
         (enc.openCells.map fun c => .lit (cellCls c.idx) true))⟩ ∈ (enc.reifyProblem p).tbox := by
      simp [FreeReifyEnc.reifyProblem]
    obtain ⟨c, hc, hh⟩ := (disjList_holds_iff j u _).mp (hmj.tbox _ hmem u hu)
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
      exact .inl ⟨k, List.mem_range.mp hk, hh⟩
    · obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp h2
      exact .inr ⟨oc, hoc, hh⟩
  let dataEmbed (d : { d : j.Object // j.classes dataCls d }) : RealValue :=
    if hval : ∃ k, ∃ _ : k < enc.concreteVals.length, d.1 = j.individuals (.named (valInd k)) then
      let k := Classical.choose hval
      have hk : k < enc.concreteVals.length := (Classical.choose_spec hval).1
      .inl enc.concreteVals[k]
    else
      have hcell : ∃ oc ∈ enc.openCells, j.classes (cellCls oc.idx) d.1 :=
        (hDataPartition d.1 d.2).resolve_left hval
      let oc := Classical.choose hcell
      have hoc : oc ∈ enc.openCells := (Classical.choose_spec hcell).1
      let w := Classical.choose (hAllWit oc hoc)
      .inl (infValue w (code d.1))
  have hEmbedVal : ∀ (k : Nat) (hk : k < enc.concreteVals.length)
      (hd : j.classes dataCls (j.individuals (.named (valInd k)))),
      dataEmbed ⟨j.individuals (.named (valInd k)), hd⟩ = .inl enc.concreteVals[k] := by
    intro k hk hd
    have hval : ∃ k', ∃ _ : k' < enc.concreteVals.length,
        j.individuals (.named (valInd k)) = j.individuals (.named (valInd k')) := ⟨k, hk, rfl⟩
    simp only [dataEmbed, hval, ↓reduceDIte]
    have ⟨hk', heq⟩ := Classical.choose_spec hval
    have hkeq : k = Classical.choose hval := Classical.byContradiction fun hne => hValNe k _ hk hk' hne heq
    have hget : ∀ {a b : Nat} (ha : a < enc.concreteVals.length) (hb : b < enc.concreteVals.length),
        a = b → enc.concreteVals[a] = enc.concreteVals[b] := fun _ _ h => by subst h; rfl
    exact congrArg Sum.inl (hget hk' hk hkeq.symm)
  have hEmbedCell : ∀ oc ∈ enc.openCells, ∀ (d : { d : j.Object // j.classes dataCls d }),
      j.classes (cellCls oc.idx) d.1 →
      ∃ w, oc.witness = some w ∧ dataEmbed d = .inl (infValue w (code d.1)) := by
    intro oc hoc d hcd
    have hnotVal : ¬ ∃ k, ∃ _ : k < enc.concreteVals.length, d.1 = j.individuals (.named (valInd k)) := by
      rintro ⟨k, hk, hdeq⟩; rw [hdeq] at hcd; exact hValNotCell k hk oc hoc hcd
    simp only [dataEmbed, hnotVal, ↓reduceDIte]
    have hcell : ∃ oc' ∈ enc.openCells, j.classes (cellCls oc'.idx) d.1 := ⟨oc, hoc, hcd⟩
    have ⟨hoc', hcd'⟩ := Classical.choose_spec hcell
    have hocEq : Classical.choose hcell = oc :=
      Classical.byContradiction fun hne => hCellDisj _ hoc' oc hoc hne d.1 ⟨hcd', hcd⟩
    refine ⟨Classical.choose (hAllWit (Classical.choose hcell) hoc'), ?_, rfl⟩
    rw [← hocEq]; exact Classical.choose_spec (hAllWit _ hoc')
  refine reifyProblem_sat_bwd hv hrootTop hmj dataEmbed ?_ hEmbedVal ?_
  · -- Injectivity of `dataEmbed`
    intro d1 d2 heq
    rcases hDataPartition d1.1 d1.2 with ⟨k1, hk1, hd1⟩ | ⟨oc1, hoc1, hc1⟩
    · rcases hDataPartition d2.1 d2.2 with ⟨k2, hk2, hd2⟩ | ⟨oc2, hoc2, hc2⟩
      · have h1 : dataEmbed d1 = .inl enc.concreteVals[k1] := by
          have : d1 = ⟨j.individuals (.named (valInd k1)), hd1 ▸ d1.2⟩ := Subtype.ext hd1
          rw [this]; exact hEmbedVal k1 hk1 _
        have h2 : dataEmbed d2 = .inl enc.concreteVals[k2] := by
          have : d2 = ⟨j.individuals (.named (valInd k2)), hd2 ▸ d2.2⟩ := Subtype.ext hd2
          rw [this]; exact hEmbedVal k2 hk2 _
        rw [h1, h2] at heq
        have hkeq := nodup_getElem_inj hv.valsNodup hk1 hk2 (Sum.inl.inj heq)
        subst hkeq; exact Subtype.ext (hd1.trans hd2.symm)
      · exfalso
        have h1 : dataEmbed d1 = .inl enc.concreteVals[k1] := by
          have : d1 = ⟨j.individuals (.named (valInd k1)), hd1 ▸ d1.2⟩ := Subtype.ext hd1
          rw [this]; exact hEmbedVal k1 hk1 _
        obtain ⟨w2, hw2, h2⟩ := hEmbedCell oc2 hoc2 d2 hc2
        rw [h1, h2] at heq
        have ⟨hpW, hnW⟩ := hv.cell_atoms_wider hoc2
        exact (infWitnessValid_sound hpW hnW (hv.cellsWitnessValid oc2 hoc2 w2 hw2) realDummyInterp (code d2.1)).1
          _ (List.getElem_mem hk1) (Sum.inl.inj heq).symm
    · rcases hDataPartition d2.1 d2.2 with ⟨k2, hk2, hd2⟩ | ⟨oc2, hoc2, hc2⟩
      · exfalso
        obtain ⟨w1, hw1, h1⟩ := hEmbedCell oc1 hoc1 d1 hc1
        have h2 : dataEmbed d2 = .inl enc.concreteVals[k2] := by
          have : d2 = ⟨j.individuals (.named (valInd k2)), hd2 ▸ d2.2⟩ := Subtype.ext hd2
          rw [this]; exact hEmbedVal k2 hk2 _
        rw [h1, h2] at heq
        have ⟨hpW, hnW⟩ := hv.cell_atoms_wider hoc1
        exact (infWitnessValid_sound hpW hnW (hv.cellsWitnessValid oc1 hoc1 w1 hw1) realDummyInterp (code d1.1)).1
          _ (List.getElem_mem hk2) (Sum.inl.inj heq)
      · obtain ⟨w1, hw1, h1⟩ := hEmbedCell oc1 hoc1 d1 hc1
        obtain ⟨w2, hw2, h2⟩ := hEmbedCell oc2 hoc2 d2 hc2
        have ⟨hp1, hn1⟩ := hv.cell_atoms_wider hoc1
        have ⟨hp2, hn2⟩ := hv.cell_atoms_wider hoc2
        have hh1 := (infWitnessValid_sound hp1 hn1 (hv.cellsWitnessValid oc1 hoc1 w1 hw1) realDummyInterp (code d1.1)).2
        have hh2 := (infWitnessValid_sound hp2 hn2 (hv.cellsWitnessValid oc2 hoc2 w2 hw2) realDummyInterp (code d2.1)).2
        rw [h1, h2] at heq
        have hvEq := Sum.inl.inj heq
        rw [hvEq] at hh1
        have hpEq := prunedWiderPartitions_unique (hv.cellsInParts oc1 hoc1).1 (hv.cellsInParts oc2 hoc2).1 hh1 hh2
        have hocEq : oc1 = oc2 := hv.cell_eq_of_parts hoc1 hoc2 hpEq
        subst hocEq
        rw [hw1] at hw2; cases hw2
        exact Subtype.ext (hcode (infValue_inj w1 hvEq))
  · -- Open-cell properties
    intro oc hoc d hcd
    obtain ⟨w, hw, hemb⟩ := hEmbedCell oc hoc d hcd
    have ⟨hpW, hnW⟩ := hv.cell_atoms_wider hoc
    rw [hemb]
    refine ⟨fun v hv' he => (infWitnessValid_sound hpW hnW (hv.cellsWitnessValid oc hoc w hw) realDummyInterp (code d.1)).1 v hv' (Sum.inl.inj he),
      fun i' => (infWitnessValid_sound hpW hnW (hv.cellsWitnessValid oc hoc w hw) i' (code d.1)).2⟩

private theorem reifyProblem_sat_bwd_finite {p : Problem} {enc : FreeReifyEnc}
    (hv : ValidReifyEnc p enc) (hrootTop : p.root = .top)
    {m : SROIQDModel} (hchkM : checkModel (enc.reifyProblem p) m = true)
    (hbnd : ∀ c ∈ enc.openCells, c.witness = none → ∃ ws, checkBoundedCell enc m c = some (.inr ws)) :
    p.SatWith realDatatypeMap := by
  classical
  let j := m.toInterpretation
  have hmj : (enc.reifyProblem p).Models j := checkModel_models hchkM
  have hValNotCell : ∀ (k : Nat), k < enc.concreteVals.length → ∀ oc ∈ enc.openCells,
      ¬ j.classes (cellCls oc.idx) (j.individuals (.named (valInd k))) := by
    intro k hk oc hoc
    have hmem : (.named (valInd k), .lit (cellCls oc.idx) false) ∈ (enc.reifyProblem p).classAssertions := by
      simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map]
      left; right; exact ⟨k, List.mem_range.mpr hk, .inr ⟨oc, hoc, rfl⟩⟩
    exact hmj.classAssertions _ hmem
  have hValNe : ∀ (k1 k2 : Nat), k1 < enc.concreteVals.length → k2 < enc.concreteVals.length →
      k1 ≠ k2 → j.individuals (.named (valInd k1)) ≠ j.individuals (.named (valInd k2)) := by
    intro k1 k2 hk1 hk2 hne
    rcases mem_pairsOf List.nodup_range (List.mem_range.mpr hk1) (List.mem_range.mpr hk2) hne with h12 | h21
    · exact hmj.diffInds _ (List.mem_append_right _ (List.mem_map.mpr ⟨(k1, k2), h12, rfl⟩))
    · exact (hmj.diffInds _ (List.mem_append_right _ (List.mem_map.mpr ⟨(k2, k1), h21, rfl⟩))).symm
  have hCellDisj : ∀ c1 ∈ enc.openCells, ∀ c2 ∈ enc.openCells, c1 ≠ c2 → ∀ u,
      ¬ (j.classes (cellCls c1.idx) u ∧ j.classes (cellCls c2.idx) u) := by
    intro c1 hc1 c2 hc2 hne u ⟨h1, h2⟩
    have hndOC : enc.openCells.Nodup := nodup_of_map _ hv.cellsPartsNodup
    rcases mem_pairsOf hndOC hc1 hc2 hne with h12 | h21
    · have hmem : ⟨.conj (.lit (cellCls c1.idx) true) (.lit (cellCls c2.idx) true), .bottom⟩ ∈
          (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨(c1, c2), h12, rfl⟩
      exact hmj.tbox _ hmem u ⟨h1, h2⟩
    · have hmem : ⟨.conj (.lit (cellCls c2.idx) true) (.lit (cellCls c1.idx) true), .bottom⟩ ∈
          (enc.reifyProblem p).tbox := by
        simp only [FreeReifyEnc.reifyProblem, List.mem_append, List.mem_map]
        left; left; left; left; left; right; exact ⟨(c2, c1), h21, rfl⟩
      exact hmj.tbox _ hmem u ⟨h2, h1⟩
  have hDataPartition : ∀ u, j.classes dataCls u →
      (∃ k, ∃ _ : k < enc.concreteVals.length, u = j.individuals (.named (valInd k))) ∨
      (∃ oc ∈ enc.openCells, j.classes (cellCls oc.idx) u) := by
    intro u hu
    have hmem : ⟨.lit dataCls true, disjList
        (((List.range enc.concreteVals.length).map fun k => .nom (.named (valInd k)) true) ++
         (enc.openCells.map fun c => .lit (cellCls c.idx) true))⟩ ∈ (enc.reifyProblem p).tbox := by
      simp [FreeReifyEnc.reifyProblem]
    obtain ⟨c, hc, hh⟩ := (disjList_holds_iff j u _).mp (hmj.tbox _ hmem u hu)
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h1
      exact .inl ⟨k, List.mem_range.mp hk, hh⟩
    · obtain ⟨oc, hoc, rfl⟩ := List.mem_map.mp h2
      exact .inr ⟨oc, hoc, hh⟩
  -- For each bounded cell `oc`, extract an injective map from worlds in `cellCls oc.idx` into `Value`
  have hBndMap : ∀ oc ∈ enc.openCells, oc.witness = none →
      ∃ f : m.graph.World → Value,
        (∀ w1 w2, j.classes (cellCls oc.idx) w1 → j.classes (cellCls oc.idx) w2 → f w1 = f w2 → w1 = w2) ∧
        (∀ w, j.classes (cellCls oc.idx) w →
          (∀ v ∈ enc.concreteVals, f w ≠ v) ∧
          ∀ (i' : Interpretation realDatatypeMap), dataHolds i' (i'.embedValue (.inl (f w))) (partitionRange oc.pos oc.neg)) := by
    intro oc hoc hnone
    obtain ⟨ws, hchk⟩ := hbnd oc hoc hnone
    let cellWorlds := m.graph.worlds.filter fun w => m.graph.atoms.contains (cellCls oc.idx, w)
    have hMemCW : ∀ w : m.graph.World, j.classes (cellCls oc.idx) w → w ∈ cellWorlds := by
      intro w hw
      have hnt : cellCls oc.idx ≠ thing := by simpa [cellCls, String.append_assoc] using reify_ne_thing ("cell:" ++ toString oc.idx)
      have hnn : cellCls oc.idx ≠ nothing := by simpa [cellCls, String.append_assoc] using reify_ne_nothing ("cell:" ++ toString oc.idx)
      simp only [j, hnt, hnn, ↓reduceIte] at hw
      exact List.mem_filter.mpr ⟨List.mem_finRange w, hw⟩
    unfold checkBoundedCell at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hzero
      have hlen0 : cellWorlds.length = 0 := beq_iff_eq.mp hzero
      refine ⟨fun _ => .boolean false, fun w1 _ hw1 => ?_, fun w hw => ?_⟩
      · exfalso; have := idxOfList_lt (hMemCW w1 hw1); omega
      · exfalso; have := idxOfList_lt (hMemCW w hw); omega
    · split at hchk
      · rename_i hle
        cases hchk
        have hlenLe : cellWorlds.length ≤
            ((sampleWiderCell (countCellWorlds m oc + enc.concreteVals.length + 1) oc.pos oc.neg).filter
              fun v => !enc.concreteVals.contains v && !v.isIrrationalWitness).length := hle
        let outside := (sampleWiderCell (countCellWorlds m oc + enc.concreteVals.length + 1) oc.pos oc.neg).filter
          fun v => !enc.concreteVals.contains v && !v.isIrrationalWitness
        have houtNodup : outside.Nodup :=
          List.Nodup.sublist List.filter_sublist (sampleWiderCell_nodup ..)
        let f : m.graph.World → Value := fun w =>
          if h : idxOfList cellWorlds w < outside.length then outside[idxOfList cellWorlds w]'h
          else .boolean false
        refine ⟨f, fun w1 w2 hw1 hw2 heq => ?_, fun w hw => ?_⟩
        · have hlt1 : idxOfList cellWorlds w1 < outside.length := Nat.lt_of_lt_of_le (idxOfList_lt (hMemCW w1 hw1)) hlenLe
          have hlt2 : idxOfList cellWorlds w2 < outside.length := Nat.lt_of_lt_of_le (idxOfList_lt (hMemCW w2 hw2)) hlenLe
          simp only [f, hlt1, hlt2, ↓reduceDIte] at heq
          have hidxEq := nodup_getElem_inj houtNodup hlt1 hlt2 heq
          have h1 := getElem_idxOfList (hMemCW w1 hw1)
          have h2 := getElem_idxOfList (hMemCW w2 hw2)
          rw [← h1, ← h2]; congr 1
        · have hlt : idxOfList cellWorlds w < outside.length := Nat.lt_of_lt_of_le (idxOfList_lt (hMemCW w hw)) hlenLe
          simp only [f, hlt, ↓reduceDIte]
          have hmemOut : outside[idxOfList cellWorlds w]'hlt ∈ outside := List.getElem_mem hlt
          have hfilt := List.mem_filter.mp hmemOut
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
          obtain ⟨hpW, hnW⟩ := hv.cell_atoms_wider hoc
          refine ⟨fun v hv' he => ?_, fun i' => ?_⟩
          · rw [he] at hfilt; have := List.contains_iff_mem.mpr hv'; rw [hfilt.2.1] at this; cases this
          · have hsatO := sampleWiderCell_sound hpW hnW hfilt.1 observationInterpretation
            have hev := (evalWiderPartition_iff hpW hnW observationInterpretation _).mpr hsatO
            simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true] at hev
            refine (dataHolds_partitionRange_iff i' _ oc.pos oc.neg).mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
            · exact (real_ordinary_dataHolds_iff (hpW a ha) i' _ hfilt.2.2).mp (hev.1 a ha)
            · intro hbad
              have := (real_ordinary_dataHolds_iff (hnW a ha) i' _ hfilt.2.2).mpr hbad
              have hne := hev.2 a ha; rw [this] at hne; cases hne
      · split at hchk <;> cases hchk
  -- Assemble `dataEmbed` on `{ d : m.graph.World // j.classes dataCls d }`
  let cellMap (oc : OpenCell) (hoc : oc ∈ enc.openCells) (w : m.graph.World) : Value :=
    match hw : oc.witness with
    | some wit => infValue wit w.val
    | none => (Classical.choose (hBndMap oc hoc hw)) w
  let dataEmbed (d : { d : m.graph.World // j.classes dataCls d }) : RealValue :=
    if hval : ∃ k, ∃ _ : k < enc.concreteVals.length, d.1 = j.individuals (.named (valInd k)) then
      let k := Classical.choose hval
      have hk : k < enc.concreteVals.length := (Classical.choose_spec hval).1
      .inl enc.concreteVals[k]
    else
      have hcell : ∃ oc ∈ enc.openCells, j.classes (cellCls oc.idx) d.1 :=
        (hDataPartition d.1 d.2).resolve_left hval
      let oc := Classical.choose hcell
      have hoc : oc ∈ enc.openCells := (Classical.choose_spec hcell).1
      .inl (cellMap oc hoc d.1)
  have hEmbedVal : ∀ (k : Nat) (hk : k < enc.concreteVals.length)
      (hd : j.classes dataCls (j.individuals (.named (valInd k)))),
      dataEmbed ⟨j.individuals (.named (valInd k)), hd⟩ = .inl enc.concreteVals[k] := by
    intro k hk hd
    have hval : ∃ k', ∃ _ : k' < enc.concreteVals.length,
        j.individuals (.named (valInd k)) = j.individuals (.named (valInd k')) := ⟨k, hk, rfl⟩
    simp only [dataEmbed, hval, ↓reduceDIte]
    have ⟨hk', heq⟩ := Classical.choose_spec hval
    have hkeq : k = Classical.choose hval := Classical.byContradiction fun hne => hValNe k _ hk hk' hne heq
    have hget : ∀ {a b : Nat} (ha : a < enc.concreteVals.length) (hb : b < enc.concreteVals.length),
        a = b → enc.concreteVals[a] = enc.concreteVals[b] := fun _ _ h => by subst h; rfl
    exact congrArg Sum.inl (hget hk' hk hkeq.symm)
  have hEmbedCell : ∀ oc (hoc : oc ∈ enc.openCells), ∀ (d : { d : m.graph.World // j.classes dataCls d }),
      j.classes (cellCls oc.idx) d.1 → dataEmbed d = .inl (cellMap oc hoc d.1) := by
    intro oc hoc d hcd
    have hnotVal : ¬ ∃ k, ∃ _ : k < enc.concreteVals.length, d.1 = j.individuals (.named (valInd k)) := by
      rintro ⟨k, hk, hdeq⟩; rw [hdeq] at hcd; exact hValNotCell k hk oc hoc hcd
    simp only [dataEmbed, hnotVal, ↓reduceDIte]
    have hcell : ∃ oc' ∈ enc.openCells, j.classes (cellCls oc'.idx) d.1 := ⟨oc, hoc, hcd⟩
    have ⟨hoc', hcd'⟩ := Classical.choose_spec hcell
    have hocEq : Classical.choose hcell = oc :=
      Classical.byContradiction fun hne => hCellDisj _ hoc' oc hoc hne d.1 ⟨hcd', hcd⟩
    have hcmEq : ∀ (c1 c2 : OpenCell) (h1 : c1 ∈ enc.openCells) (h2 : c2 ∈ enc.openCells),
        c1 = c2 → cellMap c1 h1 d.1 = cellMap c2 h2 d.1 := by
      intro c1 c2 h1 h2 he; subst he; rfl
    exact congrArg Sum.inl (hcmEq _ oc hoc' hoc hocEq)
  have hCellMapSpec : ∀ oc (hoc : oc ∈ enc.openCells) (w : m.graph.World),
      j.classes (cellCls oc.idx) w →
      (∀ v ∈ enc.concreteVals, cellMap oc hoc w ≠ v) ∧
      (∀ (i' : Interpretation realDatatypeMap),
        dataHolds i' (i'.embedValue (.inl (cellMap oc hoc w))) (partitionRange oc.pos oc.neg)) ∧
      (∀ w', j.classes (cellCls oc.idx) w' → cellMap oc hoc w = cellMap oc hoc w' → w = w') := by
    intro oc hoc w hcw
    unfold cellMap
    split
    · rename_i wit hw
      have ⟨hpW, hnW⟩ := hv.cell_atoms_wider hoc
      have hvw := hv.cellsWitnessValid oc hoc wit hw
      refine ⟨(infWitnessValid_sound hpW hnW hvw realDummyInterp w.val).1,
        fun i' => (infWitnessValid_sound hpW hnW hvw i' w.val).2,
        fun w' _ he => Fin.ext (infValue_inj wit he)⟩
    · rename_i hw
      have ⟨hinjF, hspecF⟩ := Classical.choose_spec (hBndMap oc hoc hw)
      exact ⟨(hspecF w hcw).1, (hspecF w hcw).2, fun w' hcw' he => hinjF w w' hcw hcw' he⟩
  refine reifyProblem_sat_bwd hv hrootTop hmj dataEmbed ?_ hEmbedVal ?_
  · intro d1 d2 heq
    rcases hDataPartition d1.1 d1.2 with ⟨k1, hk1, hd1⟩ | ⟨oc1, hoc1, hc1⟩
    · rcases hDataPartition d2.1 d2.2 with ⟨k2, hk2, hd2⟩ | ⟨oc2, hoc2, hc2⟩
      · have h1 : dataEmbed d1 = .inl enc.concreteVals[k1] := by
          have : d1 = ⟨j.individuals (.named (valInd k1)), hd1 ▸ d1.2⟩ := Subtype.ext hd1
          rw [this]; exact hEmbedVal k1 hk1 _
        have h2 : dataEmbed d2 = .inl enc.concreteVals[k2] := by
          have : d2 = ⟨j.individuals (.named (valInd k2)), hd2 ▸ d2.2⟩ := Subtype.ext hd2
          rw [this]; exact hEmbedVal k2 hk2 _
        rw [h1, h2] at heq
        have hkeq := nodup_getElem_inj hv.valsNodup hk1 hk2 (Sum.inl.inj heq)
        subst hkeq; exact Subtype.ext (hd1.trans hd2.symm)
      · exfalso
        have h1 : dataEmbed d1 = .inl enc.concreteVals[k1] := by
          have : d1 = ⟨j.individuals (.named (valInd k1)), hd1 ▸ d1.2⟩ := Subtype.ext hd1
          rw [this]; exact hEmbedVal k1 hk1 _
        rw [h1, hEmbedCell oc2 hoc2 d2 hc2] at heq
        exact (hCellMapSpec oc2 hoc2 d2.1 hc2).1 _ (List.getElem_mem hk1) (Sum.inl.inj heq).symm
    · rcases hDataPartition d2.1 d2.2 with ⟨k2, hk2, hd2⟩ | ⟨oc2, hoc2, hc2⟩
      · exfalso
        have h2 : dataEmbed d2 = .inl enc.concreteVals[k2] := by
          have : d2 = ⟨j.individuals (.named (valInd k2)), hd2 ▸ d2.2⟩ := Subtype.ext hd2
          rw [this]; exact hEmbedVal k2 hk2 _
        rw [hEmbedCell oc1 hoc1 d1 hc1, h2] at heq
        exact (hCellMapSpec oc1 hoc1 d1.1 hc1).1 _ (List.getElem_mem hk2) (Sum.inl.inj heq)
      · rw [hEmbedCell oc1 hoc1 d1 hc1, hEmbedCell oc2 hoc2 d2 hc2] at heq
        have hvEq := Sum.inl.inj heq
        have hh1 := (hCellMapSpec oc1 hoc1 d1.1 hc1).2.1 realDummyInterp
        have hh2 := (hCellMapSpec oc2 hoc2 d2.1 hc2).2.1 realDummyInterp
        rw [hvEq] at hh1
        have hpEq := prunedWiderPartitions_unique (hv.cellsInParts oc1 hoc1).1 (hv.cellsInParts oc2 hoc2).1 hh1 hh2
        have hocEq : oc1 = oc2 := hv.cell_eq_of_parts hoc1 hoc2 hpEq
        subst hocEq
        exact Subtype.ext ((hCellMapSpec oc1 hoc1 d1.1 hc1).2.2 d2.1 hc2 hvEq)
  · intro oc hoc d hcd
    rw [hEmbedCell oc hoc d hcd]
    exact ⟨fun v hv' he => (hCellMapSpec oc hoc d.1 hcd).1 v hv' (Sum.inl.inj he),
      (hCellMapSpec oc hoc d.1 hcd).2.1⟩

/-! ## 7. Top-level driver soundness and completeness -/

private theorem expandTopRestrictions_models_bwd (p : Problem) {q : Problem}
    (hq : q ∈ expandTopRestrictions p) {j : Interpretation datatypeMap}
    (hm : q.Models j) (x₀ : j.Object) (hr : holds j x₀ q.root) :
    p.Models j ∧ holds j x₀ p.root := by
  fun_induction expandTopRestrictions p with
  | case1 p _ =>
    rw [List.mem_singleton.mp hq] at hm hr; exact ⟨hm, hr⟩
  | case2 p isSome target hsome _ _ ihT ihF =>
    have hbranch : ∀ b, (p.branchTop isSome target b).Models j →
        holds j x₀ (p.branchTop isSome target b).root → p.Models j ∧ holds j x₀ p.root := by
      intro b hmb hrb
      have hmr : (p.replaceTop isSome target b).Models j :=
        { hmb with tbox := fun inc hinc => hmb.tbox inc (List.mem_cons_of_mem _ hinc) }
      have hg := hmb.tbox _ (List.mem_cons_self ..)
      cases b with
      | true =>
        have htruth : topRestrictHolds j isSome target ↔ true = true := by
          cases isSome with
          | true =>
            simp only [topConstraintGCI, holds] at hg
            obtain ⟨y, _, hy⟩ := hg x₀ trivial
            exact ⟨fun _ => rfl, fun _ => ⟨y, hy⟩⟩
          | false =>
            simp only [topConstraintGCI, holds] at hg
            exact ⟨fun _ => rfl, fun _ y => hg y trivial⟩
        exact ⟨(p.replaceTop_models_iff j htruth).mp hmr, (holds_replaceTop_iff j htruth x₀ p.root).mp hrb⟩
      | false =>
        have htruth : topRestrictHolds j isSome target ↔ false = true := by
          cases isSome with
          | true =>
            simp only [topConstraintGCI, holds] at hg
            exact ⟨fun ⟨y, hy⟩ => (hg y hy).elim, fun hf => Bool.noConfusion hf⟩
          | false =>
            simp only [topConstraintGCI, holds] at hg
            obtain ⟨y, _, hy⟩ := hg x₀ trivial
            have hny : ¬ holds j y target := (holds_dual j y target).mp hy
            exact ⟨fun hall => (hny (hall y)).elim, fun hf => Bool.noConfusion hf⟩
        exact ⟨(p.replaceTop_models_iff j htruth).mp hmr, (holds_replaceTop_iff j htruth x₀ p.root).mp hrb⟩
    rcases List.mem_append.mp hq with hT | hF
    · obtain ⟨h1, h2⟩ := ihT hT; exact hbranch true h1 h2
    · obtain ⟨h1, h2⟩ := ihF hF; exact hbranch false h1 h2

private theorem tryTableauWithModel_sound {p : Problem} {b : Bool} {m? : Option SROIQDModel}
    (h : tryTableauWithModel p = some (b, m?)) :
    (b = false → ¬ p.Sat) ∧
    (b = true → ∃ m, m? = some m ∧ checkModel p m = true) := by
  let attempt (lim : Limits) : Option (Bool × Option SROIQDModel) :=
    match propose p lim with
    | some (.model m) => if checkConsistency p lim.worlds (.model m) then some (true, some m) else none
    | some ev@(.refutation _ _) => if checkConsistency p lim.worlds ev then some (false, none) else none
    | none => none
  have hone : ∀ (lim : Limits), attempt lim = some (b, m?) →
      (b = false → ¬ p.Sat) ∧ (b = true → ∃ m, m? = some m ∧ checkModel p m = true) := by
    intro lim h1
    dsimp only [attempt] at h1
    cases hp : propose p lim with
    | none => simp [hp] at h1
    | some ev =>
      simp only [hp] at h1
      cases ev with
      | model m =>
        by_cases hc : checkConsistency p lim.worlds (.model m) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have hcm : checkModel p m = true := by
            simp only [checkConsistency, checkEvidence, Bool.and_eq_true] at hc
            exact hc.2
          exact ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨m, rfl, hcm⟩⟩
        · simp [hc] at h1
      | refutation d sf =>
        by_cases hc : checkConsistency p lim.worlds (.refutation d sf) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          simp only [checkConsistency, Bool.and_eq_true] at hc
          have hns : ¬ p.Sat := checkEvidence_sound hc.2
          exact ⟨fun _ => hns, fun ht => Bool.noConfusion ht⟩
        · simp [hc] at h1
  let lim1 := Limits.forProblem p
  let lim2 : Limits := { lim1 with worlds := max lim1.worlds 128, visits := max lim1.visits 8192 }
  have hEq : tryTableauWithModel p = (attempt lim1 <|> attempt lim2) := rfl
  rw [hEq] at h
  cases h1 : attempt lim1 with
  | some r =>
    simp only [h1, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at h
    rw [h] at h1; exact hone lim1 h1
  | none =>
    simp only [h1, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
    exact hone lim2 h

private theorem exactDecideReified_sound {p : Problem} {b : Bool} {m? : Option SROIQDModel}
    (h : exactDecideReified p = some (b, m?)) :
    (b = false → ¬ p.Sat) ∧
    (b = true →
      (∃ j : Interpretation datatypeMap, p.Models j ∧ (∃ x, holds j x p.root) ∧
        ∃ code : j.Object → Nat, Function.Injective code) ∧
      (∀ m, m? = some m → checkModel p m = true)) := by
  unfold exactDecideReified at h
  obtain ⟨rank, _, h1⟩ := Option.bind_eq_some_iff.mp h
  split at h1
  · rename_i htop
    have hgo : ∀ (qs : List Problem) (hmem : ∀ q ∈ qs, q ∈ expandTopRestrictions p),
        let res := exactDecideReified.go p rank htop qs hmem
        (res.1 = false → ∀ q ∈ qs, ¬ q.Sat) ∧
        (res.1 = true →
          (∃ j : Interpretation datatypeMap, p.Models j ∧ (∃ x, holds j x p.root) ∧
            ∃ code : j.Object → Nat, Function.Injective code) ∧
          (∀ m, res.2 = some m → checkModel p m = true)) := by
      intro qs
      induction qs with
      | nil =>
        intro hmem
        exact ⟨(fun _ _ h => by cases h), fun ht => Bool.noConfusion ht⟩
      | cons q rest ih =>
        intro hmem
        have hqIn := hmem q (List.mem_cons_self ..)
        have hq : q.isSROIQD rank = true := expandTopRestrictions_isSROIQD htop q hqIn
        cases hdec : BlockedForest.decideSROIQD hq with
        | sat leaf =>
          have hgoEq : exactDecideReified.go p rank htop (q :: rest) hmem =
              (true, leaf.forest.foldForest.filter (checkModel p)) := by
            unfold exactDecideReified.go; simp only [hdec]
          rw [hgoEq]
          refine ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨?_, ?_⟩⟩
          · have hi := q.sroiqdInput hq
            have hcnt : ∀ r ∈ q.root.countedRoles, RoleChains.SimpleRoles.Simple q.rules q.chains r := fun r hr =>
              Problem.checkSimple_iff.mp hi.simple r (by simp [Problem.simpleRoles, hr])
            have hinds : ∀ ind ∈ q.root.individuals, ∃ r, leaf.forest.BoundTo ind r := fun ind hind => by
              cases ind with
              | named a =>
                exact leaf.saturated.bindings.nomComplete a
                  (List.mem_filterMap.mpr ⟨.named a, by simp [Problem.allIndividuals, hind], rfl⟩)
              | anonymous doc lid =>
                exact leaf.saturated.bindings.anonComplete (doc, lid)
                  (List.mem_filterMap.mpr ⟨.anonymous doc lid, by simp [Problem.allIndividuals, hind], rfl⟩)
            have hmQ := leaf.forest.sroiq_unraveled_models hi leaf.clashFree leaf.saturated
            have hrQ := (leaf.forest.sroiq_unraveled_holds_pair hi leaf.clashFree leaf.saturated hi.root hcnt hinds).1
              (BlockedForest.Path.root0 leaf.forest) leaf.saturated.root
            obtain ⟨hmP, hrP⟩ := expandTopRestrictions_models_bwd p hqIn hmQ (BlockedForest.Path.root0 leaf.forest) hrQ
            exact ⟨leaf.forest.toUnraveledInterpretation q, hmP, ⟨_, hrP⟩, blockedForest_path_countable leaf.forest⟩
          · intro m hm
            cases hfold : leaf.forest.foldForest with
            | none => simp [hfold] at hm
            | some m' =>
              simp only [hfold, Option.filter] at hm
              split at hm
              · rename_i hcm; cases hm; exact hcm
              · cases hm
        | unsat ref =>
          have hgoEq : exactDecideReified.go p rank htop (q :: rest) hmem =
              exactDecideReified.go p rank htop rest (fun q' hq' => hmem q' (List.mem_cons_of_mem _ hq')) := by
            conv => lhs; unfold exactDecideReified.go
            simp only [hdec]
          rw [hgoEq]
          have hnsQ : ¬ q.Sat := (BlockedForest.decideSROIQD_unsat_iff hq).mp ⟨ref, hdec⟩
          have ⟨hF, hT⟩ := ih (fun q' hq' => hmem q' (List.mem_cons_of_mem _ hq'))
          exact ⟨fun hf q' hq' => by
            rcases List.mem_cons.mp hq' with rfl | h'
            · exact hnsQ
            · exact hF hf q' h', hT⟩
    have hspec := hgo (expandTopRestrictions p) (fun _ hm => hm)
    have hbm : exactDecideReified.go p rank htop (expandTopRestrictions p) (fun _ hm => hm) = (b, m?) :=
      Option.some.inj h1
    rw [hbm] at hspec
    refine ⟨fun hf => ?_, hspec.2⟩
    rw [← expandTopRestrictions_sat_iff p]
    rintro ⟨q, hq, hsat⟩
    exact hspec.1 hf q hq hsat
  · cases h1

private theorem solveReifiedLoop_iff {p : Problem} (hrootTop : p.root = .top) :
    ∀ (fuel : Nat) (enc : FreeReifyEnc) (_ : ValidReifyEnc p enc) {b : Bool},
      solveReifiedLoop p fuel enc = some b → (b = true ↔ p.SatWith realDatatypeMap)
  | 0, _, _, _, h => by cases h
  | fuel + 1, enc, hv, b, h => by
    unfold solveReifiedLoop at h
    dsimp only at h
    have hdecSound : ∀ (res : Bool × Option SROIQDModel),
        (tryTableauWithModel (enc.reifyProblem p) <|> exactDecideReified (enc.reifyProblem p)) = some res →
        (res.1 = false → ¬ (enc.reifyProblem p).Sat) ∧
        (res.1 = true →
          (∃ j : Interpretation datatypeMap, (enc.reifyProblem p).Models j ∧
            ∃ code : j.Object → Nat, Function.Injective code) ∧
          (∀ m, res.2 = some m → checkModel (enc.reifyProblem p) m = true)) := by
      intro res hres
      cases ht : tryTableauWithModel (enc.reifyProblem p) with
      | some r =>
        have hreq : r = res := by simpa [HOrElse.hOrElse, OrElse.orElse, Option.orElse, ht] using hres
        subst hreq
        have ⟨hF, hT⟩ := tryTableauWithModel_sound ht
        refine ⟨hF, fun htr => ?_⟩
        obtain ⟨m, hm, hcm⟩ := hT htr
        refine ⟨⟨m.toInterpretation, checkModel_models hcm, Fin.val, fun _ _ h => Fin.ext h⟩,
          fun m' hm' => by rw [hm] at hm'; cases hm'; exact hcm⟩
      | none =>
        have hex : exactDecideReified (enc.reifyProblem p) = some res := by
          simpa [HOrElse.hOrElse, OrElse.orElse, Option.orElse, ht] using hres
        have ⟨hF, hT⟩ := exactDecideReified_sound hex
        exact ⟨hF, fun htr => ⟨let ⟨j, hmj, _, hcode⟩ := (hT htr).1; ⟨j, hmj, hcode⟩, (hT htr).2⟩⟩
    cases hdec : (tryTableauWithModel (enc.reifyProblem p) <|> exactDecideReified (enc.reifyProblem p)) with
    | none => rw [hdec] at h; cases h
    | some res =>
      rw [hdec] at h
      have ⟨hF, hT⟩ := hdecSound res hdec
      rcases res with ⟨decB, m?⟩
      cases decB with
      | false =>
        cases h
        exact ⟨fun hf => Bool.noConfusion hf, fun hsat => (hF rfl (reifyProblem_sat_fwd hv hsat)).elim⟩
      | true =>
        dsimp only at h
        split at h
        · rename_i hnoBnd
          cases h
          obtain ⟨⟨j, hmj, code, hcode⟩, _⟩ := hT rfl
          exact ⟨fun _ => reifyProblem_sat_bwd_countable hv hrootTop (by simpa using hnoBnd) hmj code hcode,
            fun _ => rfl⟩
        · cases m? with
          | none => cases h
          | some m =>
            dsimp only at h
            have hcm : checkModel (enc.reifyProblem p) m = true := (hT rfl).2 m rfl
            have hchkSpec : ∀ (cs : List OpenCell),
                (∀ c ∈ cs, c ∈ enc.openCells) →
                match solveReifiedLoop.checkAll enc m cs with
                | none => True
                | some none => ∀ c ∈ cs, ∃ ws, checkBoundedCell enc m c = some (.inr ws)
                | some (some (c, fv)) => c ∈ enc.openCells ∧ checkBoundedCell enc m c = some (.inl fv) := by
              intro cs
              induction cs with
              | nil => intro _; intro c hc; cases hc
              | cons c rest ih =>
                intro hsub
                unfold solveReifiedLoop.checkAll
                cases h1 : checkBoundedCell enc m c with
                | none => trivial
                | some r =>
                  cases r with
                  | inl fv => exact ⟨hsub c (List.mem_cons_self ..), h1⟩
                  | inr ws =>
                    have ih' := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc'))
                    cases h2 : solveReifiedLoop.checkAll enc m rest with
                    | none => trivial
                    | some opt =>
                      rw [h2] at ih'
                      cases opt with
                      | none =>
                        intro c' hc'
                        rcases List.mem_cons.mp hc' with rfl | hc''
                        · exact ⟨ws, h1⟩
                        · exact ih' c' hc''
                      | some cfv => exact ih'
            have hcs := hchkSpec (enc.openCells.filter fun c => c.witness.isNone)
              (fun c hc => (List.mem_filter.mp hc).1)
            cases hca : solveReifiedLoop.checkAll enc m (enc.openCells.filter fun c => c.witness.isNone) with
            | none => rw [hca] at h; cases h
            | some opt =>
              rw [hca] at h hcs
              cases opt with
              | none =>
                cases h
                refine ⟨fun _ => reifyProblem_sat_bwd_finite hv hrootTop hcm (fun c hc hw => ?_), fun _ => rfl⟩
                exact hcs c (List.mem_filter.mpr ⟨hc, by simp [hw]⟩)
              | some cfv =>
                rcases cfv with ⟨c, fv⟩
                dsimp only at h hcs
                cases hprom : promoteCell enc c fv with
                | none => rw [hprom] at h; cases h
                | some enc' =>
                  rw [hprom] at h
                  exact solveReifiedLoop_iff hrootTop fuel enc'
                    (promoteCell_valid hv hcs.1 hcs.2 hprom) h

/-- **`decideWithFreeDatatypes?` is sound and complete over `realDatatypeMap`.** -/
theorem decideWithFreeDatatypes_iff {o : Ontology} {b : Bool}
    (h : decideWithFreeDatatypes? o = some b) :
    b = true ↔ Satisfiable realDatatypeMap o := by
  unfold decideWithFreeDatatypes? at h
  obtain ⟨⟨defs, p0⟩, hnorm, hrest⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hrest
  split at hrest
  · rename_i hrootB
    have hrootTop : p0.root = .top := beq_iff_eq.mp hrootB
    obtain ⟨enc, henc, hsolve⟩ := Option.bind_eq_some_iff.mp hrest
    have hv := buildFreeReifyEnc_valid henc
    have hrootLow : p0.lowerBottom.root = .top := by simp [Problem.lowerBottom, Concept.lowerBottom, hrootTop]
    exact (solveReifiedLoop_iff hrootLow _ enc hv hsolve).trans
      (p0.lowerBottom_satWith_iff.trans
        ((satisfiable_real_iff_satWith p0 hrootTop).symm.trans
          (Normalize.normalizeWithDefs_sat_iff_with (dm := realDatatypeMap)
            (fun _ ht => ht) lowerSmallRanges_real_iff hnorm).symm))
  · cases hrest

#print axioms decideWithFreeDatatypes_iff

end Sabrina.OWL2.Justification.FreeDataDecision
