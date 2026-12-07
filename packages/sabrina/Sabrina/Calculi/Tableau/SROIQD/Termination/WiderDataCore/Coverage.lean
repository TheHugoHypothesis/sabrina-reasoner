import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore.Fragment

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.DataRanges
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

/-! Standalone per-sort atom evaluators (keeps `base_cover_of_evalWiderPartition` fast) -/

private theorem evalWiderAtom_plainLiteral_lang_iff (i : Interpretation datatypeMap)
    {a : DataRange} (ha : base_isWiderExactAtom a = true)
    (hnoLit : a ≠ .datatype literalDatatype) (hnoOneOf : ∀ ls, a ≠ .oneOf ls)
    (s' l' : String) (hlne : l' ≠ "") :
    evalWiderAtom a (.plainLiteral s' l') = true ↔
      ∃ b, extractLenOf (rdf "PlainLiteral") a = some b ∧ b.contains s'.length := by
  have hlEmpty : l'.isEmpty = false := by
    cases h : l'.isEmpty
    · rfl
    · exact (hlne (String.isEmpty_iff.mp h)).elim
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    simp only [evalWiderAtom, beq_false_of_ne hne, extractLenOf]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneP : t ≠ rdf "PlainLiteral" := by intro rfl; cases hb
      simp only [beq_false_of_ne hneP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; decide
    · obtain ⟨tier, ht⟩ := Option.isSome_iff_exists.mp hstr
      cases tier with
      | plainLiteral =>
        have htP : t = rdf "PlainLiteral" := by
          unfold strTierOfIRI at ht
          split at ht; · cases ht
          split at ht; · cases ht
          split at ht; · cases ht
          split at ht; · cases ht
          split at ht; · cases ht
          split at ht; · cases ht
          split at ht; · cases ht
          split at ht
          · rename_i he; exact beq_iff_eq.mp he
          · cases ht
        subst htP
        simp [NatBounds.contains]; rfl
      | _ =>
        have hneP : t ≠ rdf "PlainLiteral" := by intro rfl; cases ht
        simp only [beq_false_of_ne hneP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
          exists_false, iff_false]
        intro hcv
        obtain ⟨_, _, hholds, heq⟩ := (valueSpace_strTier_iff ht _).mp ((checkValue_iff _ _).mp hcv)
        have ⟨_, hle⟩ := Value.plainLiteral.inj heq; subst hle
        simp [StrTier.holds, hlEmpty] at hholds
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
  | restriction t fs =>
    have ha' := ha
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨hnum, _⟩ | ⟨ht, hfs⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneP : t ≠ rdf "PlainLiteral" := by intro rfl; cases hb
      simp only [extractLenOf, beq_false_of_ne hneP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_and, exists_false, iff_false]
      simp only [evalWiderAtom]; rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; simp
    · by_cases htP : t = rdf "PlainLiteral"
      · subst htP
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (foldLenFacetBounds_isSome_of_all hfs)
        simp only [extractLenOf, beq_self_eq_true, ↓reduceIte, hb, Option.some.injEq, exists_eq_left']
        rw [evalWiderAtom_lenRestriction_iff ha' hfs hb i (.plainLiteral s' l') s'.length]
        · have hvs : valueSpace (rdf "PlainLiteral") (.plainLiteral s' l') := (checkValue_iff _ _).mp rfl
          simp [hvs]
        · intro hv _ _ q hq1 hq2
          simp [facetSpace, lengthFacet_holds_iff_holdsNat, hq1, hq2, hv]
      · simp only [extractLenOf, beq_false_of_ne htP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_and, exists_false, iff_false]
        intro hev
        have hcv := (Bool.and_eq_true_iff.mp hev).1
        rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl
        · have hvs := (valueSpace_strTier_iff (t := xsd "string") (tier := .string) rfl _).mp
            ((checkValue_iff _ _).mp hcv)
          obtain ⟨_, _, hh, heq⟩ := hvs
          have ⟨_, hle⟩ := Value.plainLiteral.inj heq; subst hle
          simp [StrTier.holds, hlEmpty] at hh
        · exact (htP rfl).elim
        · cases hcv
        · cases hcv
        · cases hcv
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

private theorem evalWiderAtom_string_noSub_iff (i : Interpretation datatypeMap)
    {a : DataRange} (ha : base_isWiderExactAtom a = true) (hns : atomUsesStrSubtype a = false)
    (hnoLit : a ≠ .datatype literalDatatype) (hnoOneOf : ∀ ls, a ≠ .oneOf ls) (s' : String) :
    evalWiderAtom a (Value.string s') = true ↔
      ∃ b, extractStrOrPlainLen a = some b ∧ b.contains s'.length := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    simp only [evalWiderAtom, beq_false_of_ne hne, extractStrOrPlainLen]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneSP : (t == xsd "string" || t == rdf "PlainLiteral") = false := by
        cases h1 : (t == xsd "string" || t == rdf "PlainLiteral")
        · rfl
        · simp only [Bool.or_eq_true, beq_iff_eq] at h1; rcases h1 with rfl | rfl <;> cases hb
      simp only [hneSP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, exists_false, iff_false]
      rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; decide
    · obtain ⟨tier, ht⟩ := Option.isSome_iff_exists.mp hstr
      unfold strTierOfIRI at ht
      split at ht; · (rename_i he; rw [beq_iff_eq.mp he] at hns; cases hns)
      split at ht; · (rename_i he; rw [beq_iff_eq.mp he] at hns; cases hns)
      split at ht; · (rename_i he; rw [beq_iff_eq.mp he] at hns; cases hns)
      split at ht; · (rename_i he; rw [beq_iff_eq.mp he] at hns; cases hns)
      split at ht; · (rename_i he; rw [beq_iff_eq.mp he] at hns; cases hns)
      split at ht; · (rename_i he; rw [beq_iff_eq.mp he] at hns; cases hns)
      split at ht
      · rename_i he; rw [beq_iff_eq.mp he]; simp [NatBounds.contains]; rfl
      split at ht
      · rename_i he; rw [beq_iff_eq.mp he]; simp [NatBounds.contains]; rfl
      cases ht
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
  | restriction t fs =>
    have ha' := ha
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨hnum, _⟩ | ⟨ht, hfs⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneSP : (t == xsd "string" || t == rdf "PlainLiteral") = false := by
        cases h1 : (t == xsd "string" || t == rdf "PlainLiteral")
        · rfl
        · simp only [Bool.or_eq_true, beq_iff_eq] at h1; rcases h1 with rfl | rfl <;> cases hb
      simp only [extractStrOrPlainLen, hneSP, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_and, exists_false, iff_false]
      simp only [evalWiderAtom]; rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; simp
    · by_cases htSP : t = xsd "string" ∨ t = rdf "PlainLiteral"
      · have hbool : (t == xsd "string" || t == rdf "PlainLiteral") = true := by
          rcases htSP with rfl | rfl <;> decide
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (foldLenFacetBounds_isSome_of_all hfs)
        simp only [extractStrOrPlainLen, hbool, ↓reduceIte, hb, Option.some.injEq, exists_eq_left']
        rw [evalWiderAtom_lenRestriction_iff ha' hfs hb i (Value.string s') s'.length]
        · have hvs : valueSpace t (Value.string s') := by
            rcases htSP with rfl | rfl <;> exact (checkValue_iff _ _).mp rfl
          simp [hvs]
        · intro hv _ _ q hq1 hq2
          simp [facetSpace, lengthFacet_holds_iff_holdsNat, hq1, hq2, hv]
      · have hbool : (t == xsd "string" || t == rdf "PlainLiteral") = false := by
          cases h1 : (t == xsd "string" || t == rdf "PlainLiteral")
          · rfl
          · simp only [Bool.or_eq_true, beq_iff_eq] at h1; exact (htSP h1).elim
        simp only [extractStrOrPlainLen, hbool, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_and, exists_false, iff_false]
        intro hev
        have hcv := (Bool.and_eq_true_iff.mp hev).1
        rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl
        · exact (htSP (.inl rfl)).elim
        · exact (htSP (.inr rfl)).elim
        · cases hcv
        · cases hcv
        · cases hcv
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

private theorem lenAtom_noSubtype {a : DataRange} {b : NatBounds}
    (h : extractStrOrPlainLen a = some b) :
    atomUsesStrSubtype a = false := by
  cases a with
  | datatype t =>
    simp only [extractStrOrPlainLen] at h
    split at h
    · rename_i ht
      simp only [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with rfl | rfl <;> decide
    · cases h
  | restriction => rfl
  | _ => cases h

private theorem evalWiderAtom_subtype_eq {a : DataRange} (h : atomUsesStrSubtype a = true)
    {s t : String} (agree : stringSubtypeFlags t = stringSubtypeFlags s) :
    evalWiderAtom a (Value.string t) = evalWiderAtom a (Value.string s) := by
  cases a with
  | datatype iri =>
    simp only [atomUsesStrSubtype, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · change isLanguageTag t = isLanguageTag s
      exact congrArg StringSubtypeFlags.language agree
    · change isNCName t = isNCName s
      exact congrArg StringSubtypeFlags.ncname agree
    · change isName t = isName s
      exact congrArg StringSubtypeFlags.name agree
    · change isNMTOKEN t = isNMTOKEN s
      exact congrArg StringSubtypeFlags.nameToken agree
    · change isToken t = isToken s
      exact congrArg StringSubtypeFlags.token agree
    · change isNormalizedString t = isNormalizedString s
      exact congrArg StringSubtypeFlags.normalized agree
  | _ => cases h

private theorem evalWiderAtom_anyURI_iff (i : Interpretation datatypeMap)
    {a : DataRange} (ha : base_isWiderExactAtom a = true)
    (hnoLit : a ≠ .datatype literalDatatype) (hnoOneOf : ∀ ls, a ≠ .oneOf ls) (s' : String) :
    evalWiderAtom a (.anyURI s') = true ↔
      ∃ b, extractLenOf (xsd "anyURI") a = some b ∧ b.contains s'.length := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    simp only [evalWiderAtom, beq_false_of_ne hne, extractLenOf]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneU : t ≠ xsd "anyURI" := by intro rfl; cases hb
      simp only [beq_false_of_ne hneU, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; decide
    · obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hstr
      have hneU : t ≠ xsd "anyURI" := by intro rfl; cases ht
      simp only [beq_false_of_ne hneU, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_strTier_false ht (fun _ _ h => by cases h)]; decide
    · simp [NatBounds.contains]; rfl
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
  | restriction t fs =>
    have ha' := ha
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨hnum, _⟩ | ⟨ht, hfs⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneU : t ≠ xsd "anyURI" := by intro rfl; cases hb
      simp only [extractLenOf, beq_false_of_ne hneU, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_and, exists_false, iff_false]
      simp only [evalWiderAtom]; rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; simp
    · by_cases htU : t = xsd "anyURI"
      · subst htU
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (foldLenFacetBounds_isSome_of_all hfs)
        simp only [extractLenOf, beq_self_eq_true, ↓reduceIte, hb, Option.some.injEq, exists_eq_left']
        rw [evalWiderAtom_lenRestriction_iff ha' hfs hb i (.anyURI s') s'.length]
        · have hvs : valueSpace (xsd "anyURI") (.anyURI s') := (checkValue_iff _ _).mp rfl
          simp [hvs]
        · intro hv _ _ q hq1 hq2
          simp [facetSpace, lengthFacet_holds_iff_holdsNat, hq1, hq2, hv]
      · simp only [extractLenOf, beq_false_of_ne htU, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_and, exists_false, iff_false]
        intro hev
        have hcv := (Bool.and_eq_true_iff.mp hev).1
        rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl
        · cases hcv
        · cases hcv
        · exact (htU rfl).elim
        · cases hcv
        · cases hcv
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

private theorem evalWiderAtom_hexBinary_iff (i : Interpretation datatypeMap)
    {a : DataRange} (ha : base_isWiderExactAtom a = true)
    (hnoLit : a ≠ .datatype literalDatatype) (hnoOneOf : ∀ ls, a ≠ .oneOf ls) (bs' : List UInt8) :
    evalWiderAtom a (.hexBinary bs') = true ↔
      ∃ b, extractLenOf (xsd "hexBinary") a = some b ∧ b.contains bs'.length := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    simp only [evalWiderAtom, beq_false_of_ne hne, extractLenOf]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneH : t ≠ xsd "hexBinary" := by intro rfl; cases hb
      simp only [beq_false_of_ne hneH, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; decide
    · obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hstr
      have hneH : t ≠ xsd "hexBinary" := by intro rfl; cases ht
      simp only [beq_false_of_ne hneH, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_strTier_false ht (fun _ _ h => by cases h)]; decide
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · simp [NatBounds.contains]; rfl
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
  | restriction t fs =>
    have ha' := ha
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨hnum, _⟩ | ⟨ht, hfs⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneH : t ≠ xsd "hexBinary" := by intro rfl; cases hb
      simp only [extractLenOf, beq_false_of_ne hneH, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_and, exists_false, iff_false]
      simp only [evalWiderAtom]; rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; simp
    · by_cases htH : t = xsd "hexBinary"
      · subst htH
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (foldLenFacetBounds_isSome_of_all hfs)
        simp only [extractLenOf, beq_self_eq_true, ↓reduceIte, hb, Option.some.injEq, exists_eq_left']
        rw [evalWiderAtom_lenRestriction_iff ha' hfs hb i (.hexBinary bs') bs'.length]
        · have hvs : valueSpace (xsd "hexBinary") (.hexBinary bs') := (checkValue_iff _ _).mp rfl
          simp [hvs]
        · intro hv _ _ q hq1 hq2
          simp [facetSpace, LengthFacet.holdsNat, hq1, hq2, hv]
      · simp only [extractLenOf, beq_false_of_ne htH, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_and, exists_false, iff_false]
        intro hev
        have hcv := (Bool.and_eq_true_iff.mp hev).1
        rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl
        · cases hcv
        · cases hcv
        · cases hcv
        · exact (htH rfl).elim
        · cases hcv
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

private theorem evalWiderAtom_base64Binary_iff (i : Interpretation datatypeMap)
    {a : DataRange} (ha : base_isWiderExactAtom a = true)
    (hnoLit : a ≠ .datatype literalDatatype) (hnoOneOf : ∀ ls, a ≠ .oneOf ls) (bs' : List UInt8) :
    evalWiderAtom a (.base64Binary bs') = true ↔
      ∃ b, extractLenOf (xsd "base64Binary") a = some b ∧ b.contains bs'.length := by
  cases a with
  | datatype t =>
    have hne : t ≠ literalDatatype := fun h => hnoLit (congrArg DataRange.datatype h)
    simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
    simp only [evalWiderAtom, beq_false_of_ne hne, extractLenOf]
    rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact (hne rfl).elim
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneB : t ≠ xsd "base64Binary" := by intro rfl; cases hb
      simp only [beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; decide
    · obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hstr
      have hneB : t ≠ xsd "base64Binary" := by intro rfl; cases ht
      simp only [beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and,
        exists_false, iff_false]
      rw [checkValue_strTier_false ht (fun _ _ h => by cases h)]; decide
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · simp [NatBounds.contains]; rfl
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
    · exact ⟨(fun h => by cases h), (fun ⟨_, h, _⟩ => by split at h <;> first | (rename_i he; exact absurd he (by decide)) | cases h)⟩
  | restriction t fs =>
    have ha' := ha
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ha
    rcases ha with ⟨hnum, _⟩ | ⟨ht, hfs⟩
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
      have hneB : t ≠ xsd "base64Binary" := by intro rfl; cases hb
      simp only [extractLenOf, beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_and, exists_false, iff_false]
      simp only [evalWiderAtom]; rw [checkValue_numericBase_false hb (fun _ h => by cases h)]; simp
    · by_cases htB : t = xsd "base64Binary"
      · subst htB
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (foldLenFacetBounds_isSome_of_all hfs)
        simp only [extractLenOf, beq_self_eq_true, ↓reduceIte, hb, Option.some.injEq, exists_eq_left']
        rw [evalWiderAtom_lenRestriction_iff ha' hfs hb i (.base64Binary bs') bs'.length]
        · have hvs : valueSpace (xsd "base64Binary") (.base64Binary bs') := (checkValue_iff _ _).mp rfl
          simp [hvs]
        · intro hv _ _ q hq1 hq2
          simp [facetSpace, LengthFacet.holdsNat, hq1, hq2, hv]
      · simp only [extractLenOf, beq_false_of_ne htB, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          false_and, exists_false, iff_false]
        intro hev
        have hcv := (Bool.and_eq_true_iff.mp hev).1
        rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl
        · cases hcv
        · cases hcv
        · cases hcv
        · cases hcv
        · exact (htB rfl).elim
  | oneOf ls => exact (hnoOneOf ls rfl).elim
  | _ => cases ha

private theorem evalWiderAtom_xmlLiteral_eq {a : DataRange} (ha : base_isWiderExactAtom a = true)
    (hno1 : ∀ ls, a ≠ .oneOf ls) {s₁ s₂ : String}
    (hs₁ : checkCanonicalXMLLiteral s₁ = true) (hs₂ : checkCanonicalXMLLiteral s₂ = true) :
    evalWiderAtom a (.xmlLiteral s₁) = evalWiderAtom a (.xmlLiteral s₂) := by
  cases a with
  | datatype t =>
    by_cases hlit : t = literalDatatype
    · subst hlit; simp [evalWiderAtom]
    · simp only [evalWiderAtom, beq_false_of_ne hlit]
      simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at ha
      rcases ha with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
      · exact (hlit rfl).elim
      · rfl
      · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
        rw [checkValue_numericBase_false hb (fun _ h => by cases h),
            checkValue_numericBase_false hb (fun _ h => by cases h)]
      · obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hstr
        rw [checkValue_strTier_false ht (fun _ _ h => by cases h),
            checkValue_strTier_false ht (fun _ _ h => by cases h)]
      · rfl
      · have h1 : checkValue (rdf "XMLLiteral") (.xmlLiteral s₁) = true :=
          (checkValue_iff _ _).mpr ((valueSpace_xmlLiteral_iff _).mpr ⟨s₁, hs₁, rfl⟩)
        have h2 : checkValue (rdf "XMLLiteral") (.xmlLiteral s₂) = true :=
          (checkValue_iff _ _).mpr ((valueSpace_xmlLiteral_iff _).mpr ⟨s₂, hs₂, rfl⟩)
        exact h1.trans h2.symm
      · rfl
      · rfl
      · rfl
      · rfl
  | restriction t fs =>
    simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
    have hf (u : String) : checkValue t (.xmlLiteral u) = false := by
      rcases ha with ⟨hnum, _⟩ | ⟨ht, _⟩
      · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
        exact checkValue_numericBase_false hb (fun _ h => by cases h)
      · rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl
    simp [evalWiderAtom, hf]
  | oneOf ls => exact (hno1 ls rfl).elim
  | _ => cases ha

private theorem checkValue_irrational_iff (t : IRI) (q : Rat) :
    checkValue t (.irrational q) = true ↔ t = owlReal ∧ DecimalValue q ∧ q.den ≠ 1 := by
  rw [checkValue_iff, valueSpace_irrational_iff]

private theorem checkAboveFacet_iff (f : Facet) (q : Rat)
    (hvalid : DecimalValue q ∧ q.den ≠ 1) :
    (match decodeLiteral f.bound with
      | some b => checkFacet owlReal f.name b (.irrational q)
      | none => false) = true ↔
      ∃ b, aboveFacetBounds f = some b ∧ b.contains q := by
  have hval := (checkValue_irrational_iff owlReal q).mpr ⟨rfl, hvalid⟩
  cases ho : orderFacet f.name
  · cases hd : decodeLiteral f.bound with
    | none => simp [aboveFacetBounds, ratFacetBounds, ho, hd]
    | some v =>
      cases v <;> simp [checkFacet, aboveFacetBounds, ratFacetBounds, ho, hd]
  · rename_i ord
    cases hd : decodeLiteral f.bound with
    | none => simp [aboveFacetBounds, ratFacetBounds, ho, hd]
    | some v =>
      cases v <;> try simp [checkFacet, aboveFacetBounds, ratFacetBounds, ho, hd]
      case number b =>
        cases ord <;> simp [hval, OrderFacet.holdsAbove, RatBounds.contains,
          RatEndpoint.holdsLower, RatEndpoint.holdsUpper]

private theorem checkAboveFacets_iff (fs : List Facet) (acc : RatBounds) (q : Rat)
    (hvalid : DecimalValue q ∧ q.den ≠ 1) :
    (acc.contains q ∧ ∀ f ∈ fs, (match decodeLiteral f.bound with
      | some b => checkFacet owlReal f.name b (.irrational q)
      | none => false) = true) ↔
      ∃ b, foldAboveFacetBounds acc fs = some b ∧ b.contains q := by
  induction fs generalizing acc with
  | nil => simp [foldAboveFacetBounds]
  | cons f rest ih =>
    simp only [List.forall_mem_cons, checkAboveFacet_iff f q hvalid, foldAboveFacetBounds,
      Option.bind_eq_some_iff]
    constructor
    · rintro ⟨ha, ⟨b, hf, hb⟩, hrest⟩
      obtain ⟨out, he, hc⟩ := (ih (acc.intersect b)).mp
        ⟨(RatBounds.contains_intersect _ _ _).mpr ⟨ha, hb⟩, hrest⟩
      exact ⟨out, ⟨b, hf, he⟩, hc⟩
    · rintro ⟨out, ⟨b, hf, he⟩, hc⟩
      obtain ⟨hab, hrest⟩ := (ih (acc.intersect b)).mpr ⟨out, he, hc⟩
      obtain ⟨ha, hb⟩ := (RatBounds.contains_intersect _ _ _).mp hab
      exact ⟨ha, ⟨b, hf, hb⟩, hrest⟩

private theorem evalWiderAtom_oneOf_irrational (ls : List Literal) (q : Rat) :
    evalWiderAtom (.oneOf ls) (.irrational q) = false := by
  apply evalWiderAtom_oneOf_not_mem
  intro hmem
  simp only [oneOfValuesOfAtom] at hmem
  cases hd : decodeLiteralsList ls with
  | none => simp [hd] at hmem
  | some vs =>
    simp only [hd, Option.getD_some] at hmem
    induction ls generalizing vs with
    | nil => cases hd; cases hmem
    | cons l ls ih =>
      simp only [decodeLiteralsList] at hd
      obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨ws, hws, he⟩ := Option.map_eq_some_iff.mp ht
      subst vs
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact decodeLiteral_ne_irrational l q hv
      · exact ih ws hws hm

private theorem evalWiderAtom_irrational_iff (a : DataRange) (q : Rat) :
    evalWiderAtom a (.irrational q) = true ↔ a = .datatype literalDatatype ∨
      (DecimalValue q ∧ q.den ≠ 1) ∧ ∃ b, extractIrrationalBounds a = some b ∧ b.contains q := by
  cases a with
  | datatype t =>
    by_cases h : t = literalDatatype
    · subst t; simp [evalWiderAtom]
    · by_cases hr : t = owlReal
      · subst t
        simp [evalWiderAtom, beq_false_of_ne h, checkValue_irrational_iff,
          extractIrrationalBounds, RatBounds.contains, h]
      · simp [evalWiderAtom, beq_false_of_ne h, checkValue_irrational_iff,
          extractIrrationalBounds, h, hr]
  | restriction t fs =>
    by_cases ht : t = owlReal
    · subst t
      simp only [evalWiderAtom, Bool.and_eq_true, checkValue_irrational_iff, true_and,
        List.all_eq_true, reduceCtorEq, false_or, extractIrrationalBounds, ↓reduceIte]
      constructor
      · rintro ⟨hv, hf⟩
        exact ⟨hv, (checkAboveFacets_iff fs {} q hv).mp ⟨⟨trivial, trivial⟩, hf⟩⟩
      · rintro ⟨hv, hb⟩
        exact ⟨hv, ((checkAboveFacets_iff fs {} q hv).mpr hb).2⟩
    · simp [evalWiderAtom, checkValue_irrational_iff, extractIrrationalBounds, ht]
  | oneOf ls => simp [evalWiderAtom_oneOf_irrational, extractIrrationalBounds]
  | _ => simp [evalWiderAtom, extractIrrationalBounds]

private theorem evalWiderPartition_irrational_iff {pos neg : List DataRange} {q : Rat}
    (hvalid : DecimalValue q ∧ q.den ≠ 1)
    (hneg : .datatype literalDatatype ∉ neg)
    (hpos : ∀ a ∈ pos, a = .datatype literalDatatype ∨ (extractIrrationalBounds a).isSome) :
    evalWiderPartition pos neg (.irrational q) = true ↔
      ∃ b ∈ vennIrrationalBounds pos neg, b.contains q := by
  have heval (a : DataRange) : evalWiderAtom a (.irrational q) = true ↔
      a = .datatype literalDatatype ∨ ∃ b, extractIrrationalBounds a = some b ∧ b.contains q := by
    rw [evalWiderAtom_irrational_iff]
    exact or_congr Iff.rfl ⟨And.right, And.intro hvalid⟩
  have hfalse (a : DataRange) : (!evalWiderAtom a (.irrational q)) = true ↔
      ¬ (a = .datatype literalDatatype ∨ ∃ b, extractIrrationalBounds a = some b ∧ b.contains q) := by
    simpa only [Bool.not_eq_true', Bool.eq_false_iff] using not_congr (heval a)
  simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, heval, hfalse, vennIrrationalBounds,
    mem_foldSubtractRatBounds_iff, List.mem_singleton, exists_eq_left,
    foldr_intersect_rat_iff, List.mem_filterMap]
  refine and_congr ?_ ?_
  · constructor
    · intro h b
      rintro ⟨a, ha, hab⟩
      rcases h a ha with rfl | ⟨b', he, hc⟩
      · simp [extractIrrationalBounds, show literalDatatype ≠ owlReal by decide] at hab
      · rw [hab] at he
        cases he
        exact hc
    · intro h a ha
      rcases hpos a ha with hl | he
      · exact .inl hl
      · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp he
        exact .inr ⟨b, hb, h b ⟨a, ha, hb⟩⟩
  · constructor
    · rintro h b ⟨a, ha, hb⟩ hc
      exact h a ha (.inr ⟨b, hb, hc⟩)
    · intro h a ha
      rintro (rfl | ⟨b, hb, hc⟩)
      · exact hneg ha
      · exact h b ⟨a, ha, hb⟩ hc

private theorem noNumericPosAtom_true_of_nonNum {pos : List DataRange} {v : Value}
    (hv : ∀ q, v ≠ .number q) (hirr : ∀ q, v ≠ .irrational q)
    (hpos : ∀ a ∈ pos, evalWiderAtom a v = true) :
    noNumericPosAtom pos = true := by
  unfold noNumericPosAtom
  rw [Bool.not_eq_true', List.any_eq_false]
  intro a ha
  have hev := hpos a ha
  cases a with
  | datatype t =>
    cases h : (numericBase t).isSome
    · simp [h]
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp h
      have hne : t ≠ literalDatatype := by
        intro rfl
        have hf : (numericBase literalDatatype).isSome = false := by decide
        rw [hf] at h; cases h
      simp [evalWiderAtom, beq_false_of_ne hne, checkValue_numericBase_false hb hv (hnot := hirr)] at hev
  | restriction t fs =>
    cases h : (numericBase t).isSome
    · simp [h]
    · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp h
      simp [evalWiderAtom, checkValue_numericBase_false hb hv (hnot := hirr)] at hev
  | _ => simp

theorem base_cover_of_evalWiderPartition {K : Nat} {pos neg : List DataRange}
    (hadm : base_widerAtomsAdmissible (pos ++ neg) = true)
    (i : Interpretation datatypeMap)
    {v₀ : Value} (hv₀ : evalWiderPartition pos neg v₀ = true)
    (ha₀ : ∃ a₀ ∈ pos, a₀ ≠ .datatype literalDatatype)
    (hdate : ∀ dt, v₀ ≠ .dateTime dt) :
    K ≤ ((base_widerCandidates K pos neg).eraseDups.filter (evalWiderPartition pos neg)).length ∨
      v₀ ∈ base_widerCandidates K pos neg := by
  simp only [base_widerAtomsAdmissible, List.all_eq_true, List.mem_append] at hadm
  have hallAtom := hadm
  have hpos : ∀ a ∈ pos, base_isWiderExactAtom a = true := fun a ha => hallAtom a (.inl ha)
  have hneg : ∀ a ∈ neg, base_isWiderExactAtom a = true := fun a ha => hallAtom a (.inr ha)
  obtain ⟨hposAll, hnegAll⟩ := Bool.and_eq_true_iff.mp hv₀
  have hposEv (a : DataRange) (ha : a ∈ pos) : evalWiderAtom a v₀ = true :=
    List.all_eq_true.mp hposAll a ha
  have hnegEv (a : DataRange) (ha : a ∈ neg) : evalWiderAtom a v₀ = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hnegAll a ha
  have hnolit (a : DataRange) (ha : a ∈ neg) : a ≠ .datatype literalDatatype := by
    intro rfl; have := hnegEv (.datatype literalDatatype) ha; simp [evalWiderAtom] at this
  by_cases honePos : ∃ ls, DataRange.oneOf ls ∈ pos
  · obtain ⟨ls, hls⟩ := honePos
    have hmem : v₀ ∈ allOneOfValues pos :=
      w_mem_allOneOfValues_of_mem hls (evalWiderAtom_oneOf_mem (hposEv (.oneOf ls) hls))
    refine .inr ?_
    simp only [base_widerCandidates, List.mem_append]
    right
    left; left; left; left; left; left; left; left; left; left; left; left; right; left
    exact hmem
  · have hnoOneOfPos (a : DataRange) (ha : a ∈ pos) (ls : List Literal) : a ≠ .oneOf ls :=
      fun h => honePos ⟨ls, h ▸ ha⟩
    obtain ⟨a₀, ha₀Mem, ha₀Ne⟩ := ha₀
    have ha₀Ev := hposEv a₀ ha₀Mem
    cases v₀ with
    | boolean b =>
      refine .inr ?_
      simp only [base_widerCandidates, List.mem_append]
      right
      left; left; left; left; left; left; left; left; left; left; left; left; left
      cases b <;> simp
    | float f =>
      have := evalWiderAtom_float_or_double_false (hpos a₀ ha₀Mem) ha₀Ne (hnoOneOfPos a₀ ha₀Mem)
        (.float f) (.inl ⟨f, rfl⟩)
      rw [ha₀Ev] at this; cases this
    | double d =>
      have := evalWiderAtom_float_or_double_false (hpos a₀ ha₀Mem) ha₀Ne (hnoOneOfPos a₀ ha₀Mem)
        (.double d) (.inr ⟨d, rfl⟩)
      rw [ha₀Ev] at this; cases this
    | number q =>
      have hposOnlyNum (a : DataRange) (ha : a ∈ pos) :
          a = .datatype literalDatatype ∨ ∃ k b, extractNumAtom a = some (k, b) ∧ k.holds q ∧ b.contains q := by
        by_cases hlit : a = .datatype literalDatatype
        · exact .inl hlit
        · cases hex : extractNumAtom a with
          | none =>
            have hf := evalWiderAtom_nonNum_number_false (hpos a ha) hlit (hnoOneOfPos a ha) hex q
            rw [hposEv a ha] at hf; cases hf
          | some kb =>
            rcases kb with ⟨k, b⟩
            obtain ⟨q', hq', hkq, hbq⟩ :=
              (evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.number q)).mp (hposEv a ha)
            have := Value.number.inj hq'; subst this
            exact .inr ⟨k, b, rfl, hkq, hbq⟩
      by_cases hden1 : q.den = 1
      · have hqEq : Value.number q = Value.integer q.num := by
          simp only [Value.integer]; congr 1; apply Rat.ext <;> simp [hden1]
        have hevalInt (z : Int) :
            evalWiderPartition pos neg (.integer z) = true ↔
              ∃ b ∈ vennNumIntBounds pos neg, b.contains z := by
          simp only [vennNumIntBounds, mem_foldSubtractBounds_iff, List.mem_singleton,
            exists_eq_left, foldr_intersect_int_iff, List.mem_filterMap, List.mem_flatMap,
            evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
          refine and_congr ?_ ?_
          · constructor
            · intro h b ⟨a, ha, hmap⟩
              cases hex : extractNumAtom a with
              | none => simp [hex] at hmap
              | some kb =>
                rcases kb with ⟨k, rb⟩
                simp only [hex, Option.map_some, Option.some.injEq] at hmap
                subst hmap
                obtain ⟨q', hq', _, hcon⟩ :=
                  (evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.integer z)).mp (h a ha)
                have hqe := Value.number.inj hq'
                rw [← hqe] at hcon
                exact (rb.toIntBounds_iff z).mpr hcon
            · intro h a ha
              rcases hposOnlyNum a ha with rfl | ⟨k, rb, hex, _, _⟩
              · rfl
              · rw [evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.integer z)]
                have hk : k.holds (Rat.ofInt z) := by
                  cases k <;> simp [NumericKind.holds]
                  exact decimalValue_ofInt z
                have hcon : rb.toIntBounds.contains z :=
                  h rb.toIntBounds ⟨a, ha, by simp [hex]⟩
                exact ⟨Rat.ofInt z, rfl, hk, (rb.toIntBounds_iff z).mp hcon⟩
          · constructor
            · intro h b ⟨a, ha, hb⟩
              exact (evalWiderAtom_neg_int_iff (hneg a ha) (hnolit a ha) i z).mp (h a ha) b hb
            · intro h a ha
              exact (evalWiderAtom_neg_int_iff (hneg a ha) (hnolit a ha) i z).mpr fun b hb =>
                h b ⟨a, ha, hb⟩
        let sInts := sampleIntSet K (vennNumIntBounds pos neg)
        by_cases hlt : sInts.length < K
        · have hqIn := (hevalInt q.num).mp (hqEq ▸ hv₀)
          have hmem : q.num ∈ sInts := sampleIntSet_complete_of_lt K _ hlt hqIn
          refine .inr ?_
          rw [hqEq]
          simp only [base_widerCandidates, List.mem_append]
          right
          left; left; left; left; left; left; left; left; left; left; left; right
          exact List.mem_map_of_mem hmem
        · refine .inl ?_
          let xs := sInts.map Value.integer
          have hnd : xs.Nodup := w_nodup_map_inj
            (fun h => congrArg Rat.num (Value.number.inj h)) (sampleIntSet_nodup K _)
          have hsub : ∀ x ∈ xs, x ∈ base_widerCandidates K pos neg := fun x hx => by
            simp only [base_widerCandidates, List.mem_append]
            right
            left; left; left; left; left; left; left; left; left; left; left; right
            exact hx
          have hall : (xs.filter (evalWiderPartition pos neg)).length = xs.length := by
            have hfeq : xs.filter (evalWiderPartition pos neg) = xs :=
              List.filter_eq_self.mpr fun x hx => by
                obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
                exact (hevalInt z).mpr (sampleIntSet_sound K _ hz)
            rw [hfeq]
          have hle := w_filter_length_le_of_sub_eraseDups xs (base_widerCandidates K pos neg)
            (evalWiderPartition pos neg) hnd hsub
          have hlen : xs.length = sInts.length := List.length_map Value.integer
          omega
      · by_cases hdec : DecimalValue q
        · have hevalDec (q' : Rat) (hdec' : DecimalValue q') (hden' : q'.den ≠ 1) :
              evalWiderPartition pos neg (.number q') = true ↔
                ∃ b ∈ vennNumRatBounds .dec pos neg, b.contains q' := by
            simp only [vennNumRatBounds, mem_foldSubtractRatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_rat_iff, List.mem_filterMap, List.mem_flatMap,
              evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
            refine and_congr ?_ ?_
            · constructor
              · intro h b ⟨a, ha, hmap⟩
                cases hex : extractNumAtom a with
                | none => simp [hex] at hmap
                | some kb =>
                  rcases kb with ⟨k, rb⟩
                  simp only [hex, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  obtain ⟨q'', hq'', _, hcon⟩ :=
                    (evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.number q')).mp (h a ha)
                  have := Value.number.inj hq''; subst this; exact hcon
              · intro h a ha
                rcases hposOnlyNum a ha with rfl | ⟨k, rb, hex, hkq, _⟩
                · rfl
                · rw [evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.number q')]
                  have hk' : k.holds q' := by
                    cases k
                    · exact (hden1 hkq).elim
                    · exact hdec'
                    · trivial
                  exact ⟨q', rfl, hk', h rb ⟨a, ha, by simp [hex]⟩⟩
            · constructor
              · intro h b ⟨a, ha, hb⟩
                exact (evalWiderAtom_neg_rat_iff (hneg a ha) (hnolit a ha) i (.inl ⟨rfl, hdec', hden'⟩)).mp
                  (h a ha) b hb
              · intro h a ha
                exact (evalWiderAtom_neg_rat_iff (hneg a ha) (hnolit a ha) i (.inl ⟨rfl, hdec', hden'⟩)).mpr
                  fun b hb => h b ⟨a, ha, hb⟩
          let sDecs := sampleProperDecSet K (vennNumRatBounds .dec pos neg)
          by_cases hlt : sDecs.length < K
          · have hqIn := (hevalDec q hdec hden1).mp hv₀
            have hmem : q ∈ sDecs := sampleProperDecSet_complete_of_lt K _ hlt hqIn hdec hden1
            refine .inr ?_
            simp only [base_widerCandidates, List.mem_append]
            right
            left; left; left; left; left; left; left; left; left; left; right
            exact List.mem_map_of_mem hmem
          · refine .inl ?_
            let xs := sDecs.map Value.number
            have hnd : xs.Nodup := w_nodup_map_inj (fun h => Value.number.inj h) (sampleProperDecSet_nodup K _)
            have hsub : ∀ x ∈ xs, x ∈ base_widerCandidates K pos neg := fun x hx => by
              simp only [base_widerCandidates, List.mem_append]
              right
              left; left; left; left; left; left; left; left; left; left; right
              exact hx
            have hall : (xs.filter (evalWiderPartition pos neg)).length = xs.length := by
              have hfeq : xs.filter (evalWiderPartition pos neg) = xs :=
                List.filter_eq_self.mpr fun x hx => by
                  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
                  obtain ⟨hcon, hdec', hden'⟩ := sampleProperDecSet_sound K _ hq'
                  exact (hevalDec q' hdec' hden').mpr hcon
              rw [hfeq]
            have hle := w_filter_length_le_of_sub_eraseDups xs (base_widerCandidates K pos neg)
              (evalWiderPartition pos neg) hnd hsub
            have hlen : xs.length = sDecs.length := List.length_map Value.number
            omega
        · have hevalRat (q' : Rat) (hndec' : ¬ DecimalValue q') :
              evalWiderPartition pos neg (.number q') = true ↔
                ∃ b ∈ vennNumRatBounds .rat pos neg, b.contains q' := by
            simp only [vennNumRatBounds, mem_foldSubtractRatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_rat_iff, List.mem_filterMap, List.mem_flatMap,
              evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
            refine and_congr ?_ ?_
            · constructor
              · intro h b ⟨a, ha, hmap⟩
                cases hex : extractNumAtom a with
                | none => simp [hex] at hmap
                | some kb =>
                  rcases kb with ⟨k, rb⟩
                  simp only [hex, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  obtain ⟨q'', hq'', _, hcon⟩ :=
                    (evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.number q')).mp (h a ha)
                  have := Value.number.inj hq''; subst this; exact hcon
              · intro h a ha
                rcases hposOnlyNum a ha with rfl | ⟨k, rb, hex, hkq, _⟩
                · rfl
                · rw [evalWiderAtom_extractNumAtom_iff (hpos a ha) hex i (.number q')]
                  have hk' : k.holds q' := by
                    cases k
                    · exact (hden1 hkq).elim
                    · exact (hdec hkq).elim
                    · trivial
                  exact ⟨q', rfl, hk', h rb ⟨a, ha, by simp [hex]⟩⟩
            · constructor
              · intro h b ⟨a, ha, hb⟩
                exact (evalWiderAtom_neg_rat_iff (hneg a ha) (hnolit a ha) i (.inr ⟨rfl, hndec'⟩)).mp
                  (h a ha) b hb
              · intro h a ha
                exact (evalWiderAtom_neg_rat_iff (hneg a ha) (hnolit a ha) i (.inr ⟨rfl, hndec'⟩)).mpr
                  fun b hb => h b ⟨a, ha, hb⟩
          let sRats := sampleNonDecRatSet K (vennNumRatBounds .rat pos neg)
          by_cases hlt : sRats.length < K
          · have hqIn := (hevalRat q hdec).mp hv₀
            have hmem : q ∈ sRats := sampleNonDecRatSet_complete_of_lt K _ hlt hqIn hdec
            refine .inr ?_
            simp only [base_widerCandidates, List.mem_append]
            right
            left; left; left; left; left; left; left; left; left; right
            exact List.mem_map_of_mem hmem
          · refine .inl ?_
            let xs := sRats.map Value.number
            have hnd : xs.Nodup := w_nodup_map_inj (fun h => Value.number.inj h) (sampleNonDecRatSet_nodup K _)
            have hsub : ∀ x ∈ xs, x ∈ base_widerCandidates K pos neg := fun x hx => by
              simp only [base_widerCandidates, List.mem_append]
              right
              left; left; left; left; left; left; left; left; left; right
              exact hx
            have hall : (xs.filter (evalWiderPartition pos neg)).length = xs.length := by
              have hfeq : xs.filter (evalWiderPartition pos neg) = xs :=
                List.filter_eq_self.mpr fun x hx => by
                  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hx
                  obtain ⟨hcon, hndec'⟩ := sampleNonDecRatSet_sound K _ hq'
                  exact (hevalRat q' hndec').mpr hcon
              rw [hfeq]
            have hle := w_filter_length_le_of_sub_eraseDups xs (base_widerCandidates K pos neg)
              (evalWiderPartition pos neg) hnd hsub
            have hlen : xs.length = sRats.length := List.length_map Value.number
            omega
    | plainLiteral s lang =>
      have hnoNum : noNumericPosAtom pos = true :=
        noNumericPosAtom_true_of_nonNum (fun _ h => by cases h) (fun _ h => by cases h) hposEv
      by_cases hlang : lang = ""
      · subst hlang
        by_cases hsub : (pos ++ neg).any atomUsesStrSubtype = true
        · let bounds := vennLenBounds extractStrOrPlainLen pos neg
          have hallLen (a : DataRange) (b : NatBounds) (hexact : base_isWiderExactAtom a = true)
              (hb : extractStrOrPlainLen a = some b) (s' : String) :
              evalWiderAtom a (Value.string s') = true ↔ b.contains s'.length := by
            have hnolit : a ≠ .datatype literalDatatype := by intro rfl; cases hb
            have hnoone : ∀ ls, a ≠ .oneOf ls := by intro ls rfl; cases hb
            simpa [hb] using evalWiderAtom_string_noSub_iff i hexact (lenAtom_noSubtype hb)
              hnolit hnoone s'
          have hsBounds : ∃ b ∈ bounds, b.contains s.length := by
            simp only [bounds, vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap]
            refine ⟨fun b ⟨a, ha, hb⟩ => (hallLen a b (hpos a ha) hb s).mp (hposEv a ha), ?_⟩
            intro b ⟨a, ha, hb⟩ hlen
            have he := (hallLen a b (hneg a ha) hb s).mpr hlen
            rw [hnegEv a ha] at he
            cases he
          have heval (s' : String) (hflag : stringSubtypeFlags s' = stringSubtypeFlags s)
              (havoid : Value.string s' ∉ allOneOfValues neg)
              (hmem : ∃ b ∈ bounds, b.contains s'.length) :
              evalWiderPartition pos neg (Value.string s') = true := by
            simp only [bounds, vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap] at hmem
            simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
            constructor
            · intro a ha
              cases hflagA : atomUsesStrSubtype a
              · by_cases hlit : a = .datatype literalDatatype
                · subst a
                  rfl
                · have hlen := evalWiderAtom_string_noSub_iff i (hpos a ha) hflagA hlit
                    (hnoOneOfPos a ha) s
                  obtain ⟨b, hb, _⟩ := hlen.mp (hposEv a ha)
                  exact (hallLen a b (hpos a ha) hb s').mpr (hmem.1 b ⟨a, ha, hb⟩)
              · rw [evalWiderAtom_subtype_eq hflagA hflag]
                exact hposEv a ha
            · intro a ha
              by_cases hone : ∃ ls, a = .oneOf ls
              · obtain ⟨ls, rfl⟩ := hone
                exact evalWiderAtom_oneOf_not_mem fun hm => havoid (w_mem_allOneOfValues_of_mem ha hm)
              cases hflagA : atomUsesStrSubtype a
              · apply Bool.eq_false_iff.mpr
                intro ht
                obtain ⟨b, hb, hlen⟩ := (evalWiderAtom_string_noSub_iff i (hneg a ha) hflagA
                  (hnolit a ha) (fun ls eq => hone ⟨ls, eq⟩) s').mp ht
                exact hmem.2 b ⟨a, ha, hb⟩ hlen
              · rw [evalWiderAtom_subtype_eq hflagA hflag]
                exact hnegEv a ha
          let count := K + (allOneOfValues neg).length
          have hchoose : ∃ c ∈ stringCharacterProfiles, ∀ k,
              stringSubtypeFlags (stratumWitness c k) = stringSubtypeFlags s := by
            have hstrEq (c : Char) (k : Nat)
                (hnorm : isNormalizedString (stratumWitness c k) = isNormalizedString s)
                (htok : isToken (stratumWitness c k) = isToken s)
                (hnm : isNMTOKEN (stratumWitness c k) = isNMTOKEN s)
                (hname : isName (stratumWitness c k) = isName s)
                (hnc : isNCName (stratumWitness c k) = isNCName s)
                (hlang : isLanguageTag (stratumWitness c k) = isLanguageTag s) :
                stringSubtypeFlags (stratumWitness c k) = stringSubtypeFlags s := by
              simp only [stringSubtypeFlags, hnorm, htok, hnm, hname, hnc, hlang]
            by_cases hlang : isLanguageTag s = true
            · refine ⟨'a', by simp [stringCharacterProfiles], fun k => ?_⟩
              have lang : isLanguageTag (stratumWitness 'a' k) = true := by
                simpa [stratumWitness] using isLanguageTag_languageWitness k
              have nc := isNCName_of_isLanguageTag lang
              have name := isName_of_isNCName nc
              have nm := isNMTOKEN_of_isName name
              have tok := isToken_of_isNMTOKEN nm
              have ncS := isNCName_of_isLanguageTag hlang
              have nameS := isName_of_isNCName ncS
              have nmS := isNMTOKEN_of_isName nameS
              have tokS := isToken_of_isNMTOKEN nmS
              exact hstrEq 'a' k ((isNormalizedString_of_isToken tok).trans
                (isNormalizedString_of_isToken tokS).symm) (tok.trans tokS.symm)
                (nm.trans nmS.symm) (name.trans nameS.symm) (nc.trans ncS.symm) (lang.trans hlang.symm)
            · have hlang := Bool.eq_false_iff.mpr hlang
              by_cases hnc : isNCName s = true
              · have hn := isName_of_isNCName hnc
                have hnm := isNMTOKEN_of_isName hn
                have ht := isToken_of_isNMTOKEN hnm
                have hnorm := isNormalizedString_of_isToken ht
                refine ⟨'_', by simp [stringCharacterProfiles], fun k => ?_⟩
                obtain ⟨a, b, c, d, e⟩ := stratumStr_flags_underscore k
                apply hstrEq '_' k
                all_goals simp only [stratumWitness, show '_' ≠ 'a' by decide, ite_false]
                · exact a.trans hnorm.symm
                · exact b.trans ht.symm
                · exact c.trans hnm.symm
                · exact d.trans hn.symm
                · exact e.trans hnc.symm
                · exact (isLanguageTag_false_of_head (c := '_') (by decide)).trans hlang.symm
              · have hnc := Bool.eq_false_iff.mpr hnc
                by_cases hn : isName s = true
                · have hnm := isNMTOKEN_of_isName hn
                  have ht := isToken_of_isNMTOKEN hnm
                  have hnorm := isNormalizedString_of_isToken ht
                  refine ⟨':', by simp [stringCharacterProfiles], fun k => ?_⟩
                  obtain ⟨a, b, c, d, e⟩ := stratumStr_flags_colon k
                  apply hstrEq ':' k
                  all_goals simp only [stratumWitness, show ':' ≠ 'a' by decide, ite_false]
                  · exact a.trans hnorm.symm
                  · exact b.trans ht.symm
                  · exact c.trans hnm.symm
                  · exact d.trans hn.symm
                  · exact e.trans hnc.symm
                  · exact (isLanguageTag_false_of_head (c := ':') (by decide)).trans hlang.symm
                · have hn := Bool.eq_false_iff.mpr hn
                  by_cases hnm : isNMTOKEN s = true
                  · have ht := isToken_of_isNMTOKEN hnm
                    have hnorm := isNormalizedString_of_isToken ht
                    refine ⟨'0', by simp [stringCharacterProfiles], fun k => ?_⟩
                    obtain ⟨a, b, c, d, e⟩ := stratumStr_flags_zero k
                    apply hstrEq '0' k
                    all_goals simp only [stratumWitness, show '0' ≠ 'a' by decide, ite_false]
                    · exact a.trans hnorm.symm
                    · exact b.trans ht.symm
                    · exact c.trans hnm.symm
                    · exact d.trans hn.symm
                    · exact e.trans hnc.symm
                    · exact (isLanguageTag_false_of_head (c := '0') (by decide)).trans hlang.symm
                  · have hnm := Bool.eq_false_iff.mpr hnm
                    by_cases ht : isToken s = true
                    · have hnorm := isNormalizedString_of_isToken ht
                      refine ⟨'!', by simp [stringCharacterProfiles], fun k => ?_⟩
                      obtain ⟨a, b, c, d, e⟩ := stratumStr_flags_bang k
                      apply hstrEq '!' k
                      all_goals simp only [stratumWitness, show '!' ≠ 'a' by decide, ite_false]
                      · exact a.trans hnorm.symm
                      · exact b.trans ht.symm
                      · exact c.trans hnm.symm
                      · exact d.trans hn.symm
                      · exact e.trans hnc.symm
                      · exact (isLanguageTag_false_of_head (c := '!') (by decide)).trans hlang.symm
                    · have ht := Bool.eq_false_iff.mpr ht
                      by_cases hnorm : isNormalizedString s = true
                      · refine ⟨' ', by simp [stringCharacterProfiles], fun k => ?_⟩
                        obtain ⟨a, b, c, d, e⟩ := stratumStr_flags_space k
                        apply hstrEq ' ' k
                        all_goals simp only [stratumWitness, show ' ' ≠ 'a' by decide, ite_false]
                        · exact a.trans hnorm.symm
                        · exact b.trans ht.symm
                        · exact c.trans hnm.symm
                        · exact d.trans hn.symm
                        · exact e.trans hnc.symm
                        · exact (isLanguageTag_false_of_head (c := ' ') (by decide)).trans hlang.symm
                      · have hnorm := Bool.eq_false_iff.mpr hnorm
                        refine ⟨'\t', by simp [stringCharacterProfiles], fun k => ?_⟩
                        obtain ⟨a, b, c, d, e⟩ := stratumStr_flags_tab k
                        apply hstrEq '\t' k
                        all_goals simp only [stratumWitness, show '\t' ≠ 'a' by decide, ite_false]
                        · exact a.trans hnorm.symm
                        · exact b.trans ht.symm
                        · exact c.trans hnm.symm
                        · exact d.trans hn.symm
                        · exact e.trans hnc.symm
                        · exact (isLanguageTag_false_of_head (c := '\t') (by decide)).trans hlang.symm
          let accept := matchesSubtypes pos neg
          have hacceptFlags (t : String) (hflags : stringSubtypeFlags t = stringSubtypeFlags s) :
              accept t = true := by
            simp only [accept, matchesSubtypes, Bool.and_eq_true, List.all_eq_true, List.mem_filter,
              Bool.not_eq_true']
            exact ⟨fun a ha => (evalWiderAtom_subtype_eq ha.2 hflags).trans (hposEv a ha.1),
              fun a ha => (evalWiderAtom_subtype_eq ha.2 hflags).trans (hnegEv a ha.1)⟩
          obtain ⟨c, hc, hflags⟩ := hchoose
          have hcan : stringCharacterProfiles.any (fun c => accept (stratumWitness c 0)) = true :=
            List.any_eq_true.mpr ⟨c, hc, hacceptFlags _ (hflags 0)⟩
          have htier : ((pos ++ neg).any atomUsesStrSubtype &&
              stringCharacterProfiles.any (fun c => accept (stratumWitness c 0))) = true :=
            Bool.and_eq_true_iff.mpr ⟨hsub, hcan⟩
          by_cases hquick : K ≤ (quickSubtypeCandidates K pos neg bounds).length
          · apply Or.inl
            apply Nat.le_trans hquick
            apply StringLengthCells.length_le_of_nodup_subset (nodup_eraseDups_list _)
            intro v hv
            have hholds := (List.mem_filter.mp (List.mem_eraseDups.mp hv)).2
            refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ?_, hholds⟩
            simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
            right
            left; left; left; left; left; left; left; right
            rw [ite_eq_left htier, ite_eq_left hquick]
            exact hv
          let count := K + (allOneOfValues neg).length
          have hCandidate (s' : String) (hs' : s' ∈ sampleSubtypeLengths count bounds accept) :
              Value.string s' ∈ base_widerCandidates K pos neg := by
            simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
            right
            left; left; left; left; left; left; left; right
            rw [ite_eq_left htier, ite_eq_right hquick]
            exact List.mem_map_of_mem hs'
          obtain ⟨b, hb, hsLength⟩ := hsBounds
          cases upper : b.upper with
          | none =>
            refine .inl (w_bounded_family_ge_K K
              (fun k => Value.string (stratumWitness c (b.lower + k))) (fun _ _ eq => ?_) ?_ ?_)
            · have hEq := stratumWitness_inj c (Value.plainLiteral.inj eq).1
              omega
            · intro v hv
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
              apply hCandidate
              rw [sampleSubtypeLengths, List.mem_flatMap]
              refine ⟨b, hb, ?_⟩
              rw [upper, List.mem_flatMap]
              exact ⟨c, hc, List.mem_map_of_mem hk⟩
            · intro k _ havoid
              refine heval _ (hflags _) havoid ⟨b, hb, ?_⟩
              simp only [NatBounds.contains, upper, Option.elim_none, and_true, stratumWitness]
              split
              · rw [languageWitness_length]
                omega
              · rw [stratumStr_length]
                omega
          | some hi =>
            have hlo : b.lower ≤ s.length := hsLength.1
            have hhi : s.length ≤ hi := by simpa [upper] using hsLength.2
            have haccept : accept (String.ofList (s.toList.map stringCharacterProfile)) = true :=
              hacceptFlags _ (by simpa using stringSubtypeFlags_profile s.toList)
            have hm (t : String) (ht : t ∈ StringLengthCells.sample count s.length accept) :
                Value.string t ∈ base_widerCandidates K pos neg := by
              apply hCandidate
              rw [sampleSubtypeLengths, List.mem_flatMap]
              refine ⟨b, hb, ?_⟩
              rw [upper, List.mem_flatMap]
              exact ⟨s.length, List.mem_range'.mpr ⟨s.length - b.lower, by omega, by omega⟩, ht⟩
            have hc : s ∈ StringLengthCells.sample count s.length accept ∨
                ∃ ws : List String, ws.Nodup ∧ count ≤ ws.length ∧
                  ∀ t ∈ ws, t ∈ StringLengthCells.sample count s.length accept ∧
                    t.length = s.length ∧ stringSubtypeFlags t = stringSubtypeFlags s := by
              simpa [String.length] using StringLengthCells.sample_cover count s.toList haccept
            rcases hc with hc | ⟨ws, hnd, hcount, hw⟩
            · exact .inr (hm s hc)
            · let vs := ws.map Value.string
              have hvnd : vs.Nodup := hnd.map Value.string (fun _ _ hn eq =>
                hn (Value.plainLiteral.inj eq).1)
              have hge := w_filter_pred_length_ge_of_avoid vs (allOneOfValues neg)
                (evalWiderPartition pos neg) hvnd fun x hx havoid => by
                  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
                  obtain ⟨_, hl, hf⟩ := hw t ht
                  exact heval t hf havoid ⟨b, hb, hl.symm ▸ hsLength⟩
              have hle := w_filter_length_le_of_sub_eraseDups vs (base_widerCandidates K pos neg)
                (evalWiderPartition pos neg) hvnd fun x hx => by
                  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
                  exact hm t (hw t ht).1
              have hvl : vs.length = ws.length := List.length_map ..
              exact .inl (by dsimp [count] at hcount; omega)
        · have hnoSub : ∀ a ∈ pos ++ neg, atomUsesStrSubtype a = false := fun a ha => by
            cases h : atomUsesStrSubtype a
            · rfl
            · exact (hsub (List.any_eq_true.mpr ⟨a, ha, h⟩)).elim
          have hposOnlySP (a : DataRange) (ha : a ∈ pos) :
              a = .datatype literalDatatype ∨ ∃ b, extractStrOrPlainLen a = some b := by
            by_cases hlit : a = .datatype literalDatatype
            · exact .inl hlit
            · obtain ⟨b, hb, _⟩ :=
                (evalWiderAtom_string_noSub_iff i (hpos a ha) (hnoSub a (List.mem_append_left _ ha))
                  hlit (hnoOneOfPos a ha) s).mp (hposEv a ha)
              exact .inr ⟨b, hb⟩
          have hevalStr (s' : String) (hnb : Value.string s' ∉ allOneOfValues neg)
              (hb' : ∃ b ∈ vennLenBounds extractStrOrPlainLen pos neg, b.contains s'.length) :
              evalWiderPartition pos neg (Value.string s') = true := by
            simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap] at hb'
            simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
            refine ⟨fun a ha => ?_, fun a ha => ?_⟩
            · rcases hposOnlySP a ha with rfl | ⟨b, hb⟩
              · rfl
              · exact (evalWiderAtom_string_noSub_iff i (hpos a ha) (hnoSub a (List.mem_append_left _ ha))
                  (by intro rfl; cases hb) (hnoOneOfPos a ha) s').mpr ⟨b, hb, hb'.1 b ⟨a, ha, hb⟩⟩
            · by_cases h1 : ∃ ls, a = .oneOf ls
              · obtain ⟨ls, rfl⟩ := h1
                exact evalWiderAtom_oneOf_not_mem fun hm => hnb (w_mem_allOneOfValues_of_mem ha hm)
              · cases he : evalWiderAtom a (Value.string s')
                · rfl
                · obtain ⟨b, hb, hcon⟩ :=
                    (evalWiderAtom_string_noSub_iff i (hneg a ha) (hnoSub a (List.mem_append_right _ ha))
                      (hnolit a ha) (fun ls h => h1 ⟨ls, h⟩) s').mp he
                  exact (hb'.2 b ⟨a, ha, hb⟩ hcon).elim
          have hs₀In : ∃ b ∈ vennLenBounds extractStrOrPlainLen pos neg, b.contains s.length := by
            simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap]
            refine ⟨fun b ⟨a, ha, hb⟩ => ?_, fun b ⟨a, ha, hb⟩ hcon => ?_⟩
            · obtain ⟨b', hb', hcon⟩ :=
                (evalWiderAtom_string_noSub_iff i (hpos a ha) (hnoSub a (List.mem_append_left _ ha))
                  (by intro rfl; cases hb) (hnoOneOfPos a ha) s).mp (hposEv a ha)
              rw [hb] at hb'; cases hb'; exact hcon
            · have he := (evalWiderAtom_string_noSub_iff i (hneg a ha) (hnoSub a (List.mem_append_right _ ha))
                (hnolit a ha) (by intro ls rfl; cases hb) s).mpr ⟨b, hb, hcon⟩
              rw [hnegEv a ha] at he; cases he
          exact sampleLenStrings_cover
            Value.string (fun h => (Value.plainLiteral.inj h).1)
            (fun s' hs' => by
              simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
              right
              left; left; left; left; left; left; left; left; right
              exact List.mem_map_of_mem hs')
            hevalStr hs₀In
      · have hposOnlyPL (a : DataRange) (ha : a ∈ pos) :
            a = .datatype literalDatatype ∨ ∃ b, extractLenOf (rdf "PlainLiteral") a = some b := by
          by_cases hlit : a = .datatype literalDatatype
          · exact .inl hlit
          · obtain ⟨b, hb, _⟩ :=
              (evalWiderAtom_plainLiteral_lang_iff i (hpos a ha) hlit (hnoOneOfPos a ha) s lang hlang).mp
                (hposEv a ha)
            exact .inr ⟨b, hb⟩
        have hs₀In : ∃ b ∈ vennLenBounds (extractLenOf (rdf "PlainLiteral")) pos neg, b.contains s.length := by
          simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
            exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap]
          refine ⟨fun b ⟨a, ha, hb⟩ => ?_, fun b ⟨a, ha, hb⟩ hcon => ?_⟩
          · obtain ⟨b', hb', hcon⟩ :=
              (evalWiderAtom_plainLiteral_lang_iff i (hpos a ha) (by intro rfl; cases hb)
                (hnoOneOfPos a ha) s lang hlang).mp (hposEv a ha)
            rw [hb] at hb'; cases hb'; exact hcon
          · have he := (evalWiderAtom_plainLiteral_lang_iff i (hneg a ha) (hnolit a ha)
              (by intro ls rfl; cases hb) s lang hlang).mpr ⟨b, hb, hcon⟩
            rw [hnegEv a ha] at he; cases he
        obtain ⟨b, hbMem, hbCon⟩ := hs₀In
        have hbloCon : b.contains b.lower := by
          refine ⟨Nat.le_refl _, ?_⟩
          cases hup : b.upper with
          | none => trivial
          | some hi =>
            have h1 := hbCon.1
            have h2 : s.length ≤ hi := by simpa [hup] using hbCon.2
            simp only [Option.elim_some]; omega
        refine .inl (w_bounded_family_ge_K K
          (fun k => Value.plainLiteral (String.ofList (List.replicate b.lower 'a'))
            (String.ofList (List.replicate (k + 1) 'e')))
          (fun _ _ h => by
            have hl := congrArg String.length (Value.plainLiteral.inj h).2
            simp [String.length] at hl; omega)
          (fun x hx => by
            obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
            simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
            right
            left; left; left; left; left; left; right
            rw [List.mem_flatMap]
            exact ⟨b, hbMem, List.mem_map_of_mem hk⟩)
          (fun k _ hnb => by
            have hlne : String.ofList (List.replicate (k + 1) 'e') ≠ "" := by
              intro h; have := congrArg String.length h; simp [String.length] at this
            have hb' : ∃ b' ∈ vennLenBounds (extractLenOf (rdf "PlainLiteral")) pos neg,
                b'.contains (String.ofList (List.replicate b.lower 'a')).length :=
              ⟨b, hbMem, by simpa [String.length] using hbloCon⟩
            simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
              exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap] at hb'
            simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
            refine ⟨fun a ha => ?_, fun a ha => ?_⟩
            · rcases hposOnlyPL a ha with rfl | ⟨b', hb'eq⟩
              · rfl
              · exact (evalWiderAtom_plainLiteral_lang_iff i (hpos a ha) (by intro rfl; cases hb'eq)
                  (hnoOneOfPos a ha) _ _ hlne).mpr ⟨b', hb'eq, hb'.1 b' ⟨a, ha, hb'eq⟩⟩
            · by_cases h1 : ∃ ls, a = .oneOf ls
              · obtain ⟨ls, rfl⟩ := h1
                exact evalWiderAtom_oneOf_not_mem fun hm => hnb (w_mem_allOneOfValues_of_mem ha hm)
              · cases he : evalWiderAtom a _
                · rfl
                · obtain ⟨b', hb'eq, hcon⟩ :=
                    (evalWiderAtom_plainLiteral_lang_iff i (hneg a ha) (hnolit a ha)
                      (fun ls h => h1 ⟨ls, h⟩) _ _ hlne).mp he
                  exact (hb'.2 b' ⟨a, ha, hb'eq⟩ hcon).elim))
    | anyURI s =>
      have hposOnlyU (a : DataRange) (ha : a ∈ pos) :
          a = .datatype literalDatatype ∨ ∃ b, extractLenOf (xsd "anyURI") a = some b := by
        by_cases hlit : a = .datatype literalDatatype
        · exact .inl hlit
        · obtain ⟨b, hb, _⟩ := (evalWiderAtom_anyURI_iff i (hpos a ha) hlit (hnoOneOfPos a ha) s).mp (hposEv a ha)
          exact .inr ⟨b, hb⟩
      have hevalU (s' : String) (hnb : Value.anyURI s' ∉ allOneOfValues neg)
          (hb' : ∃ b ∈ vennLenBounds (extractLenOf (xsd "anyURI")) pos neg, b.contains s'.length) :
          evalWiderPartition pos neg (.anyURI s') = true := by
        simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
          exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap] at hb'
        simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rcases hposOnlyU a ha with rfl | ⟨b, hb⟩
          · rfl
          · exact (evalWiderAtom_anyURI_iff i (hpos a ha) (by intro rfl; cases hb) (hnoOneOfPos a ha) s').mpr
              ⟨b, hb, hb'.1 b ⟨a, ha, hb⟩⟩
        · by_cases h1 : ∃ ls, a = .oneOf ls
          · obtain ⟨ls, rfl⟩ := h1
            exact evalWiderAtom_oneOf_not_mem fun hm => hnb (w_mem_allOneOfValues_of_mem ha hm)
          · cases he : evalWiderAtom a (.anyURI s')
            · rfl
            · obtain ⟨b, hb, hcon⟩ :=
                (evalWiderAtom_anyURI_iff i (hneg a ha) (hnolit a ha) (fun ls h => h1 ⟨ls, h⟩) s').mp he
              exact (hb'.2 b ⟨a, ha, hb⟩ hcon).elim
      have hs₀In : ∃ b ∈ vennLenBounds (extractLenOf (xsd "anyURI")) pos neg, b.contains s.length := by
        simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
          exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap]
        refine ⟨fun b ⟨a, ha, hb⟩ => ?_, fun b ⟨a, ha, hb⟩ hcon => ?_⟩
        · obtain ⟨b', hb', hcon⟩ :=
            (evalWiderAtom_anyURI_iff i (hpos a ha) (by intro rfl; cases hb) (hnoOneOfPos a ha) s).mp (hposEv a ha)
          rw [hb] at hb'; cases hb'; exact hcon
        · have he := (evalWiderAtom_anyURI_iff i (hneg a ha) (hnolit a ha) (by intro ls rfl; cases hb) s).mpr ⟨b, hb, hcon⟩
          rw [hnegEv a ha] at he; cases he
      exact sampleLenStrings_cover
        Value.anyURI (fun h => Value.anyURI.inj h)
        (fun s' hs' => by
          have hnoNum : noNumericPosAtom pos = true :=
            noNumericPosAtom_true_of_nonNum (fun _ h => by cases h) (fun _ h => by cases h) hposEv
          simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
          right
          left; left; left; left; left; right
          exact List.mem_map_of_mem hs')
        hevalU hs₀In
    | xmlLiteral s =>
      have hs : checkCanonicalXMLLiteral s = true := by
        have hwa := hpos a₀ ha₀Mem
        cases a₀ with
        | datatype t =>
          have hne : t ≠ literalDatatype := fun h => ha₀Ne (congrArg DataRange.datatype h)
          simp only [evalWiderAtom, beq_false_of_ne hne] at ha₀Ev
          simp only [base_isWiderExactAtom, Bool.or_eq_true, beq_iff_eq] at hwa
          rcases hwa with (((((((((rfl | rfl) | hnum) | hstr) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
          · exact (hne rfl).elim
          · cases ha₀Ev
          · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
            rw [checkValue_numericBase_false hb (fun _ h => by cases h)] at ha₀Ev; cases ha₀Ev
          · obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hstr
            rw [checkValue_strTier_false ht (fun _ _ h => by cases h)] at ha₀Ev; cases ha₀Ev
          · cases ha₀Ev
          · obtain ⟨s', hs', heq⟩ := (valueSpace_xmlLiteral_iff _).mp ((checkValue_iff _ _).mp ha₀Ev)
            cases heq; exact hs'
          · cases ha₀Ev
          · cases ha₀Ev
          · cases ha₀Ev
          · cases ha₀Ev
        | restriction t fs =>
          simp only [base_isWiderExactAtom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hwa
          have hf : checkValue t (.xmlLiteral s) = false := by
            rcases hwa with ⟨hnum, _⟩ | ⟨ht, _⟩
            · obtain ⟨⟨_, _⟩, hb⟩ := Option.isSome_iff_exists.mp hnum
              exact checkValue_numericBase_false hb (fun _ h => by cases h)
            · rcases ht with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl
          simp [evalWiderAtom, hf] at ha₀Ev
        | oneOf ls => exact (hnoOneOfPos _ ha₀Mem ls rfl).elim
        | _ => cases hwa
      refine .inl (w_bounded_family_ge_K K
        (fun k => Value.xmlLiteral (String.ofList (List.replicate k 'a')))
        (fun _ _ h => by
          have hl := congrArg String.length (Value.xmlLiteral.inj h)
          simp [String.length] at hl; exact hl)
        (fun x hx => by
          have hnoNum : noNumericPosAtom pos = true :=
            noNumericPosAtom_true_of_nonNum (fun _ h => by cases h) (fun _ h => by cases h) hposEv
          simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
          right
          left; left; left; left; right; exact hx)
        (fun k _ hnb => by
          simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · rw [evalWiderAtom_xmlLiteral_eq (hpos a ha) (hnoOneOfPos a ha)
              (checkCanonicalXMLLiteral_replicate_a k) hs]; exact hposEv a ha
          · by_cases h1 : ∃ ls, a = .oneOf ls
            · obtain ⟨ls, rfl⟩ := h1
              exact evalWiderAtom_oneOf_not_mem fun hm => hnb (w_mem_allOneOfValues_of_mem ha hm)
            · rw [evalWiderAtom_xmlLiteral_eq (hneg a ha) (fun ls h => h1 ⟨ls, h⟩)
                (checkCanonicalXMLLiteral_replicate_a k) hs]; exact hnegEv a ha))
    | hexBinary bs =>
      have hposOnlyH (a : DataRange) (ha : a ∈ pos) :
          a = .datatype literalDatatype ∨ ∃ b, extractLenOf (xsd "hexBinary") a = some b := by
        by_cases hlit : a = .datatype literalDatatype
        · exact .inl hlit
        · obtain ⟨b, hb, _⟩ := (evalWiderAtom_hexBinary_iff i (hpos a ha) hlit (hnoOneOfPos a ha) bs).mp (hposEv a ha)
          exact .inr ⟨b, hb⟩
      have hevalH (bs' : List UInt8) (hnb : Value.hexBinary bs' ∉ allOneOfValues neg)
          (hb' : ∃ b ∈ vennLenBounds (extractLenOf (xsd "hexBinary")) pos neg, b.contains bs'.length) :
          evalWiderPartition pos neg (.hexBinary bs') = true := by
        simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
          exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap] at hb'
        simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rcases hposOnlyH a ha with rfl | ⟨b, hb⟩
          · rfl
          · exact (evalWiderAtom_hexBinary_iff i (hpos a ha) (by intro rfl; cases hb) (hnoOneOfPos a ha) bs').mpr
              ⟨b, hb, hb'.1 b ⟨a, ha, hb⟩⟩
        · by_cases h1 : ∃ ls, a = .oneOf ls
          · obtain ⟨ls, rfl⟩ := h1
            exact evalWiderAtom_oneOf_not_mem fun hm => hnb (w_mem_allOneOfValues_of_mem ha hm)
          · cases he : evalWiderAtom a (.hexBinary bs')
            · rfl
            · obtain ⟨b, hb, hcon⟩ :=
                (evalWiderAtom_hexBinary_iff i (hneg a ha) (hnolit a ha) (fun ls h => h1 ⟨ls, h⟩) bs').mp he
              exact (hb'.2 b ⟨a, ha, hb⟩ hcon).elim
      have hbs₀In : ∃ b ∈ vennLenBounds (extractLenOf (xsd "hexBinary")) pos neg, b.contains bs.length := by
        simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
          exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap]
        refine ⟨fun b ⟨a, ha, hb⟩ => ?_, fun b ⟨a, ha, hb⟩ hcon => ?_⟩
        · obtain ⟨b', hb', hcon⟩ :=
            (evalWiderAtom_hexBinary_iff i (hpos a ha) (by intro rfl; cases hb) (hnoOneOfPos a ha) bs).mp (hposEv a ha)
          rw [hb] at hb'; cases hb'; exact hcon
        · have he := (evalWiderAtom_hexBinary_iff i (hneg a ha) (hnolit a ha) (by intro ls rfl; cases hb) bs).mpr ⟨b, hb, hcon⟩
          rw [hnegEv a ha] at he; cases he
      exact sampleWordBounds_cover BoundedWords.bytes 0
        Value.hexBinary (fun h => Value.hexBinary.inj h)
        (fun bs' hbs' => by
          have hnoNum : noNumericPosAtom pos = true :=
            noNumericPosAtom_true_of_nonNum (fun _ h => by cases h) (fun _ h => by cases h) hposEv
          simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
          right
          left; left; left; right
          exact List.mem_map_of_mem hbs')
        hevalH hbs₀In
    | base64Binary bs =>
      have hposOnlyB (a : DataRange) (ha : a ∈ pos) :
          a = .datatype literalDatatype ∨ ∃ b, extractLenOf (xsd "base64Binary") a = some b := by
        by_cases hlit : a = .datatype literalDatatype
        · exact .inl hlit
        · obtain ⟨b, hb, _⟩ := (evalWiderAtom_base64Binary_iff i (hpos a ha) hlit (hnoOneOfPos a ha) bs).mp (hposEv a ha)
          exact .inr ⟨b, hb⟩
      have hevalB (bs' : List UInt8) (hnb : Value.base64Binary bs' ∉ allOneOfValues neg)
          (hb' : ∃ b ∈ vennLenBounds (extractLenOf (xsd "base64Binary")) pos neg, b.contains bs'.length) :
          evalWiderPartition pos neg (.base64Binary bs') = true := by
        simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
          exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap] at hb'
        simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · rcases hposOnlyB a ha with rfl | ⟨b, hb⟩
          · rfl
          · exact (evalWiderAtom_base64Binary_iff i (hpos a ha) (by intro rfl; cases hb) (hnoOneOfPos a ha) bs').mpr
              ⟨b, hb, hb'.1 b ⟨a, ha, hb⟩⟩
        · by_cases h1 : ∃ ls, a = .oneOf ls
          · obtain ⟨ls, rfl⟩ := h1
            exact evalWiderAtom_oneOf_not_mem fun hm => hnb (w_mem_allOneOfValues_of_mem ha hm)
          · cases he : evalWiderAtom a (.base64Binary bs')
            · rfl
            · obtain ⟨b, hb, hcon⟩ :=
                (evalWiderAtom_base64Binary_iff i (hneg a ha) (hnolit a ha) (fun ls h => h1 ⟨ls, h⟩) bs').mp he
              exact (hb'.2 b ⟨a, ha, hb⟩ hcon).elim
      have hbs₀In : ∃ b ∈ vennLenBounds (extractLenOf (xsd "base64Binary")) pos neg, b.contains bs.length := by
        simp only [vennLenBounds, mem_foldSubtractNatBounds_iff, List.mem_singleton,
          exists_eq_left, foldr_intersect_nat_iff, List.mem_filterMap]
        refine ⟨fun b ⟨a, ha, hb⟩ => ?_, fun b ⟨a, ha, hb⟩ hcon => ?_⟩
        · obtain ⟨b', hb', hcon⟩ :=
            (evalWiderAtom_base64Binary_iff i (hpos a ha) (by intro rfl; cases hb) (hnoOneOfPos a ha) bs).mp (hposEv a ha)
          rw [hb] at hb'; cases hb'; exact hcon
        · have he := (evalWiderAtom_base64Binary_iff i (hneg a ha) (hnolit a ha) (by intro ls rfl; cases hb) bs).mpr ⟨b, hb, hcon⟩
          rw [hnegEv a ha] at he; cases he
      exact sampleWordBounds_cover BoundedWords.bytes 0
        Value.base64Binary (fun h => Value.base64Binary.inj h)
        (fun bs' hbs' => by
          have hnoNum : noNumericPosAtom pos = true :=
            noNumericPosAtom_true_of_nonNum (fun _ h => by cases h) (fun _ h => by cases h) hposEv
          simp only [base_widerCandidates, hnoNum, ↓reduceIte, List.mem_append]
          right
          left; left; right
          exact List.mem_map_of_mem hbs')
        hevalB hbs₀In
    | dateTime dt => exact (hdate dt rfl).elim
    | irrational q =>
      have hvalid : DecimalValue q ∧ q.den ≠ 1 := by
        rcases (evalWiderAtom_irrational_iff a₀ q).mp ha₀Ev with hl | h
        · exact (ha₀Ne hl).elim
        · exact h.1
      have hp (a : DataRange) (ha : a ∈ pos) :
          a = .datatype literalDatatype ∨ (extractIrrationalBounds a).isSome := by
        rcases (evalWiderAtom_irrational_iff a q).mp (hposEv a ha) with hl | ⟨_, b, hb, _⟩
        · exact .inl hl
        · exact .inr (Option.isSome_iff_exists.mpr ⟨b, hb⟩)
      have hn : .datatype literalDatatype ∉ neg := fun he => hnolit _ he rfl
      let bs := vennIrrationalBounds pos neg
      let samples := sampleProperDecSet K bs
      by_cases hlt : samples.length < K
      · have hq := (evalWiderPartition_irrational_iff hvalid hn hp).mp hv₀
        have hm := sampleProperDecSet_complete_of_lt K bs hlt hq hvalid.1 hvalid.2
        exact .inr (List.mem_append_left _ (List.mem_map_of_mem hm))
      · let xs := samples.map Value.irrational
        have hnd : xs.Nodup := w_nodup_map_inj Value.irrational.inj (sampleProperDecSet_nodup K bs)
        have hsub : ∀ x ∈ xs, x ∈ base_widerCandidates K pos neg := fun x hx => List.mem_append_left _ hx
        have hfilter : xs.filter (evalWiderPartition pos neg) = xs := List.filter_eq_self.mpr fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          obtain ⟨hb, hd, hi⟩ := sampleProperDecSet_sound K bs hr
          exact (evalWiderPartition_irrational_iff ⟨hd, hi⟩ hn hp).mpr hb
        have hle := w_filter_length_le_of_sub_eraseDups xs (base_widerCandidates K pos neg)
          (evalWiderPartition pos neg) hnd hsub
        rw [hfilter] at hle
        have hlen : xs.length = samples.length := List.length_map ..
        exact .inl (by omega)

def observationInterpretation : Interpretation datatypeMap where
  Object := Unit
  objectNonempty := inferInstance
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes t _ := t = thing
  objectProperties t _ _ := t = topObjectProperty
  dataProperties t _ _ := t = topDataProperty
  individuals _ := ()
  datatypes t y := t = literalDatatype ∨ ∃ v, valueSpace t v ∧ some v = y
  literalValue := decodeLiteral
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt _ := rfl
  nothingExt _ := by decide
  topObjectExt _ _ := rfl
  bottomObjectExt _ _ := by decide
  topDataExt _ _ := rfl
  bottomDataExt _ _ := by decide
  literalDatatypeExt _ := Or.inl rfl
  datatypeAgreement t ht _ := by
    have hn : t ≠ literalDatatype := fun h => datatypeMap.literal_not_builtin (h ▸ ht)
    simp [hn]; exact Iff.rfl


end Sabrina.OWL2.SROIQD.Termination.WiderData
