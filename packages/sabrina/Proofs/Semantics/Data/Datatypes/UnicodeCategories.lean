import Sabrina.Semantics.Data.Datatypes.UnicodeCategories
import Proofs.Semantics.Data.Datatypes.XMLNames

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.UnicodeCategories`. -/

namespace Sabrina.OWL2.Datatypes.UnicodeCategories

open Sabrina.OWL2.Datatypes.XMLNames

/-- Every ASCII digit `'0'..'9'` is a Unicode decimal digit (`\d` / `\p{Nd}`). -/
theorem catNd_contains_ascii_digit {c : Char} (hlo : '0' ≤ c) (hhi : c ≤ '9') :
    inRanges catNd c.toNat = true := by
  rw [inRanges_iff]
  refine ⟨(0x30, 0x3A), by simp [catNd], ?_, ?_⟩
  · have h0 : '0'.toNat = 0x30 := rfl
    have hc : '0'.toNat ≤ c.toNat := by simpa [Char.le_def, UInt32.le_iff_toNat_le] using hlo
    omega
  · have h9 : '9'.toNat = 0x39 := rfl
    have hc : c.toNat ≤ '9'.toNat := by simpa [Char.le_def, UInt32.le_iff_toNat_le] using hhi
    omega

/-- Arabic-Indic digit zero (U+0660) is in `\p{Nd}` (`\d`). -/
theorem catNd_contains_arabic_indic_zero : inRanges catNd 0x0660 = true := by decide

/-- Devanagari digit zero (U+0966) is in `\p{Nd}` (`\d`). -/
theorem catNd_contains_devanagari_zero : inRanges catNd 0x0966 = true := by decide

/-- Fullwidth digit zero (U+FF10) is in `\p{Nd}` (`\d`). -/
theorem catNd_contains_fullwidth_zero : inRanges catNd 0xFF10 = true := by decide

/-- Mathematical bold digit zero (U+1D7CE) is in `\p{Nd}` (`\d`). -/
theorem catNd_contains_math_bold_zero : inRanges catNd 0x1D7CE = true := by decide

end Sabrina.OWL2.Datatypes.UnicodeCategories
