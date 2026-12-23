import Sabrina.Calculi.Tableau.SROIQD.Termination.BoundedWords
import Proofs.Semantics.Data.Datatypes.Extended

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.BoundedWords`. -/

namespace Sabrina.OWL2.SROIQD.Termination.BoundedWords

theorem Alphabet.word_length {α} (a : Alphabet α) (n i : Nat) : (a.word n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [Alphabet.word, ih]

private theorem Alphabet.wordCode_lt {α} (a : Alphabet α) (xs : List α) :
    a.wordCode xs < a.size ^ xs.length := by
  induction xs with
  | nil => simp [Alphabet.wordCode]
  | cons x xs ih =>
    simp only [Alphabet.wordCode, List.length_cons, Nat.pow_succ]
    have hmul := Nat.mul_le_mul_left a.size (show a.wordCode xs + 1 ≤ a.size ^ xs.length by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a.size (a.size ^ xs.length)] at hmul
    have hd := a.encode_lt x
    omega

private theorem Alphabet.word_wordCode {α} (a : Alphabet α) (xs : List α) :
    a.word xs.length (a.wordCode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Alphabet.word, Alphabet.wordCode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a.encode_lt x),
      Nat.add_mul_div_left _ _ a.positive, Nat.div_eq_of_lt (a.encode_lt x), a.decode_encode, ih]

private theorem Alphabet.wordCode_word {α} (a : Alphabet α) {n i : Nat} (hi : i < a.size ^ n) :
    a.wordCode (a.word n i) = i := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.pow_zero] at hi
    have : i = 0 := by omega
    simp [Alphabet.word, Alphabet.wordCode, this]
  | succ n ih =>
    have hquot : i / a.size < a.size ^ n := (Nat.div_lt_iff_lt_mul a.positive).mpr (by simpa [Nat.pow_succ] using hi)
    simp only [Alphabet.word, Alphabet.wordCode, a.encode_decode _ (Nat.mod_lt _ a.positive), ih hquot]
    exact Nat.mod_add_div ..

theorem Alphabet.word_injective {α} (a : Alphabet α) {n i j : Nat}
    (hi : i < a.size ^ n) (hj : j < a.size ^ n) (eq : a.word n i = a.word n j) : i = j :=
  (a.wordCode_word hi).symm.trans ((congrArg a.wordCode eq).trans (a.wordCode_word hj))

theorem sampleLength_bounds {k lo hi : Nat} (h : lo ≤ hi) :
    lo ≤ sampleLength k lo hi ∧ sampleLength k lo hi ≤ hi := by
  unfold sampleLength
  omega

private theorem sampleLength_eq_hi_of_small {α} (a : Alphabet α) (halpha : 2 ≤ a.size)
    {k lo hi : Nat} (h : ¬ k ≤ a.size ^ sampleLength k lo hi) :
    sampleLength k lo hi = hi := by
  by_cases hhi : hi ≤ max lo (k.log2 + 1)
  · exact Nat.min_eq_left hhi
  · rw [sampleLength, Nat.min_eq_right (by omega)] at h
    have h₁ := Nat.lt_log2_self (n := k)
    have h₂ := Nat.pow_le_pow_left halpha (k.log2 + 1)
    have h₃ := Nat.pow_le_pow_right a.positive (Nat.le_max_right lo (k.log2 + 1))
    omega

theorem Alphabet.large_mem {α} (a : Alphabet α) {k lo hi i : Nat}
    (h : k ≤ a.size ^ sampleLength k lo hi) (hi' : i < k) :
    a.word (sampleLength k lo hi) i ∈ a.sample k lo hi := by
  simp only [Alphabet.sample, h, ite_true]
  exact List.mem_map_of_mem (List.mem_range.mpr hi')

theorem Alphabet.small_mem {α} (a : Alphabet α) {k lo hi : Nat} {xs : List α}
    (h : ¬ k ≤ a.size ^ sampleLength k lo hi) (hlo : lo ≤ xs.length) (hhi : xs.length ≤ hi) :
    xs ∈ a.sample k lo hi := by
  simp only [Alphabet.sample, h, ite_false, List.mem_flatMap]
  exact ⟨xs.length, List.mem_range'.mpr ⟨xs.length - lo, by omega, by omega⟩,
    List.mem_map.mpr ⟨a.wordCode xs, List.mem_range.mpr (a.wordCode_lt xs), a.word_wordCode xs⟩⟩

/-- If the chosen length has too few words, the search uses the entire finite
interval and that interval has a small upper endpoint. -/
theorem Alphabet.small_length_bound {α} (a : Alphabet α) (halpha : 2 ≤ a.size)
    {k lo hi : Nat} (h : ¬ k ≤ a.size ^ sampleLength k lo hi) :
    a.size ^ hi < k := by
  rw [sampleLength_eq_hi_of_small a halpha h] at h
  omega

end Sabrina.OWL2.SROIQD.Termination.BoundedWords
