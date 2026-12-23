import Sabrina.Semantics.Data.Datatypes.Extended

/-! Prefixes of a finite alphabet's word enumeration, used to count bounded
data values without exhausting the alphabet or enumerating all words. -/

namespace Sabrina.OWL2.SROIQD.Termination.BoundedWords

structure Alphabet (α : Type) where
  size : Nat
  positive : 0 < size
  decode : Nat → α
  encode : α → Nat
  encode_lt : ∀ a, encode a < size
  decode_encode : ∀ a, decode (encode a) = a
  encode_decode : ∀ i, i < size → encode (decode i) = i

def Alphabet.word {α} (a : Alphabet α) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, i => a.decode (i % a.size) :: a.word n (i / a.size)

def Alphabet.wordCode {α} (a : Alphabet α) : List α → Nat
  | [] => 0
  | x :: xs => a.encode x + a.size * a.wordCode xs

def sampleLength (k lo hi : Nat) : Nat :=
  min hi (max lo (k.log2 + 1))

def Alphabet.sample {α} (a : Alphabet α) (k lo hi : Nat) : List (List α) :=
  let n := sampleLength k lo hi
  if k ≤ a.size ^ n then (List.range k).map (a.word n)
  else (List.range' lo (hi + 1 - lo)).flatMap fun n =>
    (List.range (a.size ^ n)).map (a.word n)

def bytes : Alphabet UInt8 where
  size := 256
  positive := by decide
  decode := UInt8.ofNat
  encode := UInt8.toNat
  encode_lt := UInt8.toNat_lt
  decode_encode _ := UInt8.ofNat_toNat
  encode_decode i h := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

private def scalarIndex (c : Char) : Nat :=
  if c.toNat < 0xD800 then c.toNat else c.toNat - 0x800

private def scalarCodepoint (i : Nat) : Nat :=
  if i < 0xD800 then i else i + 0x800

private theorem scalarValid (c : Char) :
    c.toNat < 0xD800 ∨ 0xE000 ≤ c.toNat ∧ c.toNat < 0x110000 := by
  have h : UInt32.isValidChar c.val := c.valid
  unfold UInt32.isValidChar at h
  change (c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000) at h
  omega

def scalars : Alphabet Char where
  size := 0x10F800
  positive := by decide
  decode i := Char.ofNat (scalarCodepoint i)
  encode := scalarIndex
  encode_lt c := by
    have hc := scalarValid c
    unfold scalarIndex
    split <;> omega
  decode_encode c := by
    have hc := scalarValid c
    have h : scalarCodepoint (scalarIndex c) = c.toNat := by
      unfold scalarCodepoint scalarIndex
      split <;> (try split) <;> omega
    rw [h, Char.ofNat_toNat]
  encode_decode i hi := by
    have hv : Nat.isValidChar (scalarCodepoint i) := by
      change scalarCodepoint i < 0xD800 ∨
        0xDFFF < scalarCodepoint i ∧ scalarCodepoint i < 0x110000
      unfold scalarCodepoint
      split <;> omega
    have hnat : (Char.ofNat (scalarCodepoint i)).toNat = scalarCodepoint i := by
      simp only [Char.ofNat, hv, ↓reduceDIte, Char.toNat, Char.ofNatAux]
      exact UInt32.toNat_ofNatLT
    rw [scalarIndex, hnat]
    unfold scalarCodepoint
    split <;> (try split) <;> omega

end Sabrina.OWL2.SROIQD.Termination.BoundedWords
