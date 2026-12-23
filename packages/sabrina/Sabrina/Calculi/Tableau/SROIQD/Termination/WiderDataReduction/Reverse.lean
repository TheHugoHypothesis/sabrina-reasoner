import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataAlgebra

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.RoleChains (findRank)

/-! ### 4. Encoding invariants and reverse direction (`p'.Sat → p.Sat`) -/

structure ValidEncoding (p : Problem) (enc : WiderEncoding) : Prop where
  hK : enc.K = p.widerWitnessCap
  hlits : enc.lits = p.allDataLiterals
  hatoms : enc.atoms = p.allDataAtoms
  hlitVals : enc.litVals = groupLitVals (enc.lits.filterMap decodeLiteral).eraseDups
  htable : (enc.cells, enc.totalSlots) =
    buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  hdprops : ∀ dp ∈ p.allDataProps, dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty
  hdec : ∀ l ∈ enc.lits, (decodeLiteral l).isSome = true
  hadm : widerAtomsAdmissible (.oneOf enc.lits :: enc.atoms) = true

theorem validEncoding_atoms_wider {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) : ∀ a ∈ enc.atoms, isWiderExactAtom a = true := by
  have hall := hv.hadm
  intro a ha
  exact List.all_eq_true.mp hall a (List.mem_cons_of_mem _ ha)

def slotVal_cell_lookup (enc : WiderEncoding) (n : Nat) :
    Option CellSpec :=
  enc.cells.find? fun cs => decide (cs.lo ≤ n ∧ n < cs.lo + cs.len)

def slotVal (enc : WiderEncoding) (n : Nat) : Value ⊕ Int :=
  if h : n < enc.litVals.length then
    Sum.inl enc.litVals[n]
  else
    match slotVal_cell_lookup enc n with
    | some cs =>
      match cs.values with
      | some ws =>
        if h' : n - cs.lo < ws.length then Sum.inl ws[n - cs.lo] else Sum.inr (Int.ofNat n)
      | none => Sum.inr (Int.ofNat n)
    | none => Sum.inr (-1 - Int.ofNat n)

/-- Values assigned to concrete slots in the finite data encoding. -/
def WiderEncoding.UsesValue (enc : WiderEncoding) (v : Value) : Prop :=
  v ∈ enc.litVals ∨ ∃ cs ∈ enc.cells, ∃ ws, cs.values = some ws ∧ v ∈ ws

/-- Realization of the concrete slots in a target datatype map. The common
injection preserves data value identity, including across the subjects of a key. -/
structure WiderEncoding.Target (enc : WiderEncoding) (dm : DatatypeMap) where
  value : Value → dm.Value
  injective : ∀ {v w}, value v = value w → v = w
  builtin : ∀ t, supportedDatatype t = true → dm.builtin t
  lexical : ∀ l v, decodeLiteral l = some v → dm.lexicalValue l = some (value v)
  evalAtom : ∀ a ∈ enc.atoms, ∀ v, enc.UsesValue v → ∀ i : Interpretation dm,
    evalWiderAtom a v = true ↔ dataHolds i (i.embedValue (value v)) a

def standardTarget {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) : enc.Target datatypeMap where
  value := id
  injective := fun h => h
  builtin := fun _ h => h
  lexical := fun _ _ h => h
  evalAtom a ha v _ i := evalWiderAtom_iff (validEncoding_atoms_wider hv a ha) i v

def WiderEncoding.Target.translate {enc : WiderEncoding} {dm : DatatypeMap}
    (target : enc.Target dm) : Value ⊕ Int → dm.Value ⊕ Int
  | .inl v => .inl (target.value v)
  | .inr n => .inr n

def targetSlot {enc : WiderEncoding} {dm : DatatypeMap}
    (target : enc.Target dm) (n : Nat) : dm.Value ⊕ Int :=
  target.translate (slotVal enc n)

def decodeInterp (i' : Interpretation datatypeMap) (enc : WiderEncoding)
    {dm : DatatypeMap} (target : enc.Target dm) : Interpretation dm where
  Object := i'.Object
  objectNonempty := i'.objectNonempty
  Data := dm.Value ⊕ Int
  dataNonempty := ⟨Sum.inr 0⟩
  embedValue := Sum.inl
  embedValue_injective := Sum.inl.inj
  classes := i'.classes
  objectProperties := i'.objectProperties
  dataProperties dp x y :=
    if dp = topDataProperty then True
    else if dp = bottomDataProperty then False
    else ∃ n : Nat, n < enc.totalSlots ∧ y = targetSlot target n ∧
      i'.dataProperties dp x (i'.embedValue (.integer (Int.ofNat n)))
  individuals := i'.individuals
  datatypes t y := t = literalDatatype ∨ ∃ v, dm.valueSpace t v ∧ Sum.inl v = y
  literalValue l := (dm.lexicalValue l).elim (Sum.inr 0) Sum.inl
  lexicalAgreement l v h := by rw [h]; rfl
  named := i'.named
  namedIndividual := i'.namedIndividual
  thingExt := i'.thingExt
  nothingExt := i'.nothingExt
  topObjectExt := i'.topObjectExt
  bottomObjectExt := i'.bottomObjectExt
  topDataExt _ _ := by simp
  bottomDataExt _ _ := by
    have h : bottomDataProperty ≠ topDataProperty := by decide
    simp [h]
  literalDatatypeExt _ := Or.inl rfl
  datatypeAgreement t ht y := by
    have hn : t ≠ literalDatatype := fun e => dm.literal_not_builtin (e ▸ ht)
    simp [hn]

end Sabrina.OWL2.SROIQD.Termination.WiderData
