import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition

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

theorem buildWiderEncoding_valid {p : Problem} {enc : WiderEncoding}
    (h : buildWiderEncoding p = some enc) : ValidEncoding p enc := by
  unfold buildWiderEncoding at h
  dsimp only at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hcond
    exact ⟨rfl, rfl, rfl, rfl, rfl, hcond.1.1, hcond.1.2, hcond.2⟩
  · cases h

private theorem validEncoding_litVals_nodup {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) : enc.litVals.Nodup := by
  rw [hv.hlitVals]
  exact (groupLitVals_perm _).nodup_iff.mpr (nodup_eraseDups_list _)

theorem validEncoding_atoms_wider {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) : ∀ a ∈ enc.atoms, isWiderExactAtom a = true := by
  have hall := hv.hadm
  intro a ha
  exact List.all_eq_true.mp hall a (List.mem_cons_of_mem _ ha)

theorem validEncoding_dataRange_wider {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {d : DataRange} (hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms) :
    isWiderDataRange d = true := by
  induction d with
  | complement r ih => exact ih hd
  | intersection a b iha ihb =>
    simp only [isWiderDataRange, Bool.and_eq_true]
    exact ⟨iha fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_left _ hx)),
           ihb fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_right _ hx))⟩
  | union a b iha ihb =>
    simp only [isWiderDataRange, Bool.and_eq_true]
    exact ⟨iha fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_left _ hx)),
           ihb fun x hx => hd x (List.mem_eraseDups.mpr (List.mem_append_right _ hx))⟩
  | datatype _ | restriction _ _ | oneOf _ =>
    exact validEncoding_atoms_wider hv _ (hd _ (List.mem_singleton_self _))

theorem mem_litVals_iff {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) (v : Value) :
    v ∈ enc.litVals ↔ ∃ l ∈ enc.lits, decodeLiteral l = some v := by
  rw [hv.hlitVals, (groupLitVals_perm _).mem_iff, List.mem_eraseDups, List.mem_filterMap]

theorem decodeLiteral_mem_litVals {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {l : Literal} (hl : l ∈ enc.lits) :
    ∃ v ∈ enc.litVals, decodeLiteral l = some v := by
  obtain ⟨v, hdv⟩ := Option.isSome_iff_exists.mp (hv.hdec l hl)
  exact ⟨v, (mem_litVals_iff hv v).mpr ⟨l, hl, hdv⟩, hdv⟩

private def slotVal_cell_lookup (enc : WiderEncoding) (n : Nat) :
    Option CellSpec :=
  enc.cells.find? fun cs => decide (cs.lo ≤ n ∧ n < cs.lo + cs.len)

private def slotVal (enc : WiderEncoding) (n : Nat) : Value ⊕ Int :=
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

private theorem slotVal_lt_litVals (enc : WiderEncoding) {n : Nat} (hn : n < enc.litVals.length) :
    slotVal enc n = Sum.inl enc.litVals[n] := by
  simp [slotVal, hn]

private theorem slotVal_in_cell {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    {cs : CellSpec} (hcs : cs ∈ enc.cells) {n : Nat} (hlo : cs.lo ≤ n) (hhi : n < cs.lo + cs.len) :
    slotVal enc n =
      match cs.values with
      | some ws =>
        if h' : n - cs.lo < ws.length then Sum.inl ws[n - cs.lo] else Sum.inr (Int.ofNat n)
      | none => Sum.inr (Int.ofNat n) := by
  have hspec := buildCellTable_spec enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  have hcellsEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).1 = enc.cells :=
    congrArg Prod.fst hv.htable.symm
  have htotEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).2 = enc.totalSlots :=
    congrArg Prod.snd hv.htable.symm
  rw [hcellsEq, htotEq] at hspec
  obtain ⟨hmem, hdisj, _, _⟩ := hspec
  have hge : enc.litVals.length ≤ cs.lo := (hmem cs hcs).2.1
  have hnotlt : ¬ (n < enc.litVals.length) := by omega
  have hfind : slotVal_cell_lookup enc n = some cs := by
    unfold slotVal_cell_lookup
    cases hf : enc.cells.find? (fun c => decide (c.lo ≤ n ∧ n < c.lo + c.len)) with
    | none =>
      have := List.find?_eq_none.mp hf cs hcs
      simp [hlo, hhi] at this
    | some c' =>
      have hc'mem := List.mem_of_find?_eq_some hf
      have hc'p := List.find?_some hf
      simp only [decide_eq_true_eq] at hc'p
      have heq := hdisj c' hc'mem cs hcs n hc'p.1 hc'p.2 hlo hhi
      subst heq; rfl
  simp [slotVal, hnotlt, hfind]

private theorem slotVal_in_cell_some {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    {cs : CellSpec} (hcs : cs ∈ enc.cells) {ws : List Value} (hvs : cs.values = some ws)
    {n : Nat} (hlo : cs.lo ≤ n) (hhi : n < cs.lo + cs.len) :
    ∃ h' : n - cs.lo < ws.length, slotVal enc n = Sum.inl ws[n - cs.lo] := by
  have hspec := buildCellTable_spec enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  have hcellsEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).1 = enc.cells :=
    congrArg Prod.fst hv.htable.symm
  have htotEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).2 = enc.totalSlots :=
    congrArg Prod.snd hv.htable.symm
  rw [hcellsEq, htotEq] at hspec
  have hlen := (hspec.1 cs hcs).2.2.2.2
  rw [hvs] at hlen
  have h' : n - cs.lo < ws.length := by omega
  refine ⟨h', ?_⟩
  rw [slotVal_in_cell hv hcs hlo hhi, hvs]
  simp [h']

private theorem slotVal_in_cell_none {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    {cs : CellSpec} (hcs : cs ∈ enc.cells) (hvs : cs.values = none)
    {n : Nat} (hlo : cs.lo ≤ n) (hhi : n < cs.lo + cs.len) :
    slotVal enc n = Sum.inr (Int.ofNat n) := by
  rw [slotVal_in_cell hv hcs hlo hhi, hvs]

private theorem sampleWiderCell_not_mem_litVals {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {pos neg : List DataRange}
    {v : Value} (hmem : v ∈ sampleWiderCell enc.K pos (.oneOf enc.lits :: neg)) :
    v ∉ enc.litVals := by
  intro hlit
  obtain ⟨l, hl, hdl⟩ := (mem_litVals_iff hv v).mp hlit
  have hev := sampleWiderCell_eval hmem
  simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons,
    Bool.not_eq_true'] at hev
  have hne := hev.2.1
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (decodeLiteralsList_isSome (List.all_eq_true.mpr hv.hdec))
  have hvMem : v ∈ vs := by
    have haux : ∀ (ls : List Literal) (ws : List Value),
        decodeLiteralsList ls = some ws → ∀ l' ∈ ls, ∀ v', decodeLiteral l' = some v' → v' ∈ ws := by
      intro ls
      induction ls with
      | nil => intro ws _ l' hl'; cases hl'
      | cons hd tl ih =>
        intro ws hdw l' hl' v' hdv'
        simp only [decodeLiteralsList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdw
        obtain ⟨vh, hdh, vt, hdt, rfl⟩ := hdw
        rcases List.mem_cons.mp hl' with rfl | htl
        · rw [hdh] at hdv'; cases hdv'; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih vt hdt l' htl v' hdv')
    exact haux enc.lits vs hvs l hl v hdl
  simp [evalWiderAtom, hvs, hvMem] at hne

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

private def WiderEncoding.Target.translate {enc : WiderEncoding} {dm : DatatypeMap}
    (target : enc.Target dm) : Value ⊕ Int → dm.Value ⊕ Int
  | .inl v => .inl (target.value v)
  | .inr n => .inr n

private theorem WiderEncoding.Target.translate_inj {enc : WiderEncoding} {dm : DatatypeMap}
    (target : enc.Target dm) {a b : Value ⊕ Int} (he : target.translate a = target.translate b) :
    a = b := by
  cases a <;> cases b <;> simp [WiderEncoding.Target.translate] at he ⊢ <;> try assumption
  exact target.injective he

private def targetSlot {enc : WiderEncoding} {dm : DatatypeMap}
    (target : enc.Target dm) (n : Nat) : dm.Value ⊕ Int :=
  target.translate (slotVal enc n)

private theorem targetSlot_standard {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) (n : Nat) : targetSlot (standardTarget hv) n = slotVal enc n := by
  unfold targetSlot
  cases slotVal enc n <;> rfl

private theorem targetSlot_lit {enc : WiderEncoding} {dm : DatatypeMap}
    (target : enc.Target dm) {n : Nat} (hn : n < enc.litVals.length) :
    targetSlot target n = .inl (target.value enc.litVals[n]) := by
  rw [targetSlot, slotVal_lt_litVals enc hn]
  rfl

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

private theorem slotVal_cell_partitionHolds {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) (i' : Interpretation datatypeMap)
    {dm : DatatypeMap} (target : enc.Target dm)
    {cs : CellSpec} (hcs : cs ∈ enc.cells) {n : Nat} (hlo : cs.lo ≤ n) (hhi : n < cs.lo + cs.len) :
    dataHolds (decodeInterp i' enc target) (targetSlot target n) (partitionRange cs.pos cs.neg) := by
  have hspec := buildCellTable_spec enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  have hcellsEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).1 = enc.cells :=
    congrArg Prod.fst hv.htable.symm
  have htotEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).2 = enc.totalSlots :=
    congrArg Prod.snd hv.htable.symm
  rw [hcellsEq, htotEq] at hspec
  obtain ⟨hpart, _, _, hnegF, hvalSpec⟩ := hspec.1 cs hcs
  obtain ⟨hpSub, hnSub, _, _⟩ := prunedWiderPartitions_mem_sub hpart
  cases hvs : cs.values with
  | some ws =>
    rw [hvs] at hvalSpec
    obtain ⟨_, hwsEq, _⟩ := hvalSpec
    obtain ⟨hidx, hsv⟩ := slotVal_in_cell_some hv hcs hvs hlo hhi
    rw [targetSlot, hsv]
    have hmem : ws[n - cs.lo] ∈ sampleWiderCell enc.K cs.pos (.oneOf enc.lits :: cs.neg) :=
      hwsEq ▸ List.getElem_mem hidx
    have hUsed : enc.UsesValue ws[n - cs.lo] :=
      .inr ⟨cs, hcs, ws, hvs, List.getElem_mem hidx⟩
    have heval := sampleWiderCell_eval hmem
    simp only [evalWiderPartition, Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons,
      Bool.not_eq_true', Bool.eq_false_iff] at heval
    change dataHolds (decodeInterp i' enc target)
      ((decodeInterp i' enc target).embedValue (target.value ws[n - cs.lo])) _
    rw [dataHolds_partitionRange_iff]
    exact ⟨fun a ha => (target.evalAtom a (hpSub a ha) _ hUsed _).mp (heval.1 a ha),
      fun a ha h => heval.2.2 a ha ((target.evalAtom a (hnSub a ha) _ hUsed _).mpr h)⟩
  | none =>
    rw [hvs] at hvalSpec
    obtain ⟨hposLit, _⟩ := hvalSpec
    rw [targetSlot, slotVal_in_cell_none hv hcs hvs hlo hhi]
    refine (dataHolds_partitionRange_iff (decodeInterp i' enc target) (Sum.inr (Int.ofNat n))
      cs.pos cs.neg).mpr ⟨fun a ha => ?_, fun a ha hholds => ?_⟩
    · have heq := beq_iff_eq.mp (List.all_eq_true.mp hposLit a ha)
      subst heq
      exact (decodeInterp i' enc target).literalDatatypeExt _
    · have hne : a ≠ .datatype literalDatatype := by
        intro rfl
        have := List.contains_iff_mem.mpr ha
        rw [hnegF] at this; cases this
      have hAtom := validEncoding_atoms_wider hv a (hnSub a ha)
      cases a with
      | datatype t =>
        have hs := target.builtin t (widerDatatype_supported hAtom
          (fun h => hne (congrArg DataRange.datatype h)))
        obtain ⟨v, _, he⟩ := ((decodeInterp i' enc target).datatypeAgreement t hs _).mp hholds
        cases he
      | restriction t fs =>
        have hs := target.builtin t (widerRestriction_supported hAtom).1
        obtain ⟨v, _, he⟩ := ((decodeInterp i' enc target).datatypeAgreement t hs _).mp hholds.1
        cases he
      | oneOf ls =>
        obtain ⟨l, hl, he⟩ := hholds
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (widerOneOf_decoded hAtom) l hl)
        rw [(decodeInterp i' enc target).lexicalAgreement l (target.value v) (target.lexical l v hv)] at he
        cases he
      | _ => cases hAtom

private theorem slotVal_inj {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    (i' : Interpretation datatypeMap) {n₁ n₂ : Nat}
    (h1 : n₁ < enc.totalSlots) (h2 : n₂ < enc.totalSlots)
    (heq : slotVal enc n₁ = slotVal enc n₂) : n₁ = n₂ := by
  have hspec := buildCellTable_spec enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  have hcellsEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).1 = enc.cells :=
    congrArg Prod.fst hv.htable.symm
  have htotEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).2 = enc.totalSlots :=
    congrArg Prod.snd hv.htable.symm
  rw [hcellsEq, htotEq] at hspec
  obtain ⟨hmem, hdisj, hcov, _⟩ := hspec
  by_cases hl1 : n₁ < enc.litVals.length <;> by_cases hl2 : n₂ < enc.litVals.length
  · rw [slotVal_lt_litVals enc hl1, slotVal_lt_litVals enc hl2] at heq
    have hvEq := Sum.inl.inj heq
    have hidx1 := idxOfList_getElem (validEncoding_litVals_nodup hv) hl1
    have hidx2 := idxOfList_getElem (validEncoding_litVals_nodup hv) hl2
    rw [← hidx1, ← hidx2, hvEq]
  · obtain ⟨c2, hc2, h2l, h2h⟩ := hcov n₂ (by omega) h2
    have hpart2 := (hmem c2 hc2).1
    have hval2 := (hmem c2 hc2).2.2.2.2
    rw [slotVal_lt_litVals enc hl1] at heq
    cases hvs2 : c2.values with
    | none => rw [slotVal_in_cell_none hv hc2 hvs2 h2l h2h] at heq; cases heq
    | some ws2 =>
      rw [hvs2] at hval2
      obtain ⟨hidx2, hsv2⟩ := slotVal_in_cell_some hv hc2 hvs2 h2l h2h
      rw [hsv2] at heq
      have hvEq := Sum.inl.inj heq
      have hmemWs : ws2[n₂ - c2.lo] ∈ sampleWiderCell enc.K c2.pos (.oneOf enc.lits :: c2.neg) := by
        rw [← hval2.2.1]; exact List.getElem_mem hidx2
      have hnot := sampleWiderCell_not_mem_litVals hv hmemWs
      exact (hnot (hvEq ▸ List.getElem_mem hl1)).elim
  · obtain ⟨c1, hc1, h1l, h1h⟩ := hcov n₁ (by omega) h1
    have hpart1 := (hmem c1 hc1).1
    have hval1 := (hmem c1 hc1).2.2.2.2
    rw [slotVal_lt_litVals enc hl2] at heq
    cases hvs1 : c1.values with
    | none => rw [slotVal_in_cell_none hv hc1 hvs1 h1l h1h] at heq; cases heq
    | some ws1 =>
      rw [hvs1] at hval1
      obtain ⟨hidx1, hsv1⟩ := slotVal_in_cell_some hv hc1 hvs1 h1l h1h
      rw [hsv1] at heq
      have hvEq := Sum.inl.inj heq
      have hmemWs : ws1[n₁ - c1.lo] ∈ sampleWiderCell enc.K c1.pos (.oneOf enc.lits :: c1.neg) := by
        rw [← hval1.2.1]; exact List.getElem_mem hidx1
      have hnot := sampleWiderCell_not_mem_litVals hv hmemWs
      exact (hnot (hvEq.symm ▸ List.getElem_mem hl2)).elim
  · obtain ⟨c1, hc1, h1l, h1h⟩ := hcov n₁ (by omega) h1
    obtain ⟨c2, hc2, h2l, h2h⟩ := hcov n₂ (by omega) h2
    have hpart1 := (hmem c1 hc1).1
    have hpart2 := (hmem c2 hc2).1
    have hval1 := (hmem c1 hc1).2.2.2.2
    have hval2 := (hmem c2 hc2).2.2.2.2
    cases hvs1 : c1.values with
    | none =>
      rw [slotVal_in_cell_none hv hc1 hvs1 h1l h1h] at heq
      cases hvs2 : c2.values with
      | none =>
        rw [slotVal_in_cell_none hv hc2 hvs2 h2l h2h] at heq
        exact Int.ofNat.inj (Sum.inr.inj heq)
      | some ws2 =>
        obtain ⟨_, hsv2⟩ := slotVal_in_cell_some hv hc2 hvs2 h2l h2h
        rw [hsv2] at heq; cases heq
    | some ws1 =>
      obtain ⟨hidx1, hsv1⟩ := slotVal_in_cell_some hv hc1 hvs1 h1l h1h
      cases hvs2 : c2.values with
      | none =>
        rw [hsv1, slotVal_in_cell_none hv hc2 hvs2 h2l h2h] at heq; cases heq
      | some ws2 =>
        obtain ⟨hidx2, hsv2⟩ := slotVal_in_cell_some hv hc2 hvs2 h2l h2h
        have hp1 := slotVal_cell_partitionHolds hv i' (standardTarget hv) hc1 h1l h1h
        have hp2 := slotVal_cell_partitionHolds hv i' (standardTarget hv) hc2 h2l h2h
        rw [targetSlot_standard] at hp1 hp2
        rw [heq] at hp1
        have hpeq := prunedWiderPartitions_unique hpart1 hpart2 hp1 hp2
        obtain ⟨hpEq, hnEq⟩ := Prod.mk.inj hpeq
        have hcEq : c1 = c2 := by
          have hndParts : (prunedWiderPartitions enc.atoms).Nodup := by
            apply prunedWiderPartitions_nodup
            rw [hv.hatoms]; exact nodup_eraseDups_list _
          have haux : ∀ (off : Nat) (ps : List (List DataRange × List DataRange)),
              ps.Nodup → ∀ a ∈ (buildCellTable enc.K enc.lits off ps).1,
              ∀ b ∈ (buildCellTable enc.K enc.lits off ps).1,
              a.pos = b.pos → a.neg = b.neg → a = b := by
            intro off ps hnd
            induction ps generalizing off with
            | nil => intro a ha; cases ha
            | cons pq rest ih =>
              rcases pq with ⟨pp, nn⟩
              obtain ⟨hnpq, hnd'⟩ := List.nodup_cons.mp hnd
              unfold buildCellTable
              split
              · exact ih off hnd'
              · split
                · intro a ha b hb hap han
                  rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                  · rfl
                  · have hmb := (buildCellTable_spec enc.K enc.lits (off + enc.K) rest).1 b hb'
                    dsimp only at hap han; rw [hap, han] at hnpq; exact (hnpq hmb.1).elim
                  · have hma := (buildCellTable_spec enc.K enc.lits (off + enc.K) rest).1 a ha'
                    dsimp only at hap han; rw [← hap, ← han] at hnpq; exact (hnpq hma.1).elim
                  · exact ih (off + enc.K) hnd' a ha' b hb' hap han
                · intro a ha b hb hap han
                  let ws := sampleWiderCell enc.K pp (.oneOf enc.lits :: nn)
                  rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                  · rfl
                  · have hmb := (buildCellTable_spec enc.K enc.lits (off + ws.length) rest).1 b hb'
                    dsimp only at hap han; rw [hap, han] at hnpq; exact (hnpq hmb.1).elim
                  · have hma := (buildCellTable_spec enc.K enc.lits (off + ws.length) rest).1 a ha'
                    dsimp only at hap han; rw [← hap, ← han] at hnpq; exact (hnpq hma.1).elim
                  · exact ih (off + ws.length) hnd' a ha' b hb' hap han
          have := haux enc.litVals.length (prunedWiderPartitions enc.atoms) hndParts
          rw [hcellsEq] at this
          exact this c1 hc1 c2 hc2 hpEq hnEq
        subst hcEq
        rw [hvs1] at hvs2; cases hvs2
        rw [hsv1, hsv2] at heq
        have hvEq := Sum.inl.inj heq
        rw [hvs1] at hval1
        have hndWs : ws1.Nodup := hval1.2.1 ▸ sampleWiderCell_nodup ..
        have hi1 := idxOfList_getElem hndWs hidx1
        have hi2 := idxOfList_getElem hndWs hidx2
        have hsubEq : n₁ - c1.lo = n₂ - c1.lo := by rw [← hi1, ← hi2, hvEq]
        omega

private theorem targetSlot_inj {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    (i' : Interpretation datatypeMap) {dm : DatatypeMap} (target : enc.Target dm)
    {a b : Nat} (ha : a < enc.totalSlots) (hb : b < enc.totalSlots)
    (he : targetSlot target a = targetSlot target b) : a = b :=
  slotVal_inj hv i' ha hb (target.translate_inj he)

private theorem dataHolds_encodeDataRange_slot_iff {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) (i' : Interpretation datatypeMap)
    {dm : DatatypeMap} (target : enc.Target dm)
    {d : DataRange} (hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms)
    {n : Nat} (hn : n < enc.totalSlots) :
    dataHolds i' (i'.embedValue (.integer (Int.ofNat n))) (enc.encodeDataRange d) ↔
      dataHolds (decodeInterp i' enc target) (targetSlot target n) d := by
  have hspec := buildCellTable_spec enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  have hcellsEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).1 = enc.cells :=
    congrArg Prod.fst hv.htable.symm
  have htotEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).2 = enc.totalSlots :=
    congrArg Prod.snd hv.htable.symm
  rw [hcellsEq, htotEq] at hspec
  obtain ⟨hmem, hdisj, hcov, _⟩ := hspec
  rw [WiderEncoding.encodeDataRange, dataHolds_intIntervalsDR_compact_iff, dataHolds_intIntervalsDR_iff]
  have hnEq : ∀ m : Nat, i'.embedValue (.integer (Int.ofNat n)) = i'.embedValue (.integer (Int.ofNat m)) ↔ n = m := by
    intro m
    constructor
    · intro h
      have h1 := congrArg Rat.num (Value.number.inj (i'.embedValue_injective h))
      simp at h1; omega
    · rintro rfl; rfl
  simp only [hnEq, WiderEncoding.encodeIntervals, List.mem_append,
    List.mem_filterMap, List.mem_range]
  by_cases hlt : n < enc.litVals.length
  · rw [targetSlot_lit target hlt]
    change _ ↔ dataHolds (decodeInterp i' enc target)
      ((decodeInterp i' enc target).embedValue (target.value enc.litVals[n])) d
    rw [← evalWiderDataRange_of_atoms _ _ _ d
      (fun a ha => target.evalAtom a (hd a ha) _ (.inl (List.getElem_mem hlt)) _)]
    constructor
    · rintro ⟨iv, ⟨idx, hidx, hfilt⟩ | ⟨cs, hcs, hfilt⟩, m, hlo, hhi, rfl⟩
      · simp only [hidx, ↓reduceDIte] at hfilt
        split at hfilt
        · rename_i hev
          cases hfilt
          have hne : idx = n := by omega
          subst hne; exact hev
        · cases hfilt
      · split at hfilt
        · cases hfilt
          have := (hmem cs hcs).2.1; omega
        · cases hfilt
    · intro hev
      refine ⟨(n, n), .inl ⟨n, hlt, ?_⟩, n, Nat.le_refl _, Nat.le_refl _, rfl⟩
      simp [hlt, hev]
  · obtain ⟨cs, hcs, hlo, hhi⟩ := hcov n (by omega) hn
    have hpart := (hmem cs hcs).1
    have hcellHolds := slotVal_cell_partitionHolds hv i' target hcs hlo hhi
    rw [← evalOnPartition_iff_pruned hpart hcellHolds hd]
    constructor
    · rintro ⟨iv, ⟨idx, hidx, hfilt⟩ | ⟨cs', hcs', hfilt⟩, m, hil, hih, rfl⟩
      · simp only [hidx, ↓reduceDIte] at hfilt
        split at hfilt
        · cases hfilt; omega
        · cases hfilt
      · split at hfilt
        · rename_i hcond
          cases hfilt
          obtain ⟨hpos, hev⟩ := Bool.and_eq_true_iff.mp hcond
          have hpos' : 0 < cs'.len := decide_eq_true_eq.mp hpos
          have heq := hdisj cs hcs cs' hcs' n hlo hhi hil (by omega)
          subst heq; exact hev
        · cases hfilt
    · intro hev
      refine ⟨(cs.lo, cs.lo + cs.len - 1), .inr ⟨cs, hcs, ?_⟩, n, hlo, by omega, rfl⟩
      have hpos : 0 < cs.len := by omega
      simp [hpos, hev]

private theorem dataProp_decode_iff {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc) {dm : DatatypeMap} (target : enc.Target dm)
    {i' : Interpretation datatypeMap} (hm' : (enc.encodeProblem p).Models i')
    {dp : IRI} (hdp : dp ∈ p.allDataProps) (x : i'.Object) (z : i'.Data) :
    i'.dataProperties dp x z ↔
      ∃ n : Nat, n < enc.totalSlots ∧ z = i'.embedValue (.integer (Int.ofNat n)) ∧
        (decodeInterp i' enc target).dataProperties dp x (targetSlot target n) := by
  have ⟨hnt, hnb⟩ := hv.hdprops dp hdp
  constructor
  · intro hrel
    have hdomMem : (dp, allSlotsDR enc.totalSlots) ∈ (enc.encodeProblem p).dataRanges :=
      List.mem_append_right _ (List.mem_map_of_mem hdp)
    have hdom := hm'.dataRanges _ hdomMem x z hrel
    obtain ⟨n, hn, rfl⟩ := (dataHolds_allSlotsDR_iff i' z enc.totalSlots).mp hdom
    refine ⟨n, hn, rfl, ?_⟩
    simp only [decodeInterp, hnt, hnb, ↓reduceIte]
    exact ⟨n, hn, rfl, hrel⟩
  · rintro ⟨n, hn, rfl, hrel⟩
    simp only [decodeInterp, hnt, hnb, ↓reduceIte] at hrel
    obtain ⟨n', hn', hsv, hrel'⟩ := hrel
    have heq := targetSlot_inj hv i' target hn hn' hsv
    subst heq; exact hrel'

theorem w_atLeast_congr {α : Type} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (n : Nat) :
    AtLeast n P ↔ AtLeast n Q :=
  ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun x hx => (h x).mp (hp x hx)⟩,
   fun ⟨xs, hl, hn, hq⟩ => ⟨xs, hl, hn, fun x hx => (h x).mpr (hq x hx)⟩⟩

private theorem atLeast_bijection {α β : Type} {P : α → Prop} {Q : β → Prop}
    (f : α → β) (hf : ∀ a, P a → Q (f a))
    (hinj : ∀ a₁ a₂, P a₁ → P a₂ → f a₁ = f a₂ → a₁ = a₂)
    (hsurj : ∀ b, Q b → ∃ a, P a ∧ f a = b) (n : Nat) :
    AtLeast n P ↔ AtLeast n Q := by
  constructor
  · rintro ⟨xs, hlen, hnd, hp⟩
    refine ⟨xs.map f, by simp [hlen], ?_, fun b hb => ?_⟩
    · clear hlen
      induction xs with
      | nil => exact List.nodup_nil
      | cons a rest ih =>
        obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hnd' fun y hy => hp y (List.mem_cons_of_mem _ hy)⟩
        intro hm
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
        have heq := hinj y a (hp y (List.mem_cons_of_mem _ hy)) (hp a (List.mem_cons_self ..)) hfy
        exact hna (heq ▸ hy)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hf a (hp a ha)
  · rintro ⟨ys, hlen, hnd, hq⟩
    have haux : ∀ (l : List β), l.Nodup → (∀ b ∈ l, Q b) →
        ∃ xs : List α, xs.length = l.length ∧ xs.Nodup ∧ (∀ a ∈ xs, P a) ∧ xs.map f = l := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨[], rfl, List.nodup_nil, by simp, rfl⟩
      | cons b rest ih =>
        intro hndl hql
        obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hndl
        obtain ⟨a, hpa, hfa⟩ := hsurj b (hql b (List.mem_cons_self ..))
        obtain ⟨xs, hxl, hxnd, hxP, hxmap⟩ := ih hnd' fun y hy => hql y (List.mem_cons_of_mem _ hy)
        refine ⟨a :: xs, by simp [hxl], List.nodup_cons.mpr ⟨?_, hxnd⟩, ?_, by simp [hfa, hxmap]⟩
        · intro ha
          have hbm : b ∈ xs.map f := hfa ▸ List.mem_map_of_mem ha
          rw [hxmap] at hbm; exact hnb hbm
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hr
          · exact hpa
          · exact hxP x hr
    obtain ⟨xs, hxl, hxnd, hxP, _⟩ := haux ys hnd hq
    exact ⟨xs, hxl.trans hlen, hxnd, hxP⟩

private theorem holds_decodeInterp_iff {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {dm : DatatypeMap} (target : enc.Target dm)
    {i' : Interpretation datatypeMap}
    (hm' : (enc.encodeProblem p).Models i')
    {c : Concept}
    (hdpSub : ∀ dp ∈ c.dataPropsOf, dp ∈ p.allDataProps)
    (hlitSub : ∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits)
    (hdrSub : ∀ d ∈ c.dataRangesOf, ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms)
    (x : i'.Object) :
    holds i' x (enc.encodeConcept c) ↔ holds (decodeInterp i' enc target) x c := by
  induction c generalizing x with
  | top | bottom => rfl
  | lit _ b => cases b <;> rfl
  | nom _ b => cases b <;> rfl
  | self r b => rcases r with ⟨_, _ | _⟩ <;> cases b <;> rfl
  | conj a b iha ihb =>
    exact and_congr
      (iha (fun dp h => hdpSub dp (List.mem_append_left _ h))
           (fun l h => hlitSub l (List.mem_append_left _ h))
           (fun d h => hdrSub d (List.mem_append_left _ h)) x)
      (ihb (fun dp h => hdpSub dp (List.mem_append_right _ h))
           (fun l h => hlitSub l (List.mem_append_right _ h))
           (fun d h => hdrSub d (List.mem_append_right _ h)) x)
  | disj a b iha ihb =>
    exact or_congr
      (iha (fun dp h => hdpSub dp (List.mem_append_left _ h))
           (fun l h => hlitSub l (List.mem_append_left _ h))
           (fun d h => hdrSub d (List.mem_append_left _ h)) x)
      (ihb (fun dp h => hdpSub dp (List.mem_append_right _ h))
           (fun l h => hlitSub l (List.mem_append_right _ h))
           (fun d h => hdrSub d (List.mem_append_right _ h)) x)
  | some r c ih =>
    exact exists_congr fun y => and_congr Iff.rfl (ih hdpSub hlitSub hdrSub y)
  | all r c ih =>
    exact forall_congr' fun y => imp_congr Iff.rfl (ih hdpSub hlitSub hdrSub y)
  | min n r c ih =>
    exact w_atLeast_congr (fun y => and_congr Iff.rfl (ih hdpSub hlitSub hdrSub y)) n
  | max n r c ih =>
    exact not_congr (w_atLeast_congr (fun y => and_congr Iff.rfl (ih hdpSub hlitSub hdrSub y)) (n + 1))
  | dataSome dp d =>
    have hdp : dp ∈ p.allDataProps := hdpSub dp (List.mem_singleton_self _)
    have hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms := hdrSub d (List.mem_singleton_self _)
    have ⟨hnt, hnb⟩ := hv.hdprops dp hdp
    simp only [WiderEncoding.encodeConcept, holds]
    constructor
    · rintro ⟨z, hz, hdz⟩
      obtain ⟨n, hn, rfl, hrel⟩ := (dataProp_decode_iff hv target hm' hdp x z).mp hz
      exact ⟨targetSlot target n, hrel, (dataHolds_encodeDataRange_slot_iff hv i' target hd hn).mp hdz⟩
    · rintro ⟨y, hy, hdy⟩
      simp only [decodeInterp, hnt, hnb, ↓reduceIte] at hy
      obtain ⟨n, hn, rfl, hrel⟩ := hy
      exact ⟨i'.embedValue (.integer (Int.ofNat n)), hrel,
        (dataHolds_encodeDataRange_slot_iff hv i' target hd hn).mpr hdy⟩
  | dataAll dp d =>
    have hdp : dp ∈ p.allDataProps := hdpSub dp (List.mem_singleton_self _)
    have hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms := hdrSub d (List.mem_singleton_self _)
    have ⟨hnt, hnb⟩ := hv.hdprops dp hdp
    simp only [WiderEncoding.encodeConcept, holds]
    constructor
    · intro hall y hy
      simp only [decodeInterp, hnt, hnb, ↓reduceIte] at hy
      obtain ⟨n, hn, rfl, hrel⟩ := hy
      exact (dataHolds_encodeDataRange_slot_iff hv i' target hd hn).mp (hall _ hrel)
    · intro hall z hz
      obtain ⟨n, hn, rfl, hrel⟩ := (dataProp_decode_iff hv target hm' hdp x z).mp hz
      exact (dataHolds_encodeDataRange_slot_iff hv i' target hd hn).mpr (hall _ hrel)
  | dataValue dp l b =>
    have hdp : dp ∈ p.allDataProps := hdpSub dp (List.mem_singleton_self _)
    have hl : l ∈ enc.lits := hlitSub l (List.mem_singleton_self _)
    obtain ⟨v, hvMem, hdl⟩ := decodeLiteral_mem_litVals hv hl
    have hidxLt : idxOfList enc.litVals v < enc.litVals.length := idxOfList_lt hvMem
    have htotGe : enc.litVals.length ≤ enc.totalSlots := by
      have := buildCellTable_total_ge enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
      rw [congrArg Prod.snd hv.htable.symm] at this; exact this
    have hidxTot : idxOfList enc.litVals v < enc.totalSlots := by omega
    have hlit' : i'.literalValue (enc.encodeLiteral l) =
        i'.embedValue (.integer (Int.ofNat (idxOfList enc.litVals v))) := by
      simp only [WiderEncoding.encodeLiteral, hdl]
      exact i'.lexicalAgreement _ _ (decodeLiteral_natLit _)
    have hlitOrig : (decodeInterp i' enc target).literalValue l = targetSlot target (idxOfList enc.litVals v) := by
      simp only [decodeInterp, target.lexical _ _ hdl, Option.elim_some, targetSlot_lit target hidxLt, getElem_idxOfList hvMem]
    have hiff : i'.dataProperties dp x (i'.literalValue (enc.encodeLiteral l)) ↔
        (decodeInterp i' enc target).dataProperties dp x ((decodeInterp i' enc target).literalValue l) := by
      rw [hlit', hlitOrig]
      constructor
      · intro hrel
        obtain ⟨n, hn, heq, hdec⟩ := (dataProp_decode_iff hv target hm' hdp x _).mp hrel
        have hne : idxOfList enc.litVals v = n := by
          have := congrArg Rat.num (Value.number.inj (i'.embedValue_injective heq))
          simp at this; omega
        subst hne; exact hdec
      · intro hdec
        exact (dataProp_decode_iff hv target hm' hdp x _).mpr ⟨_, hidxTot, rfl, hdec⟩
    cases b <;> simp only [WiderEncoding.encodeConcept, holds, hiff]
  | dataMin n dp d =>
    have hdp : dp ∈ p.allDataProps := hdpSub dp (List.mem_singleton_self _)
    have hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms := hdrSub d (List.mem_singleton_self _)
    have ⟨hnt, hnb⟩ := hv.hdprops dp hdp
    simp only [WiderEncoding.encodeConcept, holds]
    refine (atLeast_bijection (f := fun (m : Nat) => i'.embedValue (.integer (Int.ofNat m)))
      (P := fun m => m < enc.totalSlots ∧ i'.dataProperties dp x (i'.embedValue (.integer (Int.ofNat m))) ∧
        dataHolds i' (i'.embedValue (.integer (Int.ofNat m))) (enc.encodeDataRange d))
      (fun _ h => ⟨h.2.1, h.2.2⟩)
      (fun m₁ m₂ _ _ heq => by
        have := congrArg Rat.num (Value.number.inj (i'.embedValue_injective heq))
        simp at this; omega)
      (fun z ⟨hz, hdz⟩ => by
        obtain ⟨m, hm, rfl, _⟩ := (dataProp_decode_iff hv target hm' hdp x z).mp hz
        exact ⟨m, ⟨hm, hz, hdz⟩, rfl⟩) n).symm.trans ?_
    refine atLeast_bijection (f := targetSlot target)
      (fun m ⟨hm, hrel, hdz⟩ =>
        ⟨(dataProp_decode_iff hv target hm' hdp x _).mp hrel |>.choose_spec.2.2 |> fun _ => by
          simp only [decodeInterp, hnt, hnb, ↓reduceIte]; exact ⟨m, hm, rfl, hrel⟩,
         (dataHolds_encodeDataRange_slot_iff hv i' target hd hm).mp hdz⟩)
      (fun m₁ m₂ h1 h2 heq => targetSlot_inj hv i' target h1.1 h2.1 heq)
      (fun y ⟨hy, hdy⟩ => by
        simp only [decodeInterp, hnt, hnb, ↓reduceIte] at hy
        obtain ⟨m, hm, rfl, hrel⟩ := hy
        exact ⟨m, ⟨hm, hrel, (dataHolds_encodeDataRange_slot_iff hv i' target hd hm).mpr hdy⟩, rfl⟩) n
  | dataMax n dp d =>
    have hdp : dp ∈ p.allDataProps := hdpSub dp (List.mem_singleton_self _)
    have hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms := hdrSub d (List.mem_singleton_self _)
    have ⟨hnt, hnb⟩ := hv.hdprops dp hdp
    simp only [WiderEncoding.encodeConcept, holds]
    apply not_congr
    refine (atLeast_bijection (f := fun (m : Nat) => i'.embedValue (.integer (Int.ofNat m)))
      (P := fun m => m < enc.totalSlots ∧ i'.dataProperties dp x (i'.embedValue (.integer (Int.ofNat m))) ∧
        dataHolds i' (i'.embedValue (.integer (Int.ofNat m))) (enc.encodeDataRange d))
      (fun _ h => ⟨h.2.1, h.2.2⟩)
      (fun m₁ m₂ _ _ heq => by
        have := congrArg Rat.num (Value.number.inj (i'.embedValue_injective heq))
        simp at this; omega)
      (fun z ⟨hz, hdz⟩ => by
        obtain ⟨m, hm, rfl, _⟩ := (dataProp_decode_iff hv target hm' hdp x z).mp hz
        exact ⟨m, ⟨hm, hz, hdz⟩, rfl⟩) (n + 1)).symm.trans ?_
    refine atLeast_bijection (f := targetSlot target)
      (fun m ⟨hm, hrel, hdz⟩ =>
        ⟨by simp only [decodeInterp, hnt, hnb, ↓reduceIte]; exact ⟨m, hm, rfl, hrel⟩,
         (dataHolds_encodeDataRange_slot_iff hv i' target hd hm).mp hdz⟩)
      (fun m₁ m₂ h1 h2 heq => targetSlot_inj hv i' target h1.1 h2.1 heq)
      (fun y ⟨hy, hdy⟩ => by
        simp only [decodeInterp, hnt, hnb, ↓reduceIte] at hy
        obtain ⟨m, hm, rfl, hrel⟩ := hy
        exact ⟨m, ⟨hm, hrel, (dataHolds_encodeDataRange_slot_iff hv i' target hd hm).mpr hdy⟩, rfl⟩) (n + 1)

theorem mem_allConcepts_subs {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    {c : Concept} (hc : c ∈ p.allConcepts) :
    (∀ dp ∈ c.dataPropsOf, dp ∈ p.allDataProps) ∧
    (∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits) ∧
    (∀ d ∈ c.dataRangesOf, ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms) := by
  refine ⟨fun dp hdp => ?_, fun l hl => ?_, fun d hd a ha => ?_⟩
  · simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    left; left; left; left; left; left; left; exact ⟨c, hc, hdp⟩
  · rw [hv.hlits]
    simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    left; left; exact ⟨c, hc, hl⟩
  · rw [hv.hatoms]
    simp only [Problem.allDataAtoms, Problem.allDataRanges, List.mem_eraseDups, List.mem_flatMap,
      List.mem_append]
    exact ⟨d, .inl ⟨c, hc, hd⟩, ha⟩

theorem objPath_eq_of_objProps {dm₁ dm₂ : DatatypeMap}
    {i₁ : Interpretation dm₁} {i₂ : Interpretation dm₂}
    (hObj : i₁.Object = i₂.Object)
    (hProp : ∀ r x y, i₁.objectProperties r x y ↔ i₂.objectProperties r (hObj ▸ x) (hObj ▸ y))
    (rs : List Sabrina.ALC.OrientedRole) (x y : i₁.Object) :
    objPath i₁ rs x y ↔ objPath i₂ rs (hObj ▸ x) (hObj ▸ y) := by
  cases i₁; cases i₂; dsimp only at hObj
  subst hObj
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    refine exists_congr fun z => and_congr ?_ (ih z)
    rcases r with ⟨rn, _ | _⟩ <;> exact hProp rn _ _

theorem encodeWiderData_models_with_target {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {dm : DatatypeMap} (target : enc.Target dm)
    (i' : Interpretation datatypeMap) (hm' : (enc.encodeProblem p).Models i') :
    p.Models (decodeInterp i' enc target) := by
  let i := decodeInterp i' enc target
  have hconc (c : Concept) (hc : c ∈ p.allConcepts) (x : i'.Object) :
      holds i' x (enc.encodeConcept c) ↔ holds i x c := by
    have ⟨h1, h2, h3⟩ := mem_allConcepts_subs hv hc
    exact holds_decodeInterp_iff hv target hm' h1 h2 h3 x
  have htotGe : enc.litVals.length ≤ enc.totalSlots := by
    have := buildCellTable_total_ge enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
    rw [congrArg Prod.snd hv.htable.symm] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq x hx
    have hsubC : q.sub ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap]
      right; left; left; exact ⟨q, hq, by simp⟩
    have hsupC : q.sup ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap]
      right; left; left; exact ⟨q, hq, by simp⟩
    exact (hconc q.sup hsupC x).mp (hm'.tbox _ (List.mem_map_of_mem hq) x ((hconc q.sub hsubC x).mpr hx))
  · exact hm'.rules
  · intro c hc x y hp
    exact hm'.chains c hc x y ((objPath_eq_of_objProps (i₁ := i) (i₂ := i') rfl (fun _ _ _ => Iff.rfl) c.body x y).mp hp)
  · exact hm'.reflexive
  · exact hm'.irreflexive
  · exact hm'.asymmetric
  · exact hm'.disjoint
  · intro rs hrs x y hy
    have hr1 : rs.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have hr2 : rs.2 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have ⟨ht1, hb1⟩ := hv.hdprops rs.1 hr1
    have ⟨ht2, hb2⟩ := hv.hdprops rs.2 hr2
    simp only [i, decodeInterp, ht1, hb1, ht2, hb2, ↓reduceIte] at hy ⊢
    obtain ⟨n, hn, rfl, hrel⟩ := hy
    exact ⟨n, hn, rfl, hm'.subData rs hrs x _ hrel⟩
  · intro rs hrs x y ⟨h1, h2⟩
    have hr1 : rs.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have hr2 : rs.2 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have ⟨ht1, hb1⟩ := hv.hdprops rs.1 hr1
    have ⟨ht2, hb2⟩ := hv.hdprops rs.2 hr2
    simp only [i, decodeInterp, ht1, hb1, ht2, hb2, ↓reduceIte] at h1 h2
    obtain ⟨n1, hn1, rfl, hr1'⟩ := h1
    obtain ⟨n2, hn2, heq, hr2'⟩ := h2
    have hne := targetSlot_inj hv i' target hn1 hn2 heq
    subst hne
    exact hm'.disjointData rs hrs x _ ⟨hr1', hr2'⟩
  · intro r hr x y z hy hz
    have hdp : r ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append]
      left; left; left; right; exact hr
    have ⟨ht, hb⟩ := hv.hdprops r hdp
    simp only [i, decodeInterp, ht, hb, ↓reduceIte] at hy hz
    obtain ⟨n1, _, rfl, hr1⟩ := hy
    obtain ⟨n2, _, rfl, hr2⟩ := hz
    have heq := hm'.funcData r hr x _ _ hr1 hr2
    have hne : n1 = n2 := by
      have := congrArg Rat.num (Value.number.inj (i'.embedValue_injective heq))
      simp at this; omega
    subst hne; rfl
  · intro rd hrd x y hy
    have hdp : rd.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_map]
      left; left; left; left; left; left; right; exact ⟨rd, hrd, rfl⟩
    have hd : ∀ a ∈ atomsOfDataRange rd.2, a ∈ enc.atoms := fun a ha => by
      rw [hv.hatoms]
      simp only [Problem.allDataAtoms, Problem.allDataRanges, List.mem_eraseDups, List.mem_flatMap,
        List.mem_append, List.mem_map]
      exact ⟨rd.2, .inr ⟨rd, hrd, rfl⟩, ha⟩
    have ⟨ht, hb⟩ := hv.hdprops rd.1 hdp
    simp only [i, decodeInterp, ht, hb, ↓reduceIte] at hy
    obtain ⟨n, hn, rfl, hrel⟩ := hy
    have hdrMem : (rd.1, enc.encodeDataRange rd.2) ∈ (enc.encodeProblem p).dataRanges :=
      List.mem_append_left _ (List.mem_map_of_mem hrd)
    exact (dataHolds_encodeDataRange_slot_iff hv i' target hd hn).mp (hm'.dataRanges _ hdrMem x _ hrel)
  · intro k hk x y hx hy hnx hny ho hd
    have hclsC : k.cls ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_map]
      right; left; right; exact ⟨k, hk, rfl⟩
    refine hm'.keys _ (List.mem_map_of_mem hk) x y ((hconc k.cls hclsC x).mpr hx)
      ((hconc k.cls hclsC y).mpr hy) hnx hny ho fun dp hdp => ?_
    have hdpAll : dp ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; right; exact ⟨k, hk, hdp⟩
    have ⟨ht, hb⟩ := hv.hdprops dp hdpAll
    obtain ⟨z, hzx, hzy⟩ := hd dp hdp
    simp only [i, decodeInterp, ht, hb, ↓reduceIte] at hzx hzy
    obtain ⟨n1, hn1, rfl, hr1⟩ := hzx
    obtain ⟨n2, hn2, heq, hr2⟩ := hzy
    have hne := targetSlot_inj hv i' target hn1 hn2 heq
    subst hne
    exact ⟨i'.embedValue (.integer (Int.ofNat n1)), hr1, hr2⟩
  · intro ac hac
    have hcaC : ac.2 ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_map]
      right; right; exact ⟨ac, hac, rfl⟩
    exact (hconc ac.2 hcaC _).mp (hm'.classAssertions _ (List.mem_map_of_mem hac))
  · exact hm'.objAssertions
  · exact hm'.negObjAssertions
  · exact hm'.sameInds
  · exact hm'.diffInds
  · intro ral hral
    have hdp : ral.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_map]
      left; right; exact ⟨ral, hral, rfl⟩
    have hl : ral.2.2 ∈ enc.lits := by
      rw [hv.hlits]
      simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_map]
      left; right; exact ⟨ral, hral, rfl⟩
    have ⟨ht, hb⟩ := hv.hdprops ral.1 hdp
    obtain ⟨v, hvMem, hdl⟩ := decodeLiteral_mem_litVals hv hl
    have hidxLt := idxOfList_lt hvMem
    have hda' := hm'.dataAssertions _ (List.mem_map_of_mem hral)
    have hlit' : i'.literalValue (enc.encodeLiteral ral.2.2) =
        i'.embedValue (.integer (Int.ofNat (idxOfList enc.litVals v))) := by
      simp only [WiderEncoding.encodeLiteral, hdl]
      exact i'.lexicalAgreement _ _ (decodeLiteral_natLit _)
    rw [hlit'] at hda'
    simp only [i, decodeInterp, ht, hb, ↓reduceIte, target.lexical _ _ hdl, Option.elim_some]
    refine ⟨idxOfList enc.litVals v, by omega, ?_, hda'⟩
    rw [targetSlot_lit target hidxLt, getElem_idxOfList hvMem]
  · intro ral hral hda
    have hdp : ral.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_map]
      right; exact ⟨ral, hral, rfl⟩
    have hl : ral.2.2 ∈ enc.lits := by
      rw [hv.hlits]
      simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_map]
      right; exact ⟨ral, hral, rfl⟩
    have ⟨ht, hb⟩ := hv.hdprops ral.1 hdp
    obtain ⟨v, hvMem, hdl⟩ := decodeLiteral_mem_litVals hv hl
    have hidxLt := idxOfList_lt hvMem
    simp only [i, decodeInterp, ht, hb, ↓reduceIte, target.lexical _ _ hdl, Option.elim_some] at hda
    obtain ⟨n, hn, hsv, hrel⟩ := hda
    have hne : idxOfList enc.litVals v = n :=
      targetSlot_inj hv i' target (by omega) hn (by rw [targetSlot_lit target hidxLt, getElem_idxOfList hvMem]; exact hsv)
    subst hne
    have hnda' := hm'.negDataAssertions _ (List.mem_map_of_mem hral)
    have hlit' : i'.literalValue (enc.encodeLiteral ral.2.2) =
        i'.embedValue (.integer (Int.ofNat (idxOfList enc.litVals v))) := by
      simp only [WiderEncoding.encodeLiteral, hdl]
      exact i'.lexicalAgreement _ _ (decodeLiteral_natLit _)
    rw [hlit'] at hnda'
    exact hnda' hrel

private theorem encodeWiderData_sat_with_target {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {dm : DatatypeMap} (target : enc.Target dm)
    (hsat' : (enc.encodeProblem p).Sat) : p.SatWith dm := by
  obtain ⟨i', hm', x₀, hx₀⟩ := hsat'
  have ⟨h1, h2, h3⟩ := mem_allConcepts_subs hv (List.mem_cons_self ..)
  exact ⟨decodeInterp i' enc target, encodeWiderData_models_with_target hv target i' hm',
    x₀, (holds_decodeInterp_iff hv target hm' h1 h2 h3 x₀).mp hx₀⟩

theorem encodeWiderData_sat_mp {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) (hsat : (enc.encodeProblem p).Sat) : p.Sat :=
  encodeWiderData_sat_with_target hv (standardTarget hv) hsat

theorem WiderEncoding.decode_with_target {p : Problem} {enc : WiderEncoding}
    (h : buildWiderEncoding p = some enc) {dm : DatatypeMap} (target : enc.Target dm)
    (hsat : (enc.encodeProblem p).Sat) : p.SatWith dm :=
  encodeWiderData_sat_with_target (buildWiderEncoding_valid h) target hsat


end Sabrina.OWL2.SROIQD.Termination.WiderData
