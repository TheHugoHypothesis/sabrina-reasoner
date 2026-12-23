import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse
import Proofs.Calculi.Tableau.SROIQD.Model
import Proofs.Calculi.Tableau.SROIQD.Termination.DataRangeExact
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataAlgebra
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Partition
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.RoleChains (findRank)

/-! ### 5. Forward direction (`p.Sat → p'.Sat`) via finite witness extraction -/

noncomputable def collectWitnesses {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) :
    Concept → List i.Data
  | .conj a b | .disj a b => collectWitnesses i x a ++ collectWitnesses i x b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => collectWitnesses i x c
  | .dataSome dp d =>
    letI := Classical.propDecidable
    if h : ∃ y, i.dataProperties dp x y ∧ dataHolds i y d then [Classical.choose h] else []
  | .dataAll dp d =>
    letI := Classical.propDecidable
    if h : ∃ y, i.dataProperties dp x y ∧ ¬ dataHolds i y d then [Classical.choose h] else []
  | .dataMin n dp d =>
    letI := Classical.propDecidable
    if h : AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y d) then Classical.choose h else []
  | .dataMax n dp d =>
    letI := Classical.propDecidable
    if h : AtLeast (n + 1) (fun y => i.dataProperties dp x y ∧ dataHolds i y d) then Classical.choose h else []
  | _ => []

noncomputable def rawWitnesses {dm : DatatypeMap} (i : Interpretation dm) (p : Problem) (x : i.Object) :
    List i.Data :=
  p.allConcepts.flatMap (collectWitnesses i x)

private theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  classical
  have hnd : xs.eraseDups.Nodup := nodup_eraseDups_list xs
  have hsub : ∀ a ∈ xs.eraseDups, a ∈ xs := fun a ha => List.mem_eraseDups.mp ha
  have aux : ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro l₂ hnd' hsub'
      obtain ⟨hna, hndR⟩ := List.nodup_cons.mp hnd'
      have ha : a ∈ l₂ := hsub' a (List.mem_cons_self ..)
      have hle := ih (l₂.erase a) hndR fun x hx =>
        (List.mem_erase_of_ne fun he => hna (by rw [← he]; exact hx)).mpr (hsub' x (List.mem_cons_of_mem _ hx))
      have her : (l₂.erase a).length + 1 = l₂.length := by
        have := List.length_erase_of_mem ha
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        omega
      simp only [List.length_cons]; omega
  exact aux xs.eraseDups xs hnd hsub

/-- The observations needed to encode a model's data links. Large cells use
local slots and one shared slot map for the named individuals participating
in data keys. Small cells must account for every value individually. -/
structure WiderEncoding.Source (enc : WiderEncoding) {dm : DatatypeMap}
    (i : Interpretation dm) where
  value : Value → i.Data
  injective : ∀ {v w}, value v = value w → v = w
  literal : ∀ l ∈ enc.lits, ∀ v, decodeLiteral l = some v → i.literalValue l = value v
  evalLiteral : ∀ v ∈ enc.litVals, ∀ r : DataRange,
    (∀ a ∈ atomsOfDataRange r, a ∈ enc.atoms) →
    (evalWiderDataRange r v = true ↔ dataHolds i (value v) r)
  coverSmall : ∀ {pos neg : List DataRange},
    widerAtomsAdmissible (pos ++ neg) = true →
    (sampleWiderCell enc.K pos neg).length < enc.K →
    (∃ a ∈ pos, a ≠ .datatype literalDatatype) →
    ∀ y, dataHolds i y (partitionRange pos neg) →
    ∃ v ∈ sampleWiderCell enc.K pos neg, value v = y

/-- Given any finite list `raw : List i.Data` of length `≤ enc.K`, construct a
slot assignment `φ : i.Data → Nat` into `[0, enc.totalSlots - 1]` that:
1. Maps every literal value `i.embedValue v` (`v ∈ enc.litVals`) to `idxOfList enc.litVals v`;
2. Preserves all data ranges over `enc.atoms` on `raw ∪ (enc.litVals.map i.embedValue)`;
3. Is injective on `raw ∪ (enc.litVals.map i.embedValue)`. -/
noncomputable def buildSlotMap {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {dm : DatatypeMap} (i : Interpretation dm)
    (source : enc.Source i) (raw : List i.Data) (hrawLen : raw.length ≤ enc.K) :
    { φ : i.Data → Nat //
      (∀ y ∈ raw ++ enc.litVals.map source.value, φ y < enc.totalSlots) ∧
      (∀ v ∈ enc.litVals, φ (source.value v) = idxOfList enc.litVals v) ∧
      (∀ y₁ ∈ raw ++ enc.litVals.map source.value, ∀ y₂ ∈ raw ++ enc.litVals.map source.value,
        φ y₁ = φ y₂ → y₁ = y₂) ∧
      (∀ y ∈ raw ++ enc.litVals.map source.value, ∀ d : DataRange,
        (∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms) →
        (dataHolds i y d ↔
          ∃ iv ∈ enc.encodeIntervals d, iv.1 ≤ φ y ∧ φ y ≤ iv.2)) } := by
  classical
  letI : DecidableEq i.Data := fun a b => Classical.propDecidable (a = b)
  let rawDups := raw.eraseDups
  have hrawDupsNd : rawDups.Nodup := nodup_eraseDups_list raw
  have hrawDupsLen : rawDups.length ≤ enc.K := Nat.le_trans (length_eraseDups_le raw) hrawLen
  have hspec := buildCellTable_spec enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
  have hcellsEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).1 = enc.cells :=
    congrArg Prod.fst hv.htable.symm
  have htotEq : (buildCellTable enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)).2 = enc.totalSlots :=
    congrArg Prod.snd hv.htable.symm
  rw [hcellsEq, htotEq] at hspec
  obtain ⟨hmem, hdisj, _, hhas⟩ := hspec
  have htotGe : enc.litVals.length ≤ enc.totalSlots := by
    have := buildCellTable_total_ge enc.K enc.lits enc.litVals.length (prunedWiderPartitions enc.atoms)
    rw [congrArg Prod.snd hv.htable.symm] at this; exact this
  -- Any finite partition `(ps, ns)` of atoms in `enc.atoms` with a positive non-literal atom
  -- that admits no `Value` witness cannot be satisfied by any `y : i.Data` (via `source.coverSmall`).
  have hemptyImp : ∀ (ps ns : List DataRange),
      (∀ a ∈ ps, a ∈ enc.atoms) → (∀ a ∈ ns, a ∈ enc.atoms) →
      (∃ a ∈ ps, a ≠ .datatype literalDatatype) →
      (∀ v : Value, evalWiderPartition ps ns v = false) →
      ∀ y : i.Data, ¬ dataHolds i y (partitionRange ps ns) := by
    intro ps ns hps hns hnonlit hnoval y hholds
    have hadm : widerAtomsAdmissible (ps ++ ns) = true := by
      refine List.all_eq_true.mpr fun a ha => ?_
      rcases List.mem_append.mp ha with h1 | h2
      · exact validEncoding_atoms_wider hv a (hps a h1)
      · exact validEncoding_atoms_wider hv a (hns a h2)
    have hempty : sampleWiderCell enc.K ps ns = [] := by
      cases hsw : sampleWiderCell enc.K ps ns with
      | nil => rfl
      | cons v vs =>
        have hmem : v ∈ sampleWiderCell enc.K ps ns := hsw ▸ List.mem_cons_self ..
        have hsatV := sampleWiderCell_sound
          (fun a ha => validEncoding_atoms_wider hv a (hps a ha))
          (fun a ha => validEncoding_atoms_wider hv a (hns a ha))
          hmem observationInterpretation
        have hev := (evalWiderPartition_iff
          (fun a ha => validEncoding_atoms_wider hv a (hps a ha))
          (fun a ha => validEncoding_atoms_wider hv a (hns a ha))
          observationInterpretation v).mpr hsatV
        rw [hnoval v] at hev; cases hev
    have hKpos : 0 < enc.K := by rw [hv.hK]; exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
    have hlt : (sampleWiderCell enc.K ps ns).length < enc.K := by rw [hempty]; exact hKpos
    obtain ⟨v, hvMem, _⟩ := source.coverSmall hadm hlt hnonlit y hholds
    rw [hempty] at hvMem; cases hvMem
  have exists_pruned (y : i.Data) :
      ∃ pq ∈ prunedWiderPartitions enc.atoms, dataHolds i y (partitionRange pq.1 pq.2) := by
    have go : ∀ (rem ps ns : List DataRange),
        (∀ a ∈ rem, a ∈ enc.atoms) → (∀ a ∈ ps, a ∈ enc.atoms) → (∀ a ∈ ns, a ∈ enc.atoms) →
        (∀ a ∈ ps, dataHolds i y a) → (∀ a ∈ ns, ¬ dataHolds i y a) →
        ∃ pq ∈ prunedWiderPartitionsAux rem ps ns, dataHolds i y (partitionRange pq.1 pq.2) := by
      intro rem
      induction rem with
      | nil =>
        intro ps ns _ _ _ hps hns
        exact ⟨(ps, ns), List.mem_singleton_self _, (dataHolds_partitionRange_iff i y ps ns).mpr ⟨hps, hns⟩⟩
      | cons a rest ih =>
        intro ps ns hrem hps hns hholdP hholdN
        have haIn : a ∈ enc.atoms := hrem a (List.mem_cons_self ..)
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
                        (fun _ hx => by cases hx) ⟨b, List.mem_cons_self .., atomFamily_ne_literal hfb⟩ hno y)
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
                          (fun _ hx => by cases hx) ⟨.oneOf ls, List.mem_cons_self .., by intro h; cases h⟩ hno y)
                  | _ => simp at hbo
                · split
                  · rename_i hint
                    have hps' : ∀ x ∈ a :: ps, x ∈ enc.atoms := fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hps x hx'
                    obtain ⟨hne, hno⟩ := intPartitionEmpty_sound
                      (fun x hx => validEncoding_atoms_wider hv x (hps' x hx))
                      (fun x hx => validEncoding_atoms_wider hv x (hns x hx)) hint
                    exact absurd ((dataHolds_partitionRange_iff i y (a :: ps) ns).mpr
                      ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdP x hx',
                       hholdN⟩)
                      (hemptyImp (a :: ps) ns hps' hns hne hno y)
                  · cases hadt : atomDatatypeW a with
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
                          intro h; subst h; simp [atomDatatypeW] at hadt; subst hadt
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
                                simp only [atomDatatypeW, Option.some.injEq] at hadt; subst hadt
                                have hne' : t ≠ literalDatatype := fun h => hneLit (congrArg DataRange.datatype h)
                                simpa [evalWiderAtom, hne'] using hev.1
                              | restriction t fs =>
                                simp only [atomDatatypeW, Option.some.injEq] at hadt; subst hadt
                                exact (Bool.and_eq_true_iff.mp hev.1).1
                              | _ => simp [atomDatatypeW] at hadt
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
                            ⟨a, List.mem_cons_self .., hneLit⟩ hno y)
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
                        ⟨.oneOf ls, List.mem_cons_self .., by intro h; cases h⟩ hno y)
                | _ => simp at hbo
              · split
                · rename_i hint
                  have hns' : ∀ x ∈ a :: ns, x ∈ enc.atoms := fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hns x hx'
                  obtain ⟨hne, hno⟩ := intPartitionEmpty_sound
                    (fun x hx => validEncoding_atoms_wider hv x (hps x hx))
                    (fun x hx => validEncoding_atoms_wider hv x (hns' x hx)) hint
                  exact absurd ((dataHolds_partitionRange_iff i y ps (a :: ns)).mpr
                    ⟨hholdP,
                     fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdN x hx'⟩)
                    (hemptyImp ps (a :: ns) hps hns' hne hno y)
                · cases a with
                | datatype sup =>
                  dsimp only
                  split
                  · rename_i hsub
                    obtain ⟨b, hb, hbs⟩ := List.any_eq_true.mp hsub
                    cases hbdt : atomDatatypeW b with
                    | none => rw [hbdt] at hbs; cases hbs
                    | some sub =>
                      simp only [hbdt] at hbs
                      have hneLit : b ≠ .datatype literalDatatype := by
                        intro h; subst h; simp [atomDatatypeW] at hbdt; subst hbdt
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
                              simp only [atomDatatypeW, Option.some.injEq] at hbdt; subst hbdt
                              have hne' : t ≠ literalDatatype := fun h => hneLit (congrArg DataRange.datatype h)
                              simpa [evalWiderAtom, hne'] using hev.1
                            | restriction t fs =>
                              simp only [atomDatatypeW, Option.some.injEq] at hbdt; subst hbdt
                              exact (Bool.and_eq_true_iff.mp hev.1).1
                            | _ => simp [atomDatatypeW] at hbdt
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
                          ⟨b, List.mem_cons_self .., hneLit⟩ hno y)
                  · rfl
                | _ => rfl
          obtain ⟨pq, hpq, hholds⟩ := ih ps (a :: ns)
            (fun x hx => hrem x (List.mem_cons_of_mem _ hx))
            hps
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact haIn; exact hns x hx')
            hholdP
            (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hholdN x hx')
          exact ⟨pq, List.mem_append_right _ (by simp [hcan, hpq]), hholds⟩
    exact go enc.atoms [] [] (fun _ h => h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
  -- For any y not in litVals, find its unique cell cs in enc.cells.
  have hcellOf (y : i.Data) :
      ∃ cs ∈ enc.cells, dataHolds i y (partitionRange cs.pos cs.neg) := by
    obtain ⟨⟨pos, neg⟩, hpart, hholds⟩ := exists_pruned y
    have hnlit : neg.contains (.datatype literalDatatype) = false := by
      cases h : neg.contains (.datatype literalDatatype)
      · rfl
      · have hml := List.contains_iff_mem.mp h
        have := ((dataHolds_partitionRange_iff i y pos neg).mp hholds).2 _ hml
        exact (this (i.literalDatatypeExt y)).elim
    obtain ⟨cs, hcs, rfl, rfl⟩ := hhas pos neg hpart hnlit
    exact ⟨cs, hcs, hholds⟩
  let cellOf (y : i.Data) : CellSpec := Classical.choose (hcellOf y)
  have cellOf_mem (y : i.Data) : cellOf y ∈ enc.cells := (Classical.choose_spec (hcellOf y)).1
  have cellOf_holds (y : i.Data) : dataHolds i y (partitionRange (cellOf y).pos (cellOf y).neg) :=
    (Classical.choose_spec (hcellOf y)).2
  let φ (y : i.Data) : Nat :=
    if hlit : ∃ v ∈ enc.litVals, source.value v = y then
      idxOfList enc.litVals (Classical.choose hlit)
    else
      let cs := cellOf y
      match cs.values with
      | none => cs.lo + idxOfList rawDups y
      | some ws =>
        if ws.length < enc.K then
          if hws : ∃ v ∈ ws, source.value v = y then
            cs.lo + idxOfList ws (Classical.choose hws)
          else cs.lo
        else cs.lo + idxOfList rawDups y
  have hφ_lit : ∀ v ∈ enc.litVals, φ (source.value v) = idxOfList enc.litVals v := by
    intro v hvMem
    have hex : ∃ w ∈ enc.litVals, source.value w = source.value v := ⟨v, hvMem, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    have hspec' := Classical.choose_spec hex
    have hwe : Classical.choose hex = v := source.injective hspec'.2
    rw [hwe]
  -- Helper: when y ∉ litVals and cs.values = some ws with ws.length < K, y is in ws!
  have hfinite_ws (y : i.Data) (hnotLit : ¬ ∃ v ∈ enc.litVals, source.value v = y)
      {ws : List Value} (hvs : (cellOf y).values = some ws) (hlt : ws.length < enc.K) :
      ∃ v ∈ ws, source.value v = y := by
    have hcs := cellOf_mem y
    have hcsSpec := hmem (cellOf y) hcs
    have hpart := hcsSpec.1
    have hvalS := hcsSpec.2.2.2.2
    rw [hvs] at hvalS
    obtain ⟨hposNotLit, hwsEq, _⟩ := hvalS
    have ha₀ : ∃ a₀ ∈ (cellOf y).pos, a₀ ≠ .datatype literalDatatype := by
      have hne : ¬ (cellOf y).pos.all (· == .datatype literalDatatype) = true := by
        rw [hposNotLit]; decide
      exact Classical.byContradiction fun hall => hne (List.all_eq_true.mpr fun a ha =>
        Classical.byContradiction fun hnea => hall ⟨a, ha, fun h => hnea (beq_iff_eq.mpr h)⟩)
    have hadmP := widerAtomsAdmissible_partition hv.hadm hpart
    have hnotOneOf : ¬ dataHolds i y (.oneOf enc.lits) := by
      rintro ⟨l, hl, he⟩
      obtain ⟨v, hv, hdl⟩ := decodeLiteral_mem_litVals hv hl
      exact hnotLit ⟨v, hv, (source.literal l hl v hdl).symm.trans he⟩
    have hholds' : dataHolds i y (partitionRange (cellOf y).pos (.oneOf enc.lits :: (cellOf y).neg)) := by
      have h0 := (dataHolds_partitionRange_iff i y (cellOf y).pos (cellOf y).neg).mp (cellOf_holds y)
      rw [dataHolds_partitionRange_iff]
      refine ⟨h0.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hr
      · exact hnotOneOf
      · exact h0.2 a hr
    rw [hwsEq] at hlt ⊢
    exact source.coverSmall hadmP hlt ha₀ y hholds'
  -- Helper: when y ∈ raw and y ∉ litVals, φ y is in [cs.lo, cs.lo + cs.len - 1]
  have hφ_in_cell (y : i.Data) (hyRaw : y ∈ raw)
      (hnotLit : ¬ ∃ v ∈ enc.litVals, source.value v = y) :
      (cellOf y).lo ≤ φ y ∧ φ y < (cellOf y).lo + (cellOf y).len := by
    have hcs := cellOf_mem y
    have hvalS := (hmem (cellOf y) hcs).2.2.2.2
    have hyDups : y ∈ rawDups := List.mem_eraseDups.mpr hyRaw
    have hidxRaw : idxOfList rawDups y < enc.K := Nat.lt_of_lt_of_le (idxOfList_lt hyDups) hrawDupsLen
    simp only [φ, hnotLit, ↓reduceDIte]
    cases hvs : (cellOf y).values with
    | none =>
      rw [hvs] at hvalS
      dsimp only; rw [hvalS.2]; omega
    | some ws =>
      rw [hvs] at hvalS
      by_cases hlt : ws.length < enc.K
      · have hws := hfinite_ws y hnotLit hvs hlt
        simp only [hlt, ↓reduceIte, hws, ↓reduceDIte]
        have hidxW := idxOfList_lt (Classical.choose_spec hws).1
        rw [hvalS.2.2]; omega
      · simp only [hlt, ↓reduceIte]
        have hleK : ws.length ≤ enc.K := hvalS.2.1 ▸ sampleWiderCell_length_le ..
        rw [hvalS.2.2]; omega
  refine ⟨φ, ?_, hφ_lit, ?_, ?_⟩
  · -- Bound < enc.totalSlots
    intro y hy
    by_cases hlit : ∃ v ∈ enc.litVals, source.value v = y
    · obtain ⟨v, hvMem, rfl⟩ := hlit
      rw [hφ_lit v hvMem]
      exact Nat.lt_of_lt_of_le (idxOfList_lt hvMem) htotGe
    · have hyRaw : y ∈ raw := by
        rcases List.mem_append.mp hy with h1 | h2
        · exact h1
        · obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp h2
          exact (hlit ⟨v, hvMem, rfl⟩).elim
      have ⟨_, hhi⟩ := hφ_in_cell y hyRaw hlit
      have htot := (hmem (cellOf y) (cellOf_mem y)).2.2.1
      omega
  · -- Injectivity on raw ++ enc.litVals.map source.value
    intro y₁ hy₁ y₂ hy₂ heq
    by_cases hl1 : ∃ v ∈ enc.litVals, source.value v = y₁ <;>
    by_cases hl2 : ∃ v ∈ enc.litVals, source.value v = y₂
    · obtain ⟨v1, hv1, rfl⟩ := hl1
      obtain ⟨v2, hv2, rfl⟩ := hl2
      rw [hφ_lit v1 hv1, hφ_lit v2 hv2] at heq
      rw [idxOfList_inj hv1 hv2 heq]
    · obtain ⟨v1, hv1, rfl⟩ := hl1
      have hy2Raw : y₂ ∈ raw := by
        rcases List.mem_append.mp hy₂ with h1 | h2
        · exact h1
        · obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp h2; exact (hl2 ⟨v, hvMem, rfl⟩).elim
      have h1lt := idxOfList_lt hv1
      have h2lo := (hφ_in_cell y₂ hy2Raw hl2).1
      have hcsLo := (hmem (cellOf y₂) (cellOf_mem y₂)).2.1
      rw [hφ_lit v1 hv1] at heq; omega
    · obtain ⟨v2, hv2, rfl⟩ := hl2
      have hy1Raw : y₁ ∈ raw := by
        rcases List.mem_append.mp hy₁ with h1 | h2
        · exact h1
        · obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp h2; exact (hl1 ⟨v, hvMem, rfl⟩).elim
      have h2lt := idxOfList_lt hv2
      have h1lo := (hφ_in_cell y₁ hy1Raw hl1).1
      have hcsLo := (hmem (cellOf y₁) (cellOf_mem y₁)).2.1
      rw [hφ_lit v2 hv2] at heq; omega
    · have hy1Raw : y₁ ∈ raw := by
        rcases List.mem_append.mp hy₁ with h1 | h2
        · exact h1
        · obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp h2; exact (hl1 ⟨v, hvMem, rfl⟩).elim
      have hy2Raw : y₂ ∈ raw := by
        rcases List.mem_append.mp hy₂ with h1 | h2
        · exact h1
        · obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp h2; exact (hl2 ⟨v, hvMem, rfl⟩).elim
      have ⟨h1l, h1h⟩ := hφ_in_cell y₁ hy1Raw hl1
      have ⟨h2l, h2h⟩ := hφ_in_cell y₂ hy2Raw hl2
      have hcsEq : cellOf y₁ = cellOf y₂ :=
        hdisj (cellOf y₁) (cellOf_mem y₁) (cellOf y₂) (cellOf_mem y₂) (φ y₁)
          h1l h1h (heq ▸ h2l) (heq ▸ h2h)
      simp only [φ, hl1, hl2, ↓reduceDIte, hcsEq] at heq
      cases hvs : (cellOf y₂).values with
      | none =>
        simp only [hvs] at heq
        exact idxOfList_inj (List.mem_eraseDups.mpr hy1Raw) (List.mem_eraseDups.mpr hy2Raw)
          (Nat.add_left_cancel heq)
      | some ws =>
        simp only [hvs] at heq
        by_cases hlt : ws.length < enc.K
        · have hws1 := hfinite_ws y₁ hl1 (hcsEq ▸ hvs) hlt
          have hws2 := hfinite_ws y₂ hl2 hvs hlt
          simp only [hlt, ↓reduceIte, hws1, hws2, ↓reduceDIte] at heq
          have hvEq := idxOfList_inj (Classical.choose_spec hws1).1 (Classical.choose_spec hws2).1
            (Nat.add_left_cancel heq)
          rw [← (Classical.choose_spec hws1).2, ← (Classical.choose_spec hws2).2, hvEq]
        · simp only [hlt, ↓reduceIte] at heq
          exact idxOfList_inj (List.mem_eraseDups.mpr hy1Raw) (List.mem_eraseDups.mpr hy2Raw)
            (Nat.add_left_cancel heq)
  · -- DataRange preservation
    intro y hy d hd
    simp only [WiderEncoding.encodeIntervals, List.mem_append, List.mem_filterMap, List.mem_range]
    by_cases hlit : ∃ v ∈ enc.litVals, source.value v = y
    · obtain ⟨v, hvMem, rfl⟩ := hlit
      have hidxLt := idxOfList_lt hvMem
      rw [hφ_lit v hvMem]
      rw [← source.evalLiteral v hvMem d hd]
      constructor
      · intro hev
        refine ⟨(idxOfList enc.litVals v, idxOfList enc.litVals v), .inl ⟨idxOfList enc.litVals v, hidxLt, ?_⟩,
          Nat.le_refl _, Nat.le_refl _⟩
        simp [hidxLt, getElem_idxOfList hvMem, hev]
      · rintro ⟨iv, ⟨idx, hidx, hfilt⟩ | ⟨cs, hcs, hfilt⟩, hlo, hhi⟩
        · simp only [hidx, ↓reduceDIte] at hfilt
          split at hfilt
          · rename_i hev
            cases hfilt
            have hne : idx = idxOfList enc.litVals v := by omega
            subst hne
            rwa [getElem_idxOfList hvMem] at hev
          · cases hfilt
        · split at hfilt
          · cases hfilt
            have := (hmem cs hcs).2.1; omega
          · cases hfilt
    · have hyRaw : y ∈ raw := by
        rcases List.mem_append.mp hy with h1 | h2
        · exact h1
        · obtain ⟨v, hvMem, rfl⟩ := List.mem_map.mp h2; exact (hlit ⟨v, hvMem, rfl⟩).elim
      have ⟨hlo, hhi⟩ := hφ_in_cell y hyRaw hlit
      have hcs := cellOf_mem y
      have hpart := (hmem (cellOf y) hcs).1
      rw [← evalOnPartition_iff_pruned hpart (cellOf_holds y) hd]
      constructor
      · intro hev
        refine ⟨((cellOf y).lo, (cellOf y).lo + (cellOf y).len - 1), .inr ⟨cellOf y, hcs, ?_⟩, hlo, by omega⟩
        have hpos : 0 < (cellOf y).len := by omega
        simp [hpos, hev]
      · rintro ⟨iv, ⟨idx, hidx, hfilt⟩ | ⟨cs', hcs', hfilt⟩, hil, hih⟩
        · simp only [hidx, ↓reduceDIte] at hfilt
          split at hfilt
          · cases hfilt
            have := (hmem (cellOf y) hcs).2.1; omega
          · cases hfilt
        · split at hfilt
          · rename_i hcond
            cases hfilt
            obtain ⟨hpos, hev⟩ := Bool.and_eq_true_iff.mp hcond
            have hpos' : 0 < cs'.len := decide_eq_true_eq.mp hpos
            have heq := hdisj (cellOf y) hcs cs' hcs' (φ y) hlo hhi hil (by omega)
            subst heq; exact hev
          · cases hfilt

/-! ### 6. Equisatisfiability theorem and composed verified decision adapter -/

def standardSource {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    (i : Interpretation datatypeMap) : enc.Source i where
  value := i.embedValue
  injective := i.embedValue_injective
  literal l _ v hl := i.lexicalAgreement l v hl
  evalLiteral v _ _ hd := evalWiderDataRange_iff (validEncoding_dataRange_wider hv hd) i v
  coverSmall hadm hlt ha y hy := sampleWiderCell_complete_of_lt hadm hlt ha i y hy

/-- Exact wider-data problem decision pipeline (shared by `decideRankedWithWiderDataRanges?`
and `decideRealProblem?`). -/
def decideWiderProblem? (p : Problem) : Option Bool :=
  (lowerTopData? p.lowerBottom).bind fun p1 =>
    (encodeWiderData p1).bind fun q =>
      let lowered := q.lowerAllTopRoleAxioms
      (findRank lowered.rules lowered.chains).bind fun rank =>
        if h : lowered.isSROIQDWithTop rank = true then
          Option.some (decideSROIQDWithTopBool h)
        else none

/-- Unified verified fuel-free decision adapter extending `decideWithTopRoleAxioms?`
with exact wider OWL 2 DL datatype and facet solving (general decimal/rational/real
order facets, string hierarchy, length facets on strings/PlainLiteral/anyURI/
hexBinary/base64Binary, `dateTime`/`dateTimeStamp`, and `HasKey` over wider data
properties). Takes a zero-overhead fast path when the lowered problem is already
in `isSROIQDWithTop`, and falls back to `decideWiderProblem?` otherwise. -/
def decideRankedWithWiderDataRanges? (o : Ontology) : Option Bool :=
  (Normalize.normalizeWithDefs o).bind fun (_, p) =>
    if p.root = .top ∧ p.checkSimpleWithTop = true then
      let fast :=
        let q := p.lowerAllTopRoleAxioms
        (findRank q.rules q.chains).bind fun rank =>
          if h : q.isSROIQDWithTop rank = true then
            Option.some (decideSROIQDWithTopBool h)
          else none
      fast <|> decideWiderProblem? p
    else none

/-- Try the ranked solver, universal grounding, then certified object-role bounds. -/
def decideWithWiderDataRanges? (o : Ontology) : Option Bool :=
  decideRankedWithWiderDataRanges? o <|> OWLUniversal.decideUniversalOntology? o <|>
    ObjectRoleBounds.decideObjectHierarchy? o

end Sabrina.OWL2.SROIQD.Termination.WiderData
