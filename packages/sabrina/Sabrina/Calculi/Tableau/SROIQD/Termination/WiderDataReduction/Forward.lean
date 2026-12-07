import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.RoleChains (findRank)

/-! ### 5. Forward direction (`p.Sat → p'.Sat`) via finite witness extraction -/

private noncomputable def collectWitnesses {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) :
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

private theorem collectWitnesses_length_le {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) (c : Concept) :
    (collectWitnesses i x c).length ≤ c.dataDemand := by
  induction c with
  | conj a b iha ihb | disj a b iha ihb =>
    simp only [collectWitnesses, Concept.dataDemand, List.length_append]; omega
  | some _ c ih | all _ c ih | min _ _ c ih | max _ _ c ih =>
    simpa [collectWitnesses, Concept.dataDemand] using ih
  | dataSome dp d =>
    simp only [collectWitnesses, Concept.dataDemand]
    split <;> simp
  | dataAll dp d =>
    simp only [collectWitnesses, Concept.dataDemand]
    split <;> simp
  | dataMin n dp d =>
    simp only [collectWitnesses, Concept.dataDemand]
    split
    · rename_i h; exact Nat.le_of_eq (Classical.choose_spec h).1
    · exact Nat.zero_le _
  | dataMax n dp d =>
    simp only [collectWitnesses, Concept.dataDemand]
    split
    · rename_i h; exact Nat.le_of_eq (Classical.choose_spec h).1
    · exact Nat.zero_le _
  | _ => simp [collectWitnesses, Concept.dataDemand]

private noncomputable def rawWitnesses {dm : DatatypeMap} (i : Interpretation dm) (p : Problem) (x : i.Object) :
    List i.Data :=
  p.allConcepts.flatMap (collectWitnesses i x)

private theorem rawWitnesses_length_le {dm : DatatypeMap} (i : Interpretation dm) (p : Problem) (x : i.Object) :
    (rawWitnesses i p x).length ≤ p.localDataDemand := by
  unfold rawWitnesses Problem.localDataDemand
  have aux : ∀ cs : List Concept,
      (cs.flatMap (collectWitnesses i x)).length ≤ (cs.map Concept.dataDemand).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := collectWitnesses_length_le i x c
      omega
  exact aux p.allConcepts

private theorem mem_collectWitnesses_sub_rawWitnesses {dm : DatatypeMap} (i : Interpretation dm) (p : Problem)
    (x : i.Object) {c : Concept} (hc : c ∈ p.allConcepts) :
    ∀ y ∈ collectWitnesses i x c, y ∈ rawWitnesses i p x := fun _ hy =>
  List.mem_flatMap.mpr ⟨c, hc, hy⟩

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

private theorem length_flatMap_le_mul {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (hf : ∀ a ∈ xs, (f a).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    omega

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
private noncomputable def buildSlotMap {p : Problem} {enc : WiderEncoding}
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

private theorem encodeWiderData_models_of_source {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {dm : DatatypeMap} (i : Interpretation dm)
    (source : enc.Source i) (hm : p.Models i) :
    ∃ i' : Interpretation datatypeMap, (enc.encodeProblem p).Models i' ∧
      (∀ c, (∃ x, i'.classes c x) ↔ (∃ x, i.classes c x)) ∧
      (∀ a b, (∀ x, i'.classes a x → i'.classes b x) ↔ (∀ x, i.classes a x → i.classes b x)) ∧
      (∀ x : i.Object, holds i x p.root → ∃ x' : i'.Object, holds i' x' (enc.encodeConcept p.root)) := by
  classical
  letI : DecidableEq i.Object := fun a b => Classical.propDecidable (a = b)
  -- Decide whether keys use any data properties (if so, share one slot map across all named objects)
  let hasDataKeys := !(p.keys.all fun k => k.dataProps.isEmpty)
  let namedObjs : List i.Object :=
    i.individuals (.named "") :: p.nominals.map fun a => i.individuals (.named a)
  let namedRaw : List i.Data := namedObjs.flatMap (rawWitnesses i p)
  have hnamedRawLen : hasDataKeys = true → namedRaw.length ≤ enc.K := by
    intro hdk
    have hkn : p.keys.all (fun k => k.dataProps.isEmpty) = false := by
      simp only [hasDataKeys, Bool.not_eq_true'] at hdk; exact hdk
    have hKeq : enc.K = max 1 ((1 + p.nominals.length) * p.localDataDemand) := by
      rw [hv.hK, Problem.widerWitnessCap, hkn]; rfl
    have hlen1 : namedRaw.length ≤ namedObjs.length * p.localDataDemand :=
      length_flatMap_le_mul namedObjs (rawWitnesses i p) p.localDataDemand
        fun x _ => rawWitnesses_length_le i p x
    have hlen2 : namedObjs.length = 1 + p.nominals.length := by simp [namedObjs]; omega
    rw [hKeq, ← hlen2]
    exact Nat.le_trans hlen1 (Nat.le_max_right _ _)
  have hlocalLen (x : i.Object) : (rawWitnesses i p x).length ≤ enc.K := by
    have h1 := rawWitnesses_length_le i p x
    rw [hv.hK, Problem.widerWitnessCap]
    split
    · simp only [Nat.one_mul]; exact Nat.le_trans h1 (Nat.le_max_right _ _)
    · have hge : p.localDataDemand ≤ (1 + p.nominals.length) * p.localDataDemand := by
        calc p.localDataDemand = 1 * p.localDataDemand := (Nat.one_mul _).symm
          _ ≤ (1 + p.nominals.length) * p.localDataDemand := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h1 (Nat.le_trans hge (Nat.le_max_right _ _))
  -- Per-object kept witness list `W x` and slot map `φ x`
  let W (x : i.Object) : List i.Data :=
    (if hasDataKeys && decide (x ∈ namedObjs) then namedRaw else rawWitnesses i p x) ++
    enc.litVals.map source.value
  have hW_sub_raw (x : i.Object) : ∀ y ∈ rawWitnesses i p x, y ∈ W x := by
    intro y hy
    simp only [W, List.mem_append]
    left
    split
    · rename_i hcond
      have hmem := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hcond).2
      exact List.mem_flatMap.mpr ⟨x, hmem, hy⟩
    · exact hy
  have hW_lit (x : i.Object) : ∀ v ∈ enc.litVals, source.value v ∈ W x := fun v hvMem =>
    List.mem_append_right _ (List.mem_map_of_mem hvMem)
  let rawFor (x : i.Object) : List i.Data :=
    if hasDataKeys && decide (x ∈ namedObjs) then namedRaw else rawWitnesses i p x
  have hrawForLen (x : i.Object) : (rawFor x).length ≤ enc.K := by
    simp only [rawFor]
    split
    · rename_i hcond
      exact hnamedRawLen (Bool.and_eq_true_iff.mp hcond).1
    · exact hlocalLen x
  -- Notice: for all x ∈ namedObjs when hasDataKeys = true, `rawFor x = namedRaw` definitionally,
  -- so building the slot map purely as a function of `rawFor x` yields ONE IDENTICAL map!
  let slotMapFor (r : List i.Data) (hr : r.length ≤ enc.K) := buildSlotMap hv i source r hr
  let φ (x : i.Object) : i.Data → Nat := (slotMapFor (rawFor x) (hrawForLen x)).1
  have hφ_bound (x : i.Object) : ∀ y ∈ W x, φ x y < enc.totalSlots :=
    (slotMapFor (rawFor x) (hrawForLen x)).2.1
  have hφ_lit (x : i.Object) : ∀ v ∈ enc.litVals, φ x (source.value v) = idxOfList enc.litVals v :=
    (slotMapFor (rawFor x) (hrawForLen x)).2.2.1
  have hφ_inj (x : i.Object) : ∀ y₁ ∈ W x, ∀ y₂ ∈ W x, φ x y₁ = φ x y₂ → y₁ = y₂ :=
    (slotMapFor (rawFor x) (hrawForLen x)).2.2.2.1
  have hφ_dr (x : i.Object) : ∀ y ∈ W x, ∀ d : DataRange,
      (∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms) →
      (dataHolds i y d ↔ ∃ iv ∈ enc.encodeIntervals d, iv.1 ≤ φ x y ∧ φ x y ≤ iv.2) :=
    (slotMapFor (rawFor x) (hrawForLen x)).2.2.2.2
  have hφ_named_eq (hdk : hasDataKeys = true) {x₁ x₂ : i.Object}
      (hx1 : x₁ ∈ namedObjs) (hx2 : x₂ ∈ namedObjs) : φ x₁ = φ x₂ := by
    have h1 : rawFor x₁ = namedRaw := by simp [rawFor, hdk, hx1]
    have h2 : rawFor x₂ = namedRaw := by simp [rawFor, hdk, hx2]
    have hproof (r₁ r₂ : List i.Data) (hr1 : r₁.length ≤ enc.K) (hr2 : r₂.length ≤ enc.K)
        (heq : r₁ = r₂) : (slotMapFor r₁ hr1).1 = (slotMapFor r₂ hr2).1 := by
      subst heq; rfl
    exact hproof _ _ _ _ (h1.trans h2.symm)
  have hW_named_eq (hdk : hasDataKeys = true) {x₁ x₂ : i.Object}
      (hx1 : x₁ ∈ namedObjs) (hx2 : x₂ ∈ namedObjs) : W x₁ = W x₂ := by
    simp [W, hdk, hx1, hx2]
  -- Construct i' : Interpretation datatypeMap
  let ind' : Individual → i.Object
    | .named a => if a ∈ p.nominals then i.individuals (.named a) else i.individuals (.named "")
    | .anonymous doc lid => i.individuals (.anonymous doc lid)
  have hind'_mem_named (a : IRI) : ind' (.named a) ∈ namedObjs := by
    simp only [ind', namedObjs, List.mem_cons, List.mem_map]
    split
    · rename_i ha; right; exact ⟨a, ha, rfl⟩
    · left; rfl
  have hnamed_imp_i (x : i.Object) (hx : x ∈ namedObjs) : i.named x := by
    simp only [namedObjs, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨a, _, rfl⟩
    · exact i.namedIndividual ""
    · exact i.namedIndividual a
  have hind'_eq (ind : Individual) (h : ind ∈ p.allIndividuals) : ind' ind = i.individuals ind := by
    cases ind with
    | anonymous doc lid => rfl
    | named a =>
      have ha : a ∈ p.nominals := by
        simp only [Problem.nominals, List.mem_filterMap]
        exact ⟨.named a, h, rfl⟩
      simp [ind', ha]
  let i' : Interpretation datatypeMap :=
    { Object := i.Object
      objectNonempty := i.objectNonempty
      Data := Option Value
      dataNonempty := ⟨none⟩
      embedValue := some
      embedValue_injective := Option.some.inj
      classes := i.classes
      objectProperties := i.objectProperties
      dataProperties := fun dp x z =>
        if dp = topDataProperty then True
        else if dp = bottomDataProperty then False
        else ∃ y ∈ W x, i.dataProperties dp x y ∧ z = some (.integer (Int.ofNat (φ x y)))
      individuals := ind'
      datatypes := fun t z => t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = z
      literalValue := decodeLiteral
      lexicalAgreement := fun _ _ h => h
      named := fun x => x ∈ namedObjs
      namedIndividual := hind'_mem_named
      thingExt := i.thingExt
      nothingExt := i.nothingExt
      topObjectExt := i.topObjectExt
      bottomObjectExt := i.bottomObjectExt
      topDataExt := fun _ _ => by simp
      bottomDataExt := fun _ _ => by
        have h : bottomDataProperty ≠ topDataProperty := by decide
        simp [h]
      literalDatatypeExt := fun _ => Or.inl rfl
      datatypeAgreement := fun t ht z => by
        have hn : t ≠ literalDatatype := fun e => datatypeMap.literal_not_builtin (e ▸ ht)
        simp [hn]; exact Iff.rfl }
  have hdataHolds_enc (x : i.Object) {y : i.Data} (hy : y ∈ W x) {d : DataRange}
      (hd : ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms) :
      dataHolds i' (some (.integer (Int.ofNat (φ x y)))) (enc.encodeDataRange d) ↔ dataHolds i y d := by
    rw [WiderEncoding.encodeDataRange, dataHolds_intIntervalsDR_compact_iff,
      dataHolds_intIntervalsDR_iff, hφ_dr x y hy d hd]
    constructor
    · rintro ⟨iv, hiv, m, hlo, hhi, heq⟩
      have hmeq : φ x y = m := by
        have := congrArg Rat.num (Value.number.inj (Option.some.inj heq))
        simp at this; omega
      subst hmeq; exact ⟨iv, hiv, hlo, hhi⟩
    · rintro ⟨iv, hiv, hlo, hhi⟩
      exact ⟨iv, hiv, φ x y, hlo, hhi, rfl⟩
  have hholds_iff : ∀ (c : Concept),
      (∀ ind ∈ c.individuals, ind ∈ p.allIndividuals) →
      (∀ dp ∈ c.dataPropsOf, dp ∈ p.allDataProps) →
      (∀ l ∈ c.dataLiteralsOf, l ∈ enc.lits) →
      (∀ d ∈ c.dataRangesOf, ∀ a ∈ atomsOfDataRange d, a ∈ enc.atoms) →
      (∀ x : i.Object, ∀ y ∈ collectWitnesses i x c, y ∈ W x) →
      ∀ x : i.Object, holds i' x (enc.encodeConcept c) ↔ holds i x c := by
    intro c
    induction c with
    | top | bottom => intro _ _ _ _ _ _; rfl
    | lit _ b => intro _ _ _ _ _ _; cases b <;> rfl
    | nom ind b =>
      intro hind _ _ _ _ x
      have heq := hind'_eq ind (hind ind (List.mem_singleton_self _))
      cases b <;> simp [WiderEncoding.encodeConcept, holds, i', heq]
    | self r b => intro _ _ _ _ _ _; rcases r with ⟨_, _ | _⟩ <;> cases b <;> rfl
    | conj a b iha ihb =>
      intro hind hdp hlit hdr hw x
      exact and_congr
        (iha (fun z hz => hind z (List.mem_append_left _ hz))
             (fun z hz => hdp z (List.mem_append_left _ hz))
             (fun z hz => hlit z (List.mem_append_left _ hz))
             (fun z hz => hdr z (List.mem_append_left _ hz))
             (fun u y hy => hw u y (List.mem_append_left _ hy)) x)
        (ihb (fun z hz => hind z (List.mem_append_right _ hz))
             (fun z hz => hdp z (List.mem_append_right _ hz))
             (fun z hz => hlit z (List.mem_append_right _ hz))
             (fun z hz => hdr z (List.mem_append_right _ hz))
             (fun u y hy => hw u y (List.mem_append_right _ hy)) x)
    | disj a b iha ihb =>
      intro hind hdp hlit hdr hw x
      exact or_congr
        (iha (fun z hz => hind z (List.mem_append_left _ hz))
             (fun z hz => hdp z (List.mem_append_left _ hz))
             (fun z hz => hlit z (List.mem_append_left _ hz))
             (fun z hz => hdr z (List.mem_append_left _ hz))
             (fun u y hy => hw u y (List.mem_append_left _ hy)) x)
        (ihb (fun z hz => hind z (List.mem_append_right _ hz))
             (fun z hz => hdp z (List.mem_append_right _ hz))
             (fun z hz => hlit z (List.mem_append_right _ hz))
             (fun z hz => hdr z (List.mem_append_right _ hz))
             (fun u y hy => hw u y (List.mem_append_right _ hy)) x)
    | some r c ih =>
      intro hind hdp hlit hdr hw x
      exact exists_congr fun y => and_congr Iff.rfl (ih hind hdp hlit hdr hw y)
    | all r c ih =>
      intro hind hdp hlit hdr hw x
      exact forall_congr' fun y => imp_congr Iff.rfl (ih hind hdp hlit hdr hw y)
    | min n r c ih =>
      intro hind hdp hlit hdr hw x
      exact w_atLeast_congr (fun y => and_congr Iff.rfl (ih hind hdp hlit hdr hw y)) n
    | max n r c ih =>
      intro hind hdp hlit hdr hw x
      exact not_congr (w_atLeast_congr (fun y => and_congr Iff.rfl (ih hind hdp hlit hdr hw y)) (n + 1))
    | dataSome dp d =>
      intro _ hdp _ hdr hw x
      have ⟨hnt, hnb⟩ := hv.hdprops dp (hdp dp (List.mem_singleton_self _))
      have hd := hdr d (List.mem_singleton_self _)
      simp only [WiderEncoding.encodeConcept, holds, i', hnt, hnb, ↓reduceIte]
      constructor
      · rintro ⟨z, ⟨y, hyW, hrel, rfl⟩, hdz⟩
        exact ⟨y, hrel, (hdataHolds_enc x hyW hd).mp hdz⟩
      · intro hex
        let y := Classical.choose hex
        have hySpec := Classical.choose_spec hex
        have hyW : y ∈ W x := hw x y (by simp [collectWitnesses, hex, y])
        exact ⟨some (.integer (Int.ofNat (φ x y))), ⟨y, hyW, hySpec.1, rfl⟩,
          (hdataHolds_enc x hyW hd).mpr hySpec.2⟩
    | dataAll dp d =>
      intro _ hdp _ hdr hw x
      have ⟨hnt, hnb⟩ := hv.hdprops dp (hdp dp (List.mem_singleton_self _))
      have hd := hdr d (List.mem_singleton_self _)
      simp only [WiderEncoding.encodeConcept, holds, i', hnt, hnb, ↓reduceIte]
      constructor
      · intro hall y hrel
        exact Classical.byContradiction fun hnd => by
          have hex : ∃ u, i.dataProperties dp x u ∧ ¬ dataHolds i u d := ⟨y, hrel, hnd⟩
          let u := Classical.choose hex
          have huSpec := Classical.choose_spec hex
          have huW : u ∈ W x := hw x u (by simp [collectWitnesses, hex, u])
          have hdz := hall (some (.integer (Int.ofNat (φ x u)))) ⟨u, huW, huSpec.1, rfl⟩
          exact huSpec.2 ((hdataHolds_enc x huW hd).mp hdz)
      · rintro hall z ⟨y, hyW, hrel, rfl⟩
        exact (hdataHolds_enc x hyW hd).mpr (hall y hrel)
    | dataValue dp l b =>
      intro _ hdp hlit _ _ x
      have ⟨hnt, hnb⟩ := hv.hdprops dp (hdp dp (List.mem_singleton_self _))
      obtain ⟨v, hvMem, hdl⟩ := decodeLiteral_mem_litVals hv (hlit l (List.mem_singleton_self _))
      have hlitOrig : i.literalValue l = source.value v := source.literal l (hlit l (List.mem_singleton_self _)) v hdl
      have hlitEnc : i'.literalValue (enc.encodeLiteral l) =
          some (.integer (Int.ofNat (idxOfList enc.litVals v))) := by
        simp only [i', WiderEncoding.encodeLiteral, hdl, decodeLiteral_natLit]
      have hiff : i'.dataProperties dp x (i'.literalValue (enc.encodeLiteral l)) ↔
          i.dataProperties dp x (i.literalValue l) := by
        rw [hlitEnc, hlitOrig]
        simp only [i', hnt, hnb, ↓reduceIte]
        constructor
        · rintro ⟨y, hyW, hrel, heq⟩
          have hphiEq : φ x y = idxOfList enc.litVals v := by
            have := congrArg Rat.num (Value.number.inj (Option.some.inj heq))
            simp at this; omega
          have hyEq := hφ_inj x y hyW (source.value v) (hW_lit x v hvMem)
            (hphiEq.trans (hφ_lit x v hvMem).symm)
          rwa [← hyEq]
        · intro hrel
          exact ⟨source.value v, hW_lit x v hvMem, hrel, by rw [hφ_lit x v hvMem]⟩
      cases b <;> simp only [WiderEncoding.encodeConcept, holds, hiff]
    | dataMin n dp d =>
      intro _ hdp _ hdr hw x
      have ⟨hnt, hnb⟩ := hv.hdprops dp (hdp dp (List.mem_singleton_self _))
      have hd := hdr d (List.mem_singleton_self _)
      simp only [WiderEncoding.encodeConcept, holds, i', hnt, hnb, ↓reduceIte]
      constructor
      · rintro ⟨zs, hlen, hnd, hzp⟩
        have haux : ∀ l : List (Option Value), l.Nodup →
            (∀ z ∈ l, (∃ y ∈ W x, i.dataProperties dp x y ∧ z = some (Value.integer (Int.ofNat (φ x y)))) ∧
              dataHolds i' z (enc.encodeDataRange d)) →
            ∃ ys : List i.Data, ys.length = l.length ∧ ys.Nodup ∧
              (∀ y ∈ ys, i.dataProperties dp x y ∧ dataHolds i y d) ∧
              ys.map (fun y => some (Value.integer (Int.ofNat (φ x y)))) = l := by
          intro l
          induction l with
          | nil => intro _ _; exact ⟨[], rfl, List.nodup_nil, by simp, rfl⟩
          | cons z rest ih =>
            intro hndl hql
            obtain ⟨hnz, hnd'⟩ := List.nodup_cons.mp hndl
            obtain ⟨⟨y, hyW, hrel, rfl⟩, hdz⟩ := hql z (List.mem_cons_self ..)
            obtain ⟨ys, hyl, hynd, hyP, hymap⟩ := ih hnd' fun u hu => hql u (List.mem_cons_of_mem _ hu)
            refine ⟨y :: ys, by simp [hyl], List.nodup_cons.mpr ⟨?_, hynd⟩, ?_, by simp only [List.map_cons, hymap]⟩
            · intro hym
              have : some (Value.integer (Int.ofNat (φ x y))) ∈
                  ys.map (fun u => some (Value.integer (Int.ofNat (φ x u)))) :=
                List.mem_map_of_mem hym
              rw [hymap] at this; exact hnz this
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | hr
              · exact ⟨hrel, (hdataHolds_enc x hyW hd).mp hdz⟩
              · exact hyP u hr
        obtain ⟨ys, hyl, hynd, hyP, _⟩ := haux zs hnd hzp
        exact ⟨ys, hyl.trans hlen, hynd, hyP⟩
      · intro hat
        have hmapNd : ∀ (l : List i.Data), l.Nodup → (∀ y ∈ l, y ∈ W x) →
            (l.map (fun y => some (Value.integer (Int.ofNat (φ x y))))).Nodup := by
          intro l
          induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons a rest ih =>
            intro hndl hlW
            obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hndl
            refine List.nodup_cons.mpr ⟨?_, ih hnd' fun u hu => hlW u (List.mem_cons_of_mem _ hu)⟩
            intro hm
            obtain ⟨b, hb, hfeq⟩ := List.mem_map.mp hm
            have hpeq : φ x b = φ x a := by
              have := congrArg Rat.num (Value.number.inj (Option.some.inj hfeq))
              simp at this; omega
            have hba := hφ_inj x b (hlW b (List.mem_cons_of_mem _ hb)) a (hlW a (List.mem_cons_self ..)) hpeq
            exact hna (hba ▸ hb)
        obtain ⟨hlen, hnd, hyp⟩ := Classical.choose_spec hat
        have hysW : ∀ y ∈ Classical.choose hat, y ∈ W x := fun y hy =>
          hw x y (by simp [collectWitnesses, hat, hy])
        refine ⟨(Classical.choose hat).map (fun y => some (Value.integer (Int.ofNat (φ x y)))),
          by rw [List.length_map]; exact hlen, hmapNd _ hnd hysW, ?_⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have ⟨hrel, hdy⟩ := hyp y hy
        exact ⟨⟨y, hysW y hy, hrel, rfl⟩, (hdataHolds_enc x (hysW y hy) hd).mpr hdy⟩
    | dataMax n dp d =>
      intro _ hdp _ hdr hw x
      have ⟨hnt, hnb⟩ := hv.hdprops dp (hdp dp (List.mem_singleton_self _))
      have hd := hdr d (List.mem_singleton_self _)
      simp only [WiderEncoding.encodeConcept, holds, i', hnt, hnb, ↓reduceIte]
      apply not_congr
      constructor
      · rintro ⟨zs, hlen, hnd, hzp⟩
        have haux : ∀ l : List (Option Value), l.Nodup →
            (∀ z ∈ l, (∃ y ∈ W x, i.dataProperties dp x y ∧ z = some (Value.integer (Int.ofNat (φ x y)))) ∧
              dataHolds i' z (enc.encodeDataRange d)) →
            ∃ ys : List i.Data, ys.length = l.length ∧ ys.Nodup ∧
              (∀ y ∈ ys, i.dataProperties dp x y ∧ dataHolds i y d) ∧
              ys.map (fun y => some (Value.integer (Int.ofNat (φ x y)))) = l := by
          intro l
          induction l with
          | nil => intro _ _; exact ⟨[], rfl, List.nodup_nil, by simp, rfl⟩
          | cons z rest ih =>
            intro hndl hql
            obtain ⟨hnz, hnd'⟩ := List.nodup_cons.mp hndl
            obtain ⟨⟨y, hyW, hrel, rfl⟩, hdz⟩ := hql z (List.mem_cons_self ..)
            obtain ⟨ys, hyl, hynd, hyP, hymap⟩ := ih hnd' fun u hu => hql u (List.mem_cons_of_mem _ hu)
            refine ⟨y :: ys, by simp [hyl], List.nodup_cons.mpr ⟨?_, hynd⟩, ?_, by simp only [List.map_cons, hymap]⟩
            · intro hym
              have : some (Value.integer (Int.ofNat (φ x y))) ∈
                  ys.map (fun u => some (Value.integer (Int.ofNat (φ x u)))) :=
                List.mem_map_of_mem hym
              rw [hymap] at this; exact hnz this
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | hr
              · exact ⟨hrel, (hdataHolds_enc x hyW hd).mp hdz⟩
              · exact hyP u hr
        obtain ⟨ys, hyl, hynd, hyP, _⟩ := haux zs hnd hzp
        exact ⟨ys, hyl.trans hlen, hynd, hyP⟩
      · intro hat
        have hmapNd : ∀ (l : List i.Data), l.Nodup → (∀ y ∈ l, y ∈ W x) →
            (l.map (fun y => some (Value.integer (Int.ofNat (φ x y))))).Nodup := by
          intro l
          induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons a rest ih =>
            intro hndl hlW
            obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hndl
            refine List.nodup_cons.mpr ⟨?_, ih hnd' fun u hu => hlW u (List.mem_cons_of_mem _ hu)⟩
            intro hm
            obtain ⟨b, hb, hfeq⟩ := List.mem_map.mp hm
            have hpeq : φ x b = φ x a := by
              have := congrArg Rat.num (Value.number.inj (Option.some.inj hfeq))
              simp at this; omega
            have hba := hφ_inj x b (hlW b (List.mem_cons_of_mem _ hb)) a (hlW a (List.mem_cons_self ..)) hpeq
            exact hna (hba ▸ hb)
        obtain ⟨hlen, hnd, hyp⟩ := Classical.choose_spec hat
        have hysW : ∀ y ∈ Classical.choose hat, y ∈ W x := fun y hy =>
          hw x y (by simp [collectWitnesses, hat, hy])
        refine ⟨(Classical.choose hat).map (fun y => some (Value.integer (Int.ofNat (φ x y)))),
          by rw [List.length_map]; exact hlen, hmapNd _ hnd hysW, ?_⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have ⟨hrel, hdy⟩ := hyp y hy
        exact ⟨⟨y, hysW y hy, hrel, rfl⟩, (hdataHolds_enc x (hysW y hy) hd).mpr hdy⟩
  have hconcAll (c : Concept) (hc : c ∈ p.allConcepts)
      (hind : ∀ ind ∈ c.individuals, ind ∈ p.allIndividuals) (x : i.Object) :
      holds i' x (enc.encodeConcept c) ↔ holds i x c := by
    have ⟨h1, h2, h3⟩ := mem_allConcepts_subs hv hc
    exact hholds_iff c hind h1 h2 h3
      (fun u y hy => hW_sub_raw u y (mem_collectWitnesses_sub_rawWitnesses i p u hc y hy)) x
  have hrootInd : ∀ ind ∈ p.root.individuals, ind ∈ p.allIndividuals := fun ind h => by
    simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append]
    left; left; left; left; left; left; left; left; left; exact h
  refine ⟨i', ?_, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun x hx => ⟨x, (hconcAll p.root (List.mem_cons_self ..) hrootInd x).mpr hx⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tbox
    intro q' hq' x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    have hsubC : q.sub ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap]
      right; left; left; exact ⟨q, hq, by simp⟩
    have hsupC : q.sup ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap]
      right; left; left; exact ⟨q, hq, by simp⟩
    have hsubI : ∀ ind ∈ q.sub.individuals, ind ∈ p.allIndividuals := fun ind h => by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; left; left; right; exact ⟨q, hq, .inl h⟩
    have hsupI : ∀ ind ∈ q.sup.individuals, ind ∈ p.allIndividuals := fun ind h => by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; left; left; right; exact ⟨q, hq, .inr h⟩
    exact (hconcAll q.sup hsupC hsupI x).mpr (hm.tbox q hq x ((hconcAll q.sub hsubC hsubI x).mp hx))
  · exact hm.rules
  · intro c hc x y hp
    exact hm.chains c hc x y ((objPath_eq_of_objProps (i₁ := i') (i₂ := i) rfl (fun _ _ _ => Iff.rfl) c.body x y).mp hp)
  · exact hm.reflexive
  · exact hm.irreflexive
  · exact hm.asymmetric
  · exact hm.disjoint
  · -- subData
    intro rs hrs x z hz
    have hr1 : rs.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have hr2 : rs.2 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have ⟨ht1, hb1⟩ := hv.hdprops rs.1 hr1
    have ⟨ht2, hb2⟩ := hv.hdprops rs.2 hr2
    simp only [i', ht1, hb1, ht2, hb2, ↓reduceIte] at hz ⊢
    obtain ⟨y, hyW, hrel, rfl⟩ := hz
    exact ⟨y, hyW, hm.subData rs hrs x y hrel, rfl⟩
  · -- disjointData
    intro rs hrs x z ⟨h1, h2⟩
    have hr1 : rs.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have hr2 : rs.2 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rs, hrs, by simp⟩
    have ⟨ht1, hb1⟩ := hv.hdprops rs.1 hr1
    have ⟨ht2, hb2⟩ := hv.hdprops rs.2 hr2
    simp only [i', ht1, hb1, ht2, hb2, ↓reduceIte] at h1 h2
    obtain ⟨y1, hy1W, hr1', rfl⟩ := h1
    obtain ⟨y2, hy2W, hr2', heq⟩ := h2
    have hpeq : φ x y1 = φ x y2 := by
      have := congrArg Rat.num (Value.number.inj (Option.some.inj heq))
      simp at this; omega
    have hyEq := hφ_inj x y1 hy1W y2 hy2W hpeq
    subst hyEq
    exact hm.disjointData rs hrs x y1 ⟨hr1', hr2'⟩
  · -- funcData
    intro r hr x z1 z2 h1 h2
    have hdp : r ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append]
      left; left; left; right; exact hr
    have ⟨ht, hb⟩ := hv.hdprops r hdp
    simp only [i', ht, hb, ↓reduceIte] at h1 h2
    obtain ⟨y1, _, hr1, rfl⟩ := h1
    obtain ⟨y2, _, hr2, rfl⟩ := h2
    rw [hm.funcData r hr x y1 y2 hr1 hr2]
  · -- dataRanges (encoded original ranges + domRanges)
    intro rd' hrd' x z hz
    rcases List.mem_append.mp hrd' with h1 | h2
    · obtain ⟨rd, hrd, rfl⟩ := List.mem_map.mp h1
      have hdp : rd.1 ∈ p.allDataProps := by
        simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_map]
        left; left; left; left; left; left; right; exact ⟨rd, hrd, rfl⟩
      have hd : ∀ a ∈ atomsOfDataRange rd.2, a ∈ enc.atoms := fun a ha => by
        rw [hv.hatoms]
        simp only [Problem.allDataAtoms, Problem.allDataRanges, List.mem_eraseDups, List.mem_flatMap,
          List.mem_append, List.mem_map]
        exact ⟨rd.2, .inr ⟨rd, hrd, rfl⟩, ha⟩
      have ⟨ht, hb⟩ := hv.hdprops rd.1 hdp
      simp only [i', ht, hb, ↓reduceIte] at hz
      obtain ⟨y, hyW, hrel, rfl⟩ := hz
      exact (hdataHolds_enc x hyW hd).mpr (hm.dataRanges rd hrd x y hrel)
    · obtain ⟨dp, hdp, rfl⟩ := List.mem_map.mp h2
      have ⟨ht, hb⟩ := hv.hdprops dp hdp
      simp only [i', ht, hb, ↓reduceIte] at hz
      obtain ⟨y, hyW, _, rfl⟩ := hz
      exact (dataHolds_allSlotsDR_iff i' _ enc.totalSlots).mpr ⟨φ x y, hφ_bound x y hyW, rfl⟩
  · -- keys
    intro k' hk' x y hx hy hnx hny ho hd
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk'
    have hclsC : k.cls ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_map]
      right; left; right; exact ⟨k, hk, rfl⟩
    have hclsI : ∀ ind ∈ k.cls.individuals, ind ∈ p.allIndividuals := fun ind h => by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; left; right; exact ⟨k, hk, h⟩
    refine hm.keys k hk x y ((hconcAll k.cls hclsC hclsI x).mp hx)
      ((hconcAll k.cls hclsC hclsI y).mp hy) (hnamed_imp_i x hnx) (hnamed_imp_i y hny)
      (fun r hr => by
        obtain ⟨z, hnz, hxz, hyz⟩ := ho r hr
        exact ⟨z, hnamed_imp_i z hnz, hxz, hyz⟩)
      (fun dp hdp => ?_)
    have hdk : hasDataKeys = true := by
      simp only [hasDataKeys, Bool.not_eq_true']
      cases hall : p.keys.all (fun k0 => k0.dataProps.isEmpty)
      · rfl
      · have hem := List.all_eq_true.mp hall k hk
        cases hks : k.dataProps with
        | nil => rw [hks] at hdp; cases hdp
        | cons _ _ => rw [hks] at hem; cases hem
    have hdpAll : dp ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; right; exact ⟨k, hk, hdp⟩
    have ⟨ht, hb⟩ := hv.hdprops dp hdpAll
    obtain ⟨z, hzx, hzy⟩ := hd dp hdp
    simp only [i', ht, hb, ↓reduceIte] at hzx hzy
    obtain ⟨u1, hu1W, hrx, rfl⟩ := hzx
    obtain ⟨u2, hu2W, hry, heq⟩ := hzy
    have hphiEq := hφ_named_eq hdk hnx hny
    have hWEq := hW_named_eq hdk hnx hny
    have hu2W' : u2 ∈ W x := hWEq ▸ hu2W
    have hvalEq : φ x u1 = φ x u2 := by
      have h1 := congrArg Rat.num (Value.number.inj (Option.some.inj heq))
      simp only [Int.ofNat_eq_natCast, Rat.ofInt_num] at h1
      have h2 : φ x u1 = φ y u2 := by omega
      rw [hphiEq] at h2 ⊢
      exact h2
    have huEq := hφ_inj x u1 hu1W u2 hu2W' hvalEq
    subst huEq
    exact ⟨u1, hrx, hry⟩
  · -- classAssertions
    intro ac' hac'
    obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hac'
    have hcaC : ac.2 ∈ p.allConcepts := by
      simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_map]
      right; right; exact ⟨ac, hac, rfl⟩
    have hcaI : ∀ ind ∈ ac.2.individuals, ind ∈ p.allIndividuals := fun ind h => by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; right; exact ⟨ac, hac, List.mem_cons_of_mem _ h⟩
    have haI : ac.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; left; right; exact ⟨ac, hac, List.mem_cons_self ..⟩
    change holds i' (ind' ac.1) (enc.encodeConcept ac.2)
    rw [hind'_eq ac.1 haI]
    exact (hconcAll ac.2 hcaC hcaI _).mpr (hm.classAssertions ac hac)
  · -- objAssertions
    intro rab hrab
    have ha1 : rab.2.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rab, hrab, by simp⟩
    have ha2 : rab.2.2 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; left; right; exact ⟨rab, hrab, by simp⟩
    change i.objectProperties rab.1 (ind' rab.2.1) (ind' rab.2.2)
    rw [hind'_eq _ ha1, hind'_eq _ ha2]; exact hm.objAssertions rab hrab
  · -- negObjAssertions
    intro rab hrab
    have ha1 : rab.2.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rab, hrab, by simp⟩
    have ha2 : rab.2.2 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; left; right; exact ⟨rab, hrab, by simp⟩
    change ¬ i.objectProperties rab.1 (ind' rab.2.1) (ind' rab.2.2)
    rw [hind'_eq _ ha1, hind'_eq _ ha2]; exact hm.negObjAssertions rab hrab
  · -- sameInds
    intro ab hab
    have ha1 : ab.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; right; exact ⟨ab, hab, by simp⟩
    have ha2 : ab.2 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; left; right; exact ⟨ab, hab, by simp⟩
    change ind' ab.1 = ind' ab.2
    rw [hind'_eq _ ha1, hind'_eq _ ha2]; exact hm.sameInds ab hab
  · -- diffInds
    intro ab hab
    have ha1 : ab.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; right; exact ⟨ab, hab, by simp⟩
    have ha2 : ab.2 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      left; left; right; exact ⟨ab, hab, by simp⟩
    change ind' ab.1 ≠ ind' ab.2
    rw [hind'_eq _ ha1, hind'_eq _ ha2]; exact hm.diffInds ab hab
  · -- dataAssertions
    intro ral' hral'
    obtain ⟨ral, hral, rfl⟩ := List.mem_map.mp hral'
    have hdp : ral.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_map]
      left; right; exact ⟨ral, hral, rfl⟩
    have haI : ral.2.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_map]
      left; right; exact ⟨ral, hral, rfl⟩
    have hl : ral.2.2 ∈ enc.lits := by
      rw [hv.hlits]
      simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_map]
      left; right; exact ⟨ral, hral, rfl⟩
    have ⟨ht, hb⟩ := hv.hdprops ral.1 hdp
    obtain ⟨v, hvMem, hdl⟩ := decodeLiteral_mem_litVals hv hl
    have horig := hm.dataAssertions ral hral
    rw [source.literal _ hl v hdl] at horig
    simp only [i', ht, hb, ↓reduceIte, WiderEncoding.encodeLiteral, hdl, decodeLiteral_natLit,
      hind'_eq _ haI]
    exact ⟨source.value v, hW_lit _ v hvMem, horig, by rw [hφ_lit _ v hvMem]⟩
  · -- negDataAssertions
    intro ral' hral'
    obtain ⟨ral, hral, rfl⟩ := List.mem_map.mp hral'
    have hdp : ral.1 ∈ p.allDataProps := by
      simp only [Problem.allDataProps, List.mem_eraseDups, List.mem_append, List.mem_map]
      right; exact ⟨ral, hral, rfl⟩
    have haI : ral.2.1 ∈ p.allIndividuals := by
      simp only [Problem.allIndividuals, List.mem_eraseDups, List.mem_append, List.mem_map]
      right; exact ⟨ral, hral, rfl⟩
    have hl : ral.2.2 ∈ enc.lits := by
      rw [hv.hlits]
      simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append, List.mem_map]
      right; exact ⟨ral, hral, rfl⟩
    have ⟨ht, hb⟩ := hv.hdprops ral.1 hdp
    obtain ⟨v, hvMem, hdl⟩ := decodeLiteral_mem_litVals hv hl
    have horig := hm.negDataAssertions ral hral
    rw [source.literal _ hl v hdl] at horig
    simp only [i', ht, hb, ↓reduceIte, WiderEncoding.encodeLiteral, hdl, decodeLiteral_natLit,
      hind'_eq _ haI]
    rintro ⟨y, hyW, hrel, heq⟩
    have hpeq : φ (i.individuals ral.2.1) y = idxOfList enc.litVals v := by
      have := congrArg Rat.num (Value.number.inj (Option.some.inj heq))
      simp at this; omega
    have hyEq := hφ_inj _ y hyW (source.value v) (hW_lit _ v hvMem)
      (hpeq.trans (hφ_lit _ v hvMem).symm)
    subst hyEq
    exact horig hrel

private theorem encodeWiderData_sat_of_source {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) {dm : DatatypeMap} (i : Interpretation dm)
    (source : enc.Source i) (hm : p.Models i) {x₀ : i.Object}
    (hx₀ : holds i x₀ p.root) : (enc.encodeProblem p).Sat := by
  obtain ⟨i', hm', _, _, hroot⟩ := encodeWiderData_models_of_source hv i source hm
  obtain ⟨x', hx'⟩ := hroot x₀ hx₀
  exact ⟨i', hm', x', hx'⟩

/-! ### 6. Equisatisfiability theorem and composed verified decision adapter -/

private def standardSource {p : Problem} {enc : WiderEncoding} (hv : ValidEncoding p enc)
    (i : Interpretation datatypeMap) : enc.Source i where
  value := i.embedValue
  injective := i.embedValue_injective
  literal l _ v hl := i.lexicalAgreement l v hl
  evalLiteral v _ _ hd := evalWiderDataRange_iff (validEncoding_dataRange_wider hv hd) i v
  coverSmall hadm hlt ha y hy := sampleWiderCell_complete_of_lt hadm hlt ha i y hy

private theorem encodeWiderData_sat_mpr {p : Problem} {enc : WiderEncoding}
    (hv : ValidEncoding p enc) (hsat : p.Sat) : (enc.encodeProblem p).Sat := by
  obtain ⟨i, hm, x₀, hx₀⟩ := hsat
  exact encodeWiderData_sat_of_source hv i (standardSource hv i) hm hx₀

theorem WiderEncoding.encode_of_source {p : Problem} {enc : WiderEncoding}
    (h : buildWiderEncoding p = some enc) {dm : DatatypeMap}
    (i : Interpretation dm) (source : enc.Source i)
    (hm : p.Models i) {x : i.Object} (hx : holds i x p.root) : (enc.encodeProblem p).Sat :=
  encodeWiderData_sat_of_source (buildWiderEncoding_valid h) i source hm hx

theorem WiderEncoding.atom_admitted {p : Problem} {enc : WiderEncoding}
    (h : buildWiderEncoding p = some enc) {a : DataRange} (ha : a ∈ enc.atoms) :
    isWiderExactAtom a = true :=
  validEncoding_atoms_wider (buildWiderEncoding_valid h) a ha

theorem WiderEncoding.literal_decoded {p : Problem} {enc : WiderEncoding}
    (h : buildWiderEncoding p = some enc) {v : Value} (hv : v ∈ enc.litVals) :
    ∃ l ∈ enc.lits, decodeLiteral l = some v :=
  (mem_litVals_iff (buildWiderEncoding_valid h) v).mp hv

theorem encodeWiderData_sat_iff {p p' : Problem} (h : encodeWiderData p = some p') :
    p'.Sat ↔ p.Sat := by
  simp only [encodeWiderData_eq_spec, Option.map_eq_some_iff] at h
  obtain ⟨enc, henc, rfl⟩ := h
  have hv := buildWiderEncoding_valid henc
  exact ⟨encodeWiderData_sat_mp hv, encodeWiderData_sat_mpr hv⟩

theorem encodeWiderData_models_iff {p p' : Problem} (h : encodeWiderData p = some p') :
    (∃ i : Interpretation datatypeMap, p'.Models i) ↔
    (∃ i : Interpretation datatypeMap, p.Models i) := by
  simp only [encodeWiderData_eq_spec, Option.map_eq_some_iff] at h
  obtain ⟨enc, henc, rfl⟩ := h
  have hv := buildWiderEncoding_valid henc
  constructor
  · rintro ⟨i', hm'⟩
    exact ⟨decodeInterp i' enc (standardTarget hv),
      encodeWiderData_models_with_target hv (standardTarget hv) i' hm'⟩
  · rintro ⟨i, hm⟩
    obtain ⟨i', hm', _⟩ := encodeWiderData_models_of_source hv i (standardSource hv i) hm
    exact ⟨i', hm'⟩

theorem encodeWiderData_entails_unsat_iff {p p' : Problem} (h : encodeWiderData p = some p') (a : IRI) :
    (∀ i : Interpretation datatypeMap, p'.Models i → ∀ x, ¬ i.classes a x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, ¬ i.classes a x) := by
  simp only [encodeWiderData_eq_spec, Option.map_eq_some_iff] at h
  obtain ⟨enc, henc, rfl⟩ := h
  have hv := buildWiderEncoding_valid henc
  constructor
  · intro h' i hm x hx
    obtain ⟨i', hm', hex, _⟩ := encodeWiderData_models_of_source hv i (standardSource hv i) hm
    obtain ⟨x', hx'⟩ := (hex a).mpr ⟨x, hx⟩
    exact h' i' hm' x' hx'
  · intro h0 i' hm' x' hx'
    exact h0 (decodeInterp i' enc (standardTarget hv))
      (encodeWiderData_models_with_target hv (standardTarget hv) i' hm') x' hx'

theorem encodeWiderData_entails_subClass_iff {p p' : Problem} (h : encodeWiderData p = some p')
    (a b : IRI) :
    (∀ i : Interpretation datatypeMap, p'.Models i → ∀ x, i.classes a x → i.classes b x) ↔
    (∀ i : Interpretation datatypeMap, p.Models i → ∀ x, i.classes a x → i.classes b x) := by
  simp only [encodeWiderData_eq_spec, Option.map_eq_some_iff] at h
  obtain ⟨enc, henc, rfl⟩ := h
  have hv := buildWiderEncoding_valid henc
  constructor
  · intro h' i hm
    obtain ⟨i', hm', _, hsub, _⟩ := encodeWiderData_models_of_source hv i (standardSource hv i) hm
    exact (hsub a b).mp (h' i' hm')
  · intro h0 i' hm'
    exact h0 (decodeInterp i' enc (standardTarget hv))
      (encodeWiderData_models_with_target hv (standardTarget hv) i' hm')

theorem intIntervalDR_isSROIQD (lo hi : Nat) : (intIntervalDR lo hi).isSROIQD = true := by
  simp only [intIntervalDR, DataRange.isSROIQD, isExactAtomicDataRange, isOrderIntFacet,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨by decide, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · simp [isNumericFacetBound, decodeLiteral_natLit]
  · simp [isNumericFacetBound, decodeLiteral_natLit]

theorem intIntervalsDR_isSROIQD (ivs : List (Nat × Nat)) : (intIntervalsDR ivs).isSROIQD = true := by
  induction ivs with
  | nil => decide
  | cons p rest ih =>
    cases rest with
    | nil => exact intIntervalDR_isSROIQD p.1 p.2
    | cons q qs =>
      simp only [intIntervalsDR, DataRange.isSROIQD_union, Bool.and_eq_true]
      exact ⟨intIntervalDR_isSROIQD p.1 p.2, ih⟩

theorem allSlotsDR_isSROIQD (totalSlots : Nat) : (allSlotsDR totalSlots).isSROIQD = true := by
  unfold allSlotsDR
  split
  · decide
  · exact intIntervalDR_isSROIQD 0 (totalSlots - 1)

theorem encodeDataRange_isSROIQD (enc : WiderEncoding) (d : DataRange) :
    (enc.encodeDataRange d).isSROIQD = true :=
  intIntervalsDR_isSROIQD _

theorem encodeLiteral_isSome (enc : WiderEncoding) (l : Literal) :
    (decodeLiteral (enc.encodeLiteral l)).isSome = true := by
  unfold WiderEncoding.encodeLiteral
  cases decodeLiteral l <;> simp [decodeLiteral_natLit]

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

theorem decideWiderProblem_iff {p : Problem} {b : Bool}
    (h : decideWiderProblem? p = Option.some b) :
    b = true ↔ p.Sat := by
  simp only [decideWiderProblem?, Option.bind_eq_some_iff] at h
  obtain ⟨p1, hp1, q, hq, rank, _, hb⟩ := h
  split at hb
  · rename_i hadmit
    cases hb
    exact (decideSROIQDWithTopBool_iff hadmit).trans
      (q.lowerAllTopRoleAxioms_sat_iff.trans
        ((encodeWiderData_sat_iff hq).trans
          ((lowerTopData_sat_iff hp1).trans p.lowerBottom_sat_iff)))
  · contradiction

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

theorem decideRankedWithWiderDataRanges_iff {o : Ontology} {b : Bool}
    (h : decideRankedWithWiderDataRanges? o = Option.some b) :
    b = true ↔ Satisfiable datatypeMap o := by
  simp only [decideRankedWithWiderDataRanges?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨defs, p⟩, hnorm, hrest⟩ := h
  split at hrest
  · rename_i hroot
    let fast :=
      let q := p.lowerAllTopRoleAxioms
      (findRank q.rules q.chains).bind fun rank =>
        if h : q.isSROIQDWithTop rank = true then
          Option.some (decideSROIQDWithTopBool h)
        else none
    cases hfast : fast with
    | some bf =>
      have hbf : bf = b := by simpa [fast, hfast] using hrest
      subst hbf
      simp only [fast, Option.bind_eq_some_iff] at hfast
      obtain ⟨rank, _, hb⟩ := hfast
      split at hb
      · rename_i hadmit
        cases hb
        exact (decideSROIQDWithTopBool_iff hadmit).trans
          (p.lowerAllTopRoleAxioms_sat_iff.trans
            ((Normalize.normalizeWithDefs_sat_iff hnorm).trans
              (satisfiable_iff_sat p hroot.1)).symm)
      · contradiction
    | none =>
      have hw : decideWiderProblem? p = Option.some b := by simpa [fast, hfast] using hrest
      exact (decideWiderProblem_iff hw).trans
        ((Normalize.normalizeWithDefs_sat_iff hnorm).trans
          (satisfiable_iff_sat p hroot.1)).symm
  · contradiction

/-- Try the ranked solver, universal grounding, then certified object-role bounds. -/
def decideWithWiderDataRanges? (o : Ontology) : Option Bool :=
  decideRankedWithWiderDataRanges? o <|> OWLUniversal.decideUniversalOntology? o <|>
    ObjectRoleBounds.decideObjectHierarchy? o

theorem decideWithWiderDataRanges_iff {o : Ontology} {b : Bool}
    (h : decideWithWiderDataRanges? o = some b) : b = true ↔ Satisfiable datatypeMap o := by
  cases hr : decideRankedWithWiderDataRanges? o with
  | none =>
    cases hu : OWLUniversal.decideUniversalOntology? o with
    | none => exact ObjectRoleBounds.decideObjectHierarchy_iff (by simpa [decideWithWiderDataRanges?, hr, hu] using h)
    | some v =>
      have he : v = b := by simpa [decideWithWiderDataRanges?, hr, hu] using h
      exact he ▸ OWLUniversal.decideUniversalOntology_iff hu
  | some br =>
    have he : br = b := by simpa [decideWithWiderDataRanges?, hr] using h
    subst br
    exact decideRankedWithWiderDataRanges_iff hr

theorem decideWithWiderDataRanges_unsat_iff {o : Ontology} {b : Bool}
    (h : decideWithWiderDataRanges? o = Option.some b) :
    b = false ↔ ¬ Satisfiable datatypeMap o := by
  rw [← decideWithWiderDataRanges_iff h]
  cases b <;> simp

theorem decideWithWiderDataRanges_extends_topRoleAxioms {o : Ontology} {b : Bool}
    (h : decideWithTopRoleAxioms? o = Option.some b) :
    decideWithWiderDataRanges? o = Option.some b := by
  simp only [decideWithTopRoleAxioms?, Option.bind_eq_some_iff] at h
  obtain ⟨⟨defs, p⟩, hnorm, hrest⟩ := h
  split at hrest
  · rename_i hroot
    simp only [Option.bind_eq_some_iff] at hrest
    obtain ⟨rank, hrank, hb⟩ := hrest
    split at hb
    · rename_i hadmit
      cases hb
      dsimp only at hroot
      simp [decideWithWiderDataRanges?, decideRankedWithWiderDataRanges?, hnorm, hroot, hrank, hadmit]
    · contradiction
  · contradiction

#print axioms decodeLiteral_natLit
#print axioms dataHolds_intIntervalDR_iff
#print axioms encodeWiderData_sat_iff
#print axioms decideWithWiderDataRanges_iff
#print axioms decideWithWiderDataRanges_unsat_iff
#print axioms decideWithWiderDataRanges_extends_topRoleAxioms


end Sabrina.OWL2.SROIQD.Termination.WiderData
