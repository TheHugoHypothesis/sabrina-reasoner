import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward
import Proofs.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Reverse

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataReduction.Forward`. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.RoleChains (findRank)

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
