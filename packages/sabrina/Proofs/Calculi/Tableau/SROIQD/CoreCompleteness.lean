import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness
import Proofs.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Calculi.Tableau.SROIQD.Search.Propose

/-! Proofs about `Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole RoleTheory)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)

private theorem coreClassIRI_ne {r : IRI} (h : isCoreClassIRI r = true) :
    r ≠ thing ∧ r ≠ nothing := by
  simp only [isCoreClassIRI, Bool.and_eq_true, bne_iff_ne] at h; exact h

private theorem coreObjPropIRI_ne {r : IRI} (h : isCoreObjPropIRI r = true) :
    r ≠ topObjectProperty ∧ r ≠ bottomObjectProperty := by
  simp only [isCoreObjPropIRI, Bool.and_eq_true, bne_iff_ne] at h; exact h

theorem Concept.isCore_dual (c : Concept) : c.dual.isCore = c.isCore := by
  induction c with
  | min n _ _ | dataMin n _ _ => cases n <;> rfl
  | _ => simp_all [Concept.dual, Concept.isCore]

private theorem holdsOriented_toCoreInterpretation (s : Branch) (h0 : 0 ∈ s.support)
    {r : OrientedRole} (hr : isCoreObjPropIRI r.1 = true)
    (x y : {n : Nat // n ∈ s.support}) :
    holdsOriented (s.toCoreInterpretation h0) r x y ↔ s.edge r x.val y.val = true := by
  have ⟨hne1, hne2⟩ := coreObjPropIRI_ne hr
  rcases r with ⟨rn, _ | _⟩
  · simp [holdsOriented, Branch.edge, hne1, hne2]
  · simp [holdsOriented, Branch.edge, hne1, hne2]

/-- Truth lemma for open saturated tableau branches: every core concept label
    `(x, c) ∈ s.labels` holds at `x` in the canonical interpretation
    `s.toCoreInterpretation`. -/
theorem core_saturated_holds {p : Problem} {s : Branch}
    (hcf : s.CoreClashFree) (hsat : s.CoreSaturated p)
    (x : {n : Nat // n ∈ s.support}) {c : Concept}
    (hcore : c.isCore = true) (hl : (x.val, c) ∈ s.labels) :
    holds (s.toCoreInterpretation (Branch.label_support hsat.root)) x c := by
  let h0 := Branch.label_support hsat.root
  induction c generalizing x with
  | top => trivial
  | bottom => exact False.elim (hcf.noBottom x.val hl)
  | lit name sign =>
    simp only [Concept.isCore] at hcore
    have ⟨hne1, hne2⟩ := coreClassIRI_ne hcore
    cases sign with
    | true =>
      simp only [holds, hne1, hne2, ↓reduceIte]
      exact hl
    | false =>
      simp only [holds, hne1, hne2, ↓reduceIte]
      exact fun hpos => hcf.noLitClash x.val name hpos hl
  | conj a b iha ihb =>
    simp only [Concept.isCore, Bool.and_eq_true] at hcore
    obtain ⟨hla, hlb⟩ := hsat.conj x.val a b hl
    exact ⟨iha x hcore.1 hla, ihb x hcore.2 hlb⟩
  | disj a b iha ihb =>
    simp only [Concept.isCore, Bool.and_eq_true] at hcore
    rcases hsat.disj x.val a b hl with hla | hlb
    · exact Or.inl (iha x hcore.1 hla)
    · exact Or.inr (ihb x hcore.2 hlb)
  | some r body ih =>
    simp only [Concept.isCore, Bool.and_eq_true] at hcore
    obtain ⟨y, hedge, hly⟩ := hsat.some x.val r body hl
    have hy : y ∈ s.support := Branch.label_support hly
    exact ⟨⟨y, hy⟩,
      (holdsOriented_toCoreInterpretation s h0 hcore.1 x ⟨y, hy⟩).mpr hedge,
      ih ⟨y, hy⟩ hcore.2 hly⟩
  | all r body ih =>
    simp only [Concept.isCore, Bool.and_eq_true] at hcore
    intro y hxy
    have hedge : s.edge r x.val y.val = true :=
      (holdsOriented_toCoreInterpretation s h0 hcore.1 x y).mp hxy
    exact ih y hcore.2 (hsat.all x.val r body hl y.val hedge)
  | nom _ _ | self _ _ | min _ _ _ | max _ _ _
  | dataSome _ _ | dataAll _ _ | dataValue _ _ _ | dataMin _ _ _ | dataMax _ _ _ =>
    simp [Concept.isCore] at hcore

/-- Model construction theorem for the `ALCHI` core: every open (`CoreClashFree`),
    saturated (`CoreSaturated`) tableau branch for a core problem `p` yields a
    genuine OWL 2 Direct Semantics model of `p`. -/
theorem core_saturated_sat {p : Problem} {s : Branch}
    (hp : p.isCore = true) (hcf : s.CoreClashFree) (hsat : s.CoreSaturated p) :
    p.Sat := by
  simp only [Problem.isCore, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrootC, htboxC⟩, hrulesC⟩, hchains⟩, hrefl⟩, hirrefl⟩,
    hasym⟩, hdisj⟩, hsubD⟩, hdisjD⟩, hfuncD⟩, hdr⟩, hkeys⟩, hca⟩, hoa⟩, hnoa⟩,
    hsame⟩, hdiff⟩, hda⟩, hnda⟩
  let h0 : 0 ∈ s.support := Branch.label_support hsat.root
  let i := s.toCoreInterpretation h0
  refine ⟨i, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨0, h0⟩, core_saturated_holds hcf hsat ⟨0, h0⟩ hrootC hsat.root⟩
  · -- tbox
    intro q hq x hsub
    have ⟨hsubC, hsupC⟩ := htboxC q hq
    rcases hsat.tbox q hq x.val x.property with hdual | hsup
    · have hdualC : q.sub.dual.isCore = true := (Concept.isCore_dual q.sub).trans hsubC
      have hnot := (holds_dual i x q.sub).mp (core_saturated_holds hcf hsat x hdualC hdual)
      exact False.elim (hnot hsub)
    · exact core_saturated_holds hcf hsat x hsupC hsup
  · -- rules
    intro ⟨r, t⟩ hrt x y hxy
    have ⟨hrC, htC⟩ := hrulesC (r, t) hrt
    have hedge := (holdsOriented_toCoreInterpretation s h0 hrC x y).mp hxy
    exact (holdsOriented_toCoreInterpretation s h0 htC x y).mpr (hsat.rules r t hrt x.val y.val hedge)
  · intro c hc; exact False.elim (List.not_mem_nil (hchains ▸ hc))
  · intro r hr; exact False.elim (List.not_mem_nil (hrefl ▸ hr))
  · intro r hr; exact False.elim (List.not_mem_nil (hirrefl ▸ hr))
  · intro r hr; exact False.elim (List.not_mem_nil (hasym ▸ hr))
  · intro rs hrs; exact False.elim (List.not_mem_nil (hdisj ▸ hrs))
  · intro rs hrs; exact False.elim (List.not_mem_nil (hsubD ▸ hrs))
  · intro rs hrs; exact False.elim (List.not_mem_nil (hdisjD ▸ hrs))
  · intro dp hdp; exact False.elim (List.not_mem_nil (hfuncD ▸ hdp))
  · intro dr hdr'; exact False.elim (List.not_mem_nil (hdr ▸ hdr'))
  · intro k hk; exact False.elim (List.not_mem_nil (hkeys ▸ hk))
  · intro ac hac; exact False.elim (List.not_mem_nil (hca ▸ hac))
  · intro rab hrab; exact False.elim (List.not_mem_nil (hoa ▸ hrab))
  · intro rab hrab; exact False.elim (List.not_mem_nil (hnoa ▸ hrab))
  · intro ab hab; exact False.elim (List.not_mem_nil (hsame ▸ hab))
  · intro ab hab; exact False.elim (List.not_mem_nil (hdiff ▸ hab))
  · intro ral hral; exact False.elim (List.not_mem_nil (hda ▸ hral))
  · intro ral hral; exact False.elim (List.not_mem_nil (hnda ▸ hral))

/-- Contrapositive of model construction: no unsatisfiable core problem can have
    a clash-free saturated branch. -/
theorem core_unsat_clashes {p : Problem} {s : Branch}
    (hp : p.isCore = true) (hunsat : ¬ p.Sat) (hsat : s.CoreSaturated p) :
    ¬ s.CoreClashFree :=
  fun hcf => hunsat (core_saturated_sat hp hcf hsat)

/-- Soundness of `CoreRefutation`: if a branch has a closed refutation tree,
    it is unsatisfiable. -/
theorem coreRefutation_sound {p : Problem} {s : Branch}
    (href : CoreRefutation p s) : ¬ s.Sat p := by
  induction href with
  | step t _ ih =>
    intro hsat
    obtain ⟨b, hb, hsatB⟩ := t.preserves hsat
    exact ih b hb hsatB

/-- Every bounded `checkClosed` certificate induces a budget-independent
    `CoreRefutation`. -/
theorem checkClosed_to_coreRefutation {p : Problem} {maxNodes depth : Nat} {s : Branch}
    (h : checkClosed p maxNodes depth s = true) : CoreRefutation p s := by
  induction depth generalizing s with
  | zero => cases h
  | succ d ih =>
    simp only [checkClosed] at h
    split at h
    · contradiction
    · rename_i t _
      exact .step t fun b hb => ih (List.all_eq_true.mp h b hb)

/-- Complete dichotomy for any budget-independent core tableau derivation:
    either `p` is satisfiable (`p.Sat`) or `s` has a finite closed tableau
    refutation (`CoreRefutation p s`). -/
theorem coreDerivation_dichotomy {p : Problem} {s : Branch}
    (hp : p.isCore = true) (hd : CoreDerivation p s) :
    p.Sat ∨ CoreRefutation p s := by
  induction hd with
  | saturated hcf hsat =>
    exact Or.inl (core_saturated_sat hp hcf hsat)
  | step t _ ih =>
    by_cases hsat : p.Sat
    · exact Or.inl hsat
    · exact Or.inr (.step t fun b hb => (ih b hb).resolve_left hsat)

/-- Refutation completeness for the core tableau calculus: for any unsatisfiable
    core problem `p` (`¬ p.Sat`), every saturated tableau derivation from `s`
    yields a closed tableau refutation `CoreRefutation p s`. -/
theorem coreDerivation_refutation_complete {p : Problem} {s : Branch}
    (hp : p.isCore = true) (hd : CoreDerivation p s) (hunsat : ¬ p.Sat) :
    CoreRefutation p s :=
  (coreDerivation_dichotomy hp hd).resolve_left hunsat

/-- Exact equivalence between unsatisfiability (`¬ p.Sat`) and existence of a
    closed tableau refutation from the initial branch of a core problem. -/
theorem coreDerivation_unsat_iff_refutation {p : Problem} {s0 : Branch}
    (hp : p.isCore = true) (hinit : initial p = some s0) (hd : CoreDerivation p s0) :
    ¬ p.Sat ↔ CoreRefutation p s0 :=
  ⟨coreDerivation_refutation_complete hp hd,
   fun href hsat => coreRefutation_sound href (initial_sat hinit hsat)⟩

theorem Concept.isOrdinary_dual (c : Concept) : c.dual.isOrdinary = c.isOrdinary := by
  induction c with
  | min n _ _ | dataMin n _ _ => cases n <;> simp [Concept.dual, Concept.isOrdinary]
  | _ => simp_all [Concept.dual, Concept.isOrdinary]

private theorem holdsOriented_toSROIQDInterpretation (s : Branch) (h0 : 0 ∈ s.support)
    {r : OrientedRole} (hr : isCoreObjPropIRI r.1 = true)
    (x y : {n : Nat // n ∈ s.support}) :
    holdsOriented (s.toSROIQDInterpretation h0) r x y ↔ s.edge r x.val y.val = true := by
  have ⟨hne1, hne2⟩ := coreObjPropIRI_ne hr
  rcases r with ⟨rn, _ | _⟩
  · simp [holdsOriented, Branch.edge, hne1, hne2]
  · simp [holdsOriented, Branch.edge, hne1, hne2]

/-- Simultaneous positive and dual Truth Lemma across all 16 `SROIQ(D)` concept
    constructors for an open (`CoreClashFree`), saturated (`SROIQDSaturated`)
    tableau branch `s`. -/
theorem sroiqd_saturated_holds_pair {p : Problem} {s : Branch}
    (hcf : s.CoreClashFree) (hsat : s.SROIQDSaturated p)
    {c : Concept} (hord : c.isOrdinary = true) :
    (∀ x : {n : Nat // n ∈ s.support},
      (x.val, c) ∈ s.labels →
      holds (s.toSROIQDInterpretation (Branch.label_support hsat.root)) x c) ∧
    (∀ x : {n : Nat // n ∈ s.support},
      (x.val, c.dual) ∈ s.labels →
      ¬ holds (s.toSROIQDInterpretation (Branch.label_support hsat.root)) x c) := by
  let h0 := Branch.label_support hsat.root
  let i := s.toSROIQDInterpretation h0
  induction c with
  | top =>
    exact ⟨fun _ _ => trivial, fun x hl _ => hcf.noBottom x.val hl⟩
  | bottom =>
    exact ⟨fun x hl => False.elim (hcf.noBottom x.val hl), fun _ _ h => h⟩
  | lit name sign =>
    simp only [Concept.isOrdinary] at hord
    have ⟨hne1, hne2⟩ := coreClassIRI_ne hord
    cases sign with
    | true =>
      refine ⟨fun x hl => ?_, fun x hl hpos => ?_⟩
      · simp only [holds, hne1, hne2, ↓reduceIte]; exact hl
      · simp only [holds, hne1, hne2, ↓reduceIte] at hpos
        exact hcf.noLitClash x.val name hpos hl
    | false =>
      refine ⟨fun x hl hpos => ?_, fun x hl hneg => ?_⟩
      · simp only [hne1, hne2, ↓reduceIte] at hpos
        exact hcf.noLitClash x.val name hpos hl
      · apply hneg
        simp only [hne1, hne2, ↓reduceIte]; exact hl
  | nom ind sign =>
    cases sign with
    | true =>
      exact ⟨fun x hl => hsat.nomPos x ind hl, fun x hl hpos => hsat.nomNeg x ind hl hpos⟩
    | false =>
      exact ⟨fun x hl => hsat.nomNeg x ind hl, fun x hl hneg => hneg (hsat.nomPos x ind hl)⟩
  | self r sign =>
    simp only [Concept.isOrdinary] at hord
    cases sign with
    | true =>
      refine ⟨fun x hl => ?_, fun x hl hpos => ?_⟩
      · exact (holdsOriented_toSROIQDInterpretation s h0 hord x x).mpr (hsat.selfPos x.val r hl)
      · have he := (holdsOriented_toSROIQDInterpretation s h0 hord x x).mp hpos
        rw [hsat.selfNeg x.val r hl] at he; cases he
    | false =>
      refine ⟨fun x hl hpos => ?_, fun x hl hneg => ?_⟩
      · have he := (holdsOriented_toSROIQDInterpretation s h0 hord x x).mp hpos
        rw [hsat.selfNeg x.val r hl] at he; cases he
      · exact hneg ((holdsOriented_toSROIQDInterpretation s h0 hord x x).mpr (hsat.selfPos x.val r hl))
  | conj a b iha ihb =>
    simp only [Concept.isOrdinary, Bool.and_eq_true] at hord
    have ⟨ha1, ha2⟩ := iha hord.1
    have ⟨hb1, hb2⟩ := ihb hord.2
    refine ⟨fun x hl => ?_, fun x hl ⟨ha, hb⟩ => ?_⟩
    · obtain ⟨hla, hlb⟩ := hsat.conj x.val a b hl
      exact ⟨ha1 x hla, hb1 x hlb⟩
    · rcases hsat.disj x.val a.dual b.dual hl with hla | hlb
      · exact ha2 x hla ha
      · exact hb2 x hlb hb
  | disj a b iha ihb =>
    simp only [Concept.isOrdinary, Bool.and_eq_true] at hord
    have ⟨ha1, ha2⟩ := iha hord.1
    have ⟨hb1, hb2⟩ := ihb hord.2
    refine ⟨fun x hl => ?_, fun x hl hdisj => ?_⟩
    · rcases hsat.disj x.val a b hl with hla | hlb
      · exact Or.inl (ha1 x hla)
      · exact Or.inr (hb1 x hlb)
    · obtain ⟨hla, hlb⟩ := hsat.conj x.val a.dual b.dual hl
      rcases hdisj with ha | hb
      · exact ha2 x hla ha
      · exact hb2 x hlb hb
  | some r body ih =>
    simp only [Concept.isOrdinary, Bool.and_eq_true] at hord
    have ⟨hb1, hb2⟩ := ih hord.2
    refine ⟨fun x hl => ?_, fun x hl ⟨y, hxy, hy⟩ => ?_⟩
    · obtain ⟨y, hedge, hly⟩ := hsat.some x.val r body hl
      have hy : y ∈ s.support := Branch.label_support hly
      exact ⟨⟨y, hy⟩,
        (holdsOriented_toSROIQDInterpretation s h0 hord.1 x ⟨y, hy⟩).mpr hedge,
        hb1 ⟨y, hy⟩ hly⟩
    · have hedge := (holdsOriented_toSROIQDInterpretation s h0 hord.1 x y).mp hxy
      exact hb2 y (hsat.all x.val r body.dual hl y.val hedge) hy
  | all r body ih =>
    simp only [Concept.isOrdinary, Bool.and_eq_true] at hord
    have ⟨hb1, hb2⟩ := ih hord.2
    refine ⟨fun x hl y hxy => ?_, fun x hl hall => ?_⟩
    · have hedge := (holdsOriented_toSROIQDInterpretation s h0 hord.1 x y).mp hxy
      exact hb1 y (hsat.all x.val r body hl y.val hedge)
    · obtain ⟨y, hedge, hly⟩ := hsat.some x.val r body.dual hl
      have hy : y ∈ s.support := Branch.label_support hly
      have hxy := (holdsOriented_toSROIQDInterpretation s h0 hord.1 x ⟨y, hy⟩).mpr hedge
      exact hb2 ⟨y, hy⟩ hly (hall ⟨y, hy⟩ hxy)
  | min n r body ih =>
    simp only [Concept.isOrdinary, Bool.and_eq_true] at hord
    have ⟨hb1, hb2⟩ := ih hord.2
    refine ⟨fun x hl => ?_, fun x hl hmin => ?_⟩
    · obtain ⟨ys, hlen, hnd, hq⟩ := hsat.min x n r body hl
      refine ⟨ys, hlen, hnd, fun y hy => ?_⟩
      have ⟨he, hly⟩ := hq y hy
      exact ⟨(holdsOriented_toSROIQDInterpretation s h0 hord.1 x y).mpr he, hb1 y hly⟩
    · cases n with
      | zero =>
        obtain ⟨hbot, _⟩ := hsat.conj x.val .bottom (.min 0 r body) hl
        exact hcf.noBottom x.val hbot
      | succ m =>
        obtain ⟨ys, hlen, hnd, hq⟩ := hmin
        apply hsat.maxBound x m r body hl
        refine ⟨ys, hlen, hnd, fun y hy => ?_⟩
        have ⟨hxy, hyb⟩ := hq y hy
        have hedge := (holdsOriented_toSROIQDInterpretation s h0 hord.1 x y).mp hxy
        rcases hsat.maxQual x y m r body hl hedge with hly | hldual
        · exact ⟨hedge, hly⟩
        · exact False.elim (hb2 y hldual hyb)
  | max n r body ih =>
    simp only [Concept.isOrdinary, Bool.and_eq_true] at hord
    have ⟨hb1, hb2⟩ := ih hord.2
    refine ⟨fun x hl ⟨ys, hlen, hnd, hq⟩ => ?_, fun x hl hmax => ?_⟩
    · apply hsat.maxBound x n r body hl
      refine ⟨ys, hlen, hnd, fun y hy => ?_⟩
      have ⟨hxy, hyb⟩ := hq y hy
      have hedge := (holdsOriented_toSROIQDInterpretation s h0 hord.1 x y).mp hxy
      rcases hsat.maxQual x y n r body hl hedge with hly | hldual
      · exact ⟨hedge, hly⟩
      · exact False.elim (hb2 y hldual hyb)
    · obtain ⟨ys, hlen, hnd, hq⟩ := hsat.min x (n + 1) r body hl
      apply hmax
      refine ⟨ys, hlen, hnd, fun y hy => ?_⟩
      have ⟨he, hly⟩ := hq y hy
      exact ⟨(holdsOriented_toSROIQDInterpretation s h0 hord.1 x y).mpr he, hb1 y hly⟩
  | dataSome dp d =>
    refine ⟨fun x hl => hsat.dataSome x dp d hl, fun x hl ⟨y, hxy, hyd⟩ => ?_⟩
    exact hsat.dataAll x dp (.complement d) hl y hxy hyd
  | dataAll dp d =>
    refine ⟨fun x hl => hsat.dataAll x dp d hl, fun x hl hall => ?_⟩
    obtain ⟨y, hxy, hnot⟩ := hsat.dataSome x dp (.complement d) hl
    exact hnot (hall y hxy)
  | dataValue dp l sign =>
    cases sign with
    | true =>
      exact ⟨fun x hl => hsat.dataValuePos x dp l hl,
             fun x hl hpos => hsat.dataValueNeg x dp l hl hpos⟩
    | false =>
      exact ⟨fun x hl => hsat.dataValueNeg x dp l hl,
             fun x hl hneg => hneg (hsat.dataValuePos x dp l hl)⟩
  | dataMin n dp d =>
    refine ⟨fun x hl => hsat.dataMin x n dp d hl, fun x hl hmin => ?_⟩
    cases n with
    | zero =>
      obtain ⟨hbot, _⟩ := hsat.conj x.val .bottom (.dataMin 0 dp d) hl
      exact hcf.noBottom x.val hbot
    | succ m =>
      exact hsat.dataMax x m dp d hl hmin
  | dataMax n dp d =>
    refine ⟨fun x hl => hsat.dataMax x n dp d hl,
            fun x hl hmax => hmax (hsat.dataMin x (n + 1) dp d hl)⟩

/-- Positive Truth Lemma across all 16 `SROIQ(D)` concept constructors. -/
theorem sroiqd_saturated_holds {p : Problem} {s : Branch}
    (hcf : s.CoreClashFree) (hsat : s.SROIQDSaturated p)
    (x : {n : Nat // n ∈ s.support}) {c : Concept}
    (hord : c.isOrdinary = true) (hl : (x.val, c) ∈ s.labels) :
    holds (s.toSROIQDInterpretation (Branch.label_support hsat.root)) x c :=
  (sroiqd_saturated_holds_pair hcf hsat hord).1 x hl

/-- Full `SROIQ(D)` Model Construction Theorem:
    every open (`CoreClashFree`), saturated (`SROIQDSaturated`) tableau branch
    for an ordinary `SROIQ(D)` problem `p` constructs a genuine OWL 2 Direct
    Semantics model of `p`. -/
theorem sroiqd_saturated_sat {p : Problem} {s : Branch}
    (hp : p.isOrdinary = true) (hcf : s.CoreClashFree) (hsat : s.SROIQDSaturated p) :
    p.Sat := by
  simp only [Problem.isOrdinary, Bool.and_eq_true, List.all_eq_true] at hp
  rcases hp with ⟨⟨⟨hrootO, htboxO⟩, hrulesO⟩, hcaO⟩
  let h0 : 0 ∈ s.support := Branch.label_support hsat.root
  let i := s.toSROIQDInterpretation h0
  refine ⟨i, ⟨?_, ?_, hsat.chains, hsat.reflexive, hsat.irreflexive, hsat.asymmetric,
    hsat.disjoint, hsat.subData, hsat.disjointData, hsat.funcData, hsat.dataRanges,
    hsat.keys, ?_, hsat.objAssertions, hsat.negObjAssertions, hsat.sameInds,
    hsat.diffInds, hsat.dataAssertions, hsat.negDataAssertions⟩,
    ⟨0, h0⟩, sroiqd_saturated_holds hcf hsat ⟨0, h0⟩ hrootO hsat.root⟩
  · -- tbox
    intro q hq x hsub
    have ⟨hsubO, hsupO⟩ := htboxO q hq
    rcases hsat.tbox q hq x.val x.property with hdual | hsup
    · exact False.elim ((sroiqd_saturated_holds_pair hcf hsat hsubO).2 x hdual hsub)
    · exact sroiqd_saturated_holds hcf hsat x hsupO hsup
  · -- rules
    intro ⟨r, t⟩ hrt x y hxy
    have ⟨hrO, htO⟩ := hrulesO (r, t) hrt
    have hedge := (holdsOriented_toSROIQDInterpretation s h0 hrO x y).mp hxy
    exact (holdsOriented_toSROIQDInterpretation s h0 htO x y).mpr
      (hsat.rules r t hrt x.val y.val hedge)
  · -- classAssertions
    intro ⟨a, c⟩ hac
    exact sroiqd_saturated_holds hcf hsat (s.indNode h0 a) (hcaO (a, c) hac)
      (hsat.classAssertions (a, c) hac)

/-- Complete model-or-refutation dichotomy for any budget-independent full
    `SROIQ(D)` tableau derivation. -/
theorem sroiqdDerivation_dichotomy {p : Problem} {s : Branch}
    (hp : p.isOrdinary = true) (hd : SROIQDDerivation p s) :
    p.Sat ∨ CoreRefutation p s := by
  induction hd with
  | saturated hcf hsat =>
    exact Or.inl (sroiqd_saturated_sat hp hcf hsat)
  | step t _ ih =>
    by_cases hsat : p.Sat
    · exact Or.inl hsat
    · exact Or.inr (.step t fun b hb => (ih b hb).resolve_left hsat)

/-- Refutation completeness for the full `SROIQ(D)` tableau calculus:
    every unsatisfiable `SROIQ(D)` problem (`¬ p.Sat`) with a saturated
    tableau derivation from `s` produces a closed finite refutation tree
    `CoreRefutation p s`. -/
theorem sroiqdDerivation_refutation_complete {p : Problem} {s : Branch}
    (hp : p.isOrdinary = true) (hd : SROIQDDerivation p s) (hunsat : ¬ p.Sat) :
    CoreRefutation p s :=
  (sroiqdDerivation_dichotomy hp hd).resolve_left hunsat

/-- Exact equivalence between unsatisfiability (`¬ p.Sat`) and existence of a
    closed tableau refutation from the initial branch of a full `SROIQ(D)` problem. -/
theorem sroiqdDerivation_unsat_iff_refutation {p : Problem} {s0 : Branch}
    (hp : p.isOrdinary = true) (hinit : initial p = some s0) (hd : SROIQDDerivation p s0) :
    ¬ p.Sat ↔ CoreRefutation p s0 :=
  ⟨sroiqdDerivation_refutation_complete hp hd,
   fun href hsat => coreRefutation_sound href (initial_sat hinit hsat)⟩

end Sabrina.OWL2.SROIQD
