import Sabrina.Calculi.Saturation.Horn.Canonical.DisjointPartialAPI
import Proofs.Calculi.Saturation.Horn.Canonical.DisjointPartial

/-! Proofs about `Sabrina.Calculi.Saturation.Horn.Canonical.DisjointPartialAPI`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL
open Sabrina.Parallel (mapIndependent_eq)

/-- Headline soundness theorem for `checkCBDisjointPartialModel`:
    given ANY base model `base ⊨ o` (certified by consistency `Satisfiable dm o`),
    the disjoint union `base ⊕ restrictToSig(m, fs)` satisfies EVERY axiom of `o`
    (including ABox assertions, nominals, `HasKey`, and datatype axioms). -/
theorem checkCBDisjointPartialModel_sound {dm : DatatypeMap} {o : Ontology}
    {m : CBCanonicalModel} {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBDisjointPartialModel o m fs numWorkers = true)
    (base : Interpretation dm) (hbase : satisfies base o) :
    ∃ hne : 0 < m.numNodes, satisfies (disjointUnionInterp base m hne fs) o := by
  unfold checkCBDisjointPartialModel at hcheck
  simp only [Bool.and_eq_true, allRangePar_iff] at hcheck
  obtain ⟨hadj, haxs⟩ := hcheck
  have hne : 0 < m.numNodes := by
    unfold checkAdjConsistent at hadj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    exact hadj.1.1.1
  refine ⟨hne, fun ax hax => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hax
  have hidx' : idx < o.toArray.size := by simpa using hidx
  have hchk := haxs idx hidx'
  have hget : o.toArray[idx]? = some o[idx] := by
    rw [Array.getElem?_eq_getElem hidx']; rfl
  rw [hget] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨hnt, hrest⟩ := hchk
  rcases hrest with hloc | ⟨⟨hi, hcov⟩, haxm⟩
  · exact disjointUnion_axiom_rightLocal base m hne fs hnt hloc (hbase o[idx] hax)
  · have hsub := (ModuleExtraction.ModuleSig.coversSig_iff fs (Profile.axiomSig o[idx])).mp hcov
    have hr := (Profile.restrictToSig_axiomHolds (m.toInterpretation dm hne) hsub).mpr
      (checkCBAxiom_sound hadj hne haxm)
    exact disjointUnion_axiom_checked base m hne fs hnt hi (hbase o[idx] hax) hr

/-- Counterexample refutation theorem for disjoint-union TBox+ABox CB partial models:
    for any consistent ontology `o` passing `checkCBDisjointPartialModel o m fs w`,
    a witness node `x < m.numNodes` separating `a` (in `fs`) from `b` soundly refutes
    `o ⊨ a ⊑ b`. -/
theorem checkCBDisjointPartialModel_counter_sub {dm : DatatypeMap} {o : Ontology}
    {m : CBCanonicalModel} {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBDisjointPartialModel o m fs numWorkers = true)
    (hsat : Satisfiable dm o)
    {a b : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true)
    (hb : b ≠ thing ∧ (b = nothing ∨ fs.hasCls b = false ∨ m.hasCls b x = false)) :
    ¬ Entails dm o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨i0, assign0, hsat0⟩ := hsat
  obtain ⟨hne, hsatU⟩ := checkCBDisjointPartialModel_sound hcheck (i0.withAnonymous assign0) hsat0
  intro hent
  obtain ⟨assign, hq⟩ := hent (disjointUnionInterp (i0.withAnonymous assign0) m hne fs)
    (satisfies_models hsatU)
  have haHolds : classHolds ((disjointUnionInterp (i0.withAnonymous assign0) m hne fs).withAnonymous assign)
      (Sum.inr ⟨x, hx⟩) (.named a) := by
    simp only [classHolds, Interpretation.withAnonymous, disjointUnionInterp, Profile.restrictToSig]
    rcases haSig with rfl | ⟨han, has⟩
    · simp
    · by_cases hat : a = thing
      · simp [hat]
      · rw [ModuleExtraction.ModuleSig.hasCls_eq] at has
        simp [hat, han, has]
        exact ha
  have hbHolds := hq _ (List.mem_singleton.mpr rfl) (Sum.inr ⟨x, hx⟩) haHolds
  simp only [classHolds, Interpretation.withAnonymous, disjointUnionInterp, Profile.restrictToSig] at hbHolds
  obtain ⟨hbt, hbRest⟩ := hb
  simp only [hbt, ↓reduceIte] at hbRest hbHolds
  rcases hbRest with rfl | hbf | hbm
  · simp at hbHolds
  · rw [ModuleExtraction.ModuleSig.hasCls_eq] at hbf
    by_cases hbn : b = nothing
    · simp [hbn] at hbHolds
    · simp [hbn, hbf] at hbHolds
  · by_cases hbn : b = nothing
    · simp [hbn] at hbHolds
    · simp only [hbn, ↓reduceIte] at hbHolds
      split at hbHolds
      · change m.hasCls b x = true at hbHolds
        rw [hbm] at hbHolds
        cases hbHolds
      · exact hbHolds

/-- Satisfiability witness theorem for disjoint-union TBox+ABox CB partial models. -/
theorem checkCBDisjointPartialModel_witness_sat {dm : DatatypeMap} {o : Ontology}
    {m : CBCanonicalModel} {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBDisjointPartialModel o m fs numWorkers = true)
    (hsat : Satisfiable dm o)
    {a : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true) :
    ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] :=
  checkCBDisjointPartialModel_counter_sub hcheck hsat hx haSig ha ⟨by simp [thing, nothing], Or.inl rfl⟩

theorem checkCBDisjointPartialModel_workers_eq (o : Ontology) (m : CBCanonicalModel)
    (fs : ModuleExtraction.ModuleSig) (w : Nat) :
    checkCBDisjointPartialModel o m fs w = checkCBDisjointPartialModel o m fs 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBDisjointPartialModel, Bool.and_eq_true, checkAdjConsistent_workers_eq, allRangePar_iff]

private theorem runPar2_eq {α β : Type} (workers : Nat) (f : Unit → α) (g : Unit → β) :
    runPar2 workers f g = (f (), g ()) := by
  unfold runPar2
  split <;> rfl

private theorem harvestVerifiedCBModel_workers_eq (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI)
    (m : CBCanonicalModel) (witnessNode : Std.HashMap IRI Nat) (w : Nat) :
    harvestVerifiedCBModel o idx namedClasses namedClassSet m witnessNode w =
      harvestVerifiedCBModel o idx namedClasses namedClassSet m witnessNode 1 := by
  simp only [harvestVerifiedCBModel, checkAdjConsistent_workers_eq, mapIndependent_eq,
    checkCBCanonicalModel_workers_eq, checkCBDisjointPartialModel_workers_eq,
    checkCBPartialModel_workers_eq]

theorem runHornCBWithPartialModel_workers_eq (o : Ontology) (idx : ModuleExtraction.LocalityIndex)
    (namedClasses : List IRI) (namedClassSet : Std.HashSet IRI)
    (w maxContexts maxCtxSize maxLinks : Nat) :
    runHornCBWithPartialModel o idx namedClasses namedClassSet w maxContexts maxCtxSize maxLinks =
      runHornCBWithPartialModel o idx namedClasses namedClassSet 1 maxContexts maxCtxSize maxLinks := by
  simp only [runHornCBWithPartialModel, runPar2_eq, checkCBSound_workers_eq,
    harvestVerifiedCBModel_workers_eq]

end Sabrina.OWL2.HornCB
