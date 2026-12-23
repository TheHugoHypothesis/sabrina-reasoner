import Sabrina.Calculi.Saturation.Horn.Canonical.PartialModel
import Proofs.Calculi.Saturation.Horn.Canonical.Builder

/-! Proofs about `Sabrina.Calculi.Saturation.Horn.Canonical.PartialModel`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

/-- Headline soundness theorem for `checkCBPartialModel`:
    if `checkCBPartialModel o m fs w = true`, then restricting `m` to `fs.toSig`
    defines a valid OWL 2 Direct Semantics model of the ENTIRE ontology `o`
    for arbitrary `DatatypeMap`. -/
theorem checkCBPartialModel_sound {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBPartialModel o m fs numWorkers = true) :
    ∃ hne : 0 < m.numNodes,
      satisfies (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig) o := by
  unfold checkCBPartialModel at hcheck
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
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with hloc | ⟨hcov, haxm⟩
  · rw [ModuleExtraction.isBotLocalAxiomFast_eq] at hloc
    exact Profile.isBotLocalAxiom_sound (m.toInterpretation dm hne) fs.toSig hloc
  · have hsub := (ModuleExtraction.ModuleSig.coversSig_iff fs (Profile.axiomSig o[idx])).mp hcov
    exact (Profile.restrictToSig_axiomHolds (m.toInterpretation dm hne) hsub).mpr
      (checkCBAxiom_sound hadj hne haxm)

/-- Counterexample refutation theorem for partial CB models:
    any witness node `x < m.numNodes` where `a` holds in `restrictToSig m fs.toSig`
    and `b` does not hold (either `b = nothing`, `b ∉ fs`, or `m.hasCls b x = false`)
    soundly refutes `o ⊨ a ⊑ b`. -/
theorem checkCBPartialModel_counter_sub {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBPartialModel o m fs numWorkers = true)
    {a b : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true)
    (hb : b ≠ thing ∧ (b = nothing ∨ fs.hasCls b = false ∨ m.hasCls b x = false)) :
    ¬ Entails dm o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨hne, hsat⟩ := checkCBPartialModel_sound (dm := dm) hcheck
  intro hent
  obtain ⟨assign, hq⟩ := hent (Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig)
    (satisfies_models hsat)
  have haHolds : classHolds ((Profile.restrictToSig (m.toInterpretation dm hne) fs.toSig).withAnonymous assign)
      ⟨x, hx⟩ (.named a) := by
    simp only [classHolds, Interpretation.withAnonymous, Profile.restrictToSig]
    rcases haSig with rfl | ⟨han, has⟩
    · simp
    · by_cases hat : a = thing
      · simp [hat]
      · rw [ModuleExtraction.ModuleSig.hasCls_eq] at has
        simp [hat, han, has]
        exact ha
  have hbHolds := hq _ (List.mem_singleton.mpr rfl) ⟨x, hx⟩ haHolds
  simp only [classHolds, Interpretation.withAnonymous, Profile.restrictToSig] at hbHolds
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

/-- Satisfiability witness theorem for partial CB models:
    any class `a` in `fs` (or `owl:Thing`) holding at `x < m.numNodes` in `m`
    is proved satisfiable in `o` (`o ⊭ a ⊑ owl:Nothing`). -/
theorem checkCBPartialModel_witness_sat {dm : DatatypeMap} {o : Ontology} {m : CBCanonicalModel}
    {fs : ModuleExtraction.ModuleSig} {numWorkers : Nat}
    (hcheck : checkCBPartialModel o m fs numWorkers = true)
    {a : IRI} {x : Nat} (hx : x < m.numNodes)
    (haSig : a = thing ∨ (a ≠ nothing ∧ fs.hasCls a = true))
    (ha : m.hasCls a x = true) :
    ¬ Entails dm o [.subClassOf (.named a) (.named nothing)] :=
  checkCBPartialModel_counter_sub hcheck hx haSig ha ⟨by simp [thing, nothing], Or.inl rfl⟩

theorem checkCBPartialModel_workers_eq (o : Ontology) (m : CBCanonicalModel)
    (fs : ModuleExtraction.ModuleSig) (w : Nat) :
    checkCBPartialModel o m fs w = checkCBPartialModel o m fs 1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkCBPartialModel, Bool.and_eq_true, checkAdjConsistent_workers_eq, allRangePar_iff]

private theorem mapListChunks_get {α β : Type} (chunk : Nat) (f : α → β)
    (workers : Nat) (xs : List α) :
    (mapListChunks chunk f workers xs).flatMap Task.get = xs.map f := by
  induction workers generalizing xs with
  | zero => simp [mapListChunks]
  | succ workers ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [mapListChunks, List.splitAt_eq, List.flatMap_cons, Task.spawn, ih]
      rw [← List.map_append, List.take_append_drop]

theorem mapListPar_eq {α β : Type} (workers : Nat) (f : α → β) (xs : List α) :
    mapListPar workers f xs = xs.map f := by
  unfold mapListPar
  split
  · rfl
  · exact mapListChunks_get ..

end Sabrina.OWL2.HornCB
