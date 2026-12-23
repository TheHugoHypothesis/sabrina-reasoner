import Sabrina.Services.Explain.Justification
import Proofs.Frontend.Preprocess.Locality
import Proofs.Procedures.Classification.Hierarchy
import Proofs.Services.ABox.Materialize
import Proofs.Services.Explain.MinimalSets
import Proofs.Services.Explain.FreeDatatypes

/-! Proofs about `Sabrina.Services.Explain.Justification`. -/

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Materialize

theorem minimalSet_unsat {dm : DatatypeMap} {o J : Ontology} :
    MinimalSet (fun x => ¬ Satisfiable dm x) o J ↔ IsMinimalUnsatJustification dm o J := by
  simp only [MinimalSet, IsMinimalUnsatJustification, Classical.not_not]

theorem unsat_mono {dm : DatatypeMap} {o1 o2 : Ontology}
    (hsub : ∀ a ∈ o1, a ∈ o2) (hu : ¬ Satisfiable dm o1) : ¬ Satisfiable dm o2 :=
  fun ⟨i, assign, hs⟩ => hu ⟨i, assign, fun a ha => hs a (hsub a ha)⟩

theorem entails_mono {dm : DatatypeMap} {o1 o2 q : Ontology}
    (hsub : ∀ a ∈ o1, a ∈ o2) (he : Entails dm o1 q) : Entails dm o2 q :=
  fun i ⟨assign, hs⟩ => he i ⟨assign, fun a ha => hs a (hsub a ha)⟩

/-- A ⊥-locality module of `o` restricts to one of every part of `o`, so it keeps every
    justification. -/
theorem _root_.Sabrina.OWL2.ModuleExtraction.ValidBotModule.filter {o M J : Ontology} {seed σ : Sig}
    (hv : ValidBotModule o seed M σ) (hJ : ∀ a ∈ J, a ∈ o) :
    ValidBotModule J seed (J.filter (M.contains ·)) σ where
  subset _ ha := (List.mem_filter.mp ha).1
  seedSub := hv.seedSub
  modSig a ha := hv.modSig a (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
  localRest a ha hn := hv.localRest a (hJ a ha) fun hM =>
    hn (List.mem_filter.mpr ⟨ha, List.contains_iff_mem.mpr hM⟩)

private theorem unsatPred_iff {dm : DatatypeMap} {solve : Ontology → Option Bool} {o : Ontology}
    (hsolve : ∀ {b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {b : Bool} (h : unsatPred solve o = some b) :
    b = true ↔ ¬ Satisfiable dm o := by
  simp only [unsatPred, Option.map_eq_some_iff] at h
  obtain ⟨sat, hsat, rfl⟩ := h
  rw [← hsolve hsat]
  cases sat <;> simp

theorem explainMinimal_workers_eq {α : Type} [BEq α] [LawfulBEq α]
    (pred : List α → Option Bool) (base : List α)
    (limit : Option Nat) (workers : Nat) :
    explainMinimal pred base limit workers = explainMinimal pred base limit 1 := by
  unfold explainMinimal
  simp only [enumerateMinimal_workers_eq pred base limit workers]

theorem explainInconsistencyWith_correct {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} {limit : Option Nat} {numWorkers : Nat} {r : Explained Axiom}
    (hsolve : ∀ {x : Ontology} {b}, solve x = some b → (b = true ↔ Satisfiable dm x))
    (h : explainInconsistencyWith solve o limit numWorkers = some r) :
    (r.holds = true ↔ ¬ Satisfiable dm o) ∧
    (∀ J ∈ r.minimal, IsMinimalUnsatJustification dm o J) ∧
    r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (r.complete = true → ∀ J, IsMinimalUnsatJustification dm o J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) ∧
    (limit = none → r.complete = true) := by
  have hv := extractBotModuleFast_valid o Sig.empty
  have hs := (explainMinimal_spec (P := fun x => ¬ Satisfiable dm x)
    ⟨unsat_mono, fun _ h => unsatPred_iff hsolve h⟩ h).of_core hv.subset unsat_mono
    fun J hJ hP hsat => hP ((hv.filter hJ).sat_iff.mpr hsat)
  exact ⟨hs.holds, fun J hJ => minimalSet_unsat.mp (hs.sound J hJ), hs.distinct,
    fun hc J hJ => hs.complete hc J (minimalSet_unsat.mpr hJ), hs.unlimited⟩

theorem explainEntailmentWith_correct {dm : DatatypeMap} {solve : Ontology → Option Bool}
    {o : Ontology} {qAx : Axiom} {limit : Option Nat} {numWorkers : Nat} {r : Explained Axiom}
    (hent : ∀ {x : Ontology} {b}, decidesAxiomEntails solve x qAx = some b →
      (b = true ↔ Entails dm x [qAx]))
    (h : explainEntailmentWith solve o qAx limit numWorkers = some r) :
    (r.holds = true ↔ Entails dm o [qAx]) ∧
    (∀ J ∈ r.minimal, IsMinimalJustification dm o qAx J) ∧
    r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (r.complete = true → ∀ J, IsMinimalJustification dm o qAx J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) ∧
    (limit = none → r.complete = true) := by
  have hv := extractBotModuleFast_valid o (axiomSig qAx)
  have hs := (explainMinimal_spec (P := fun x => Entails dm x [qAx])
    ⟨entails_mono, fun _ h => hent h⟩ h).of_core hv.subset entails_mono
    fun J hJ hP => ((hv.filter hJ).entails_iff fun q hq => by
      rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _).mp hP
  exact ⟨hs.holds, hs.sound, hs.distinct, hs.complete, hs.unlimited⟩

end Sabrina.OWL2.Justification
