import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Services.ABox.Materialize
import Sabrina.Services.Explain.MinimalSets
import Sabrina.Services.Explain.FreeDatatypes

/-!
# Minimal justifications of entailments and inconsistencies

A justification of `o ⊨ q` is a minimal part of `o` that entails `q`; one of an inconsistency is a
minimal inconsistent part. The explainers extract the ⊥-locality module of the query, which keeps
every justification (`ValidBotModule.filter`), and list minimal subsets of it
(`explainMinimal`, `Services/Explain/MinimalSets.lean`).

`explainInconsistencyWith_correct` and `explainEntailmentWith_correct` prove, for any exact
consistency check: the verdict is exact, every listed set is a justification, none is listed twice,
an answer with `complete = true` lists **every** justification, and without a limit every answer is
complete. `RuntimeSound.lean` instantiates them for the runtime check, and `RuleExplain.lean`
extends them to ontologies with SWRL rules.
-/

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Materialize

/-! ### 1. Justifications -/

/-- `J` is a minimal justification for the inconsistency of `o`:
    `J ⊆ o`, `J` is unsatisfiable, and removing any axiom from `J` yields a
    satisfiable ontology. -/
def IsMinimalUnsatJustification (dm : DatatypeMap) (o J : Ontology) : Prop :=
  (∀ a ∈ J, a ∈ o) ∧
  ¬ Satisfiable dm J ∧
  (∀ a ∈ J, Satisfiable dm (J.filter (· != a)))

/-- `J` is a minimal justification for `o ⊨ qAx`:
    `J ⊆ o`, `J ⊨ qAx`, and removing any axiom from `J` breaks entailment. -/
def IsMinimalJustification (dm : DatatypeMap) (o : Ontology) (qAx : Axiom) (J : Ontology) : Prop :=
  (∀ a ∈ J, a ∈ o) ∧
  Entails dm J [qAx] ∧
  (∀ a ∈ J, ¬ Entails dm (J.filter (· != a)) [qAx])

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

/-! ### 2. The explainers -/

private def unsatPred (solve : Ontology → Option Bool) (o : Ontology) : Option Bool :=
  (solve o).map (!·)

private theorem unsatPred_iff {dm : DatatypeMap} {solve : Ontology → Option Bool} {o : Ontology}
    (hsolve : ∀ {b}, solve o = some b → (b = true ↔ Satisfiable dm o))
    {b : Bool} (h : unsatPred solve o = some b) :
    b = true ↔ ¬ Satisfiable dm o := by
  simp only [unsatPred, Option.map_eq_some_iff] at h
  obtain ⟨sat, hsat, rfl⟩ := h
  rw [← hsolve hsat]
  cases sat <;> simp

/-- Decide whether `o` is inconsistent and list its justifications: at most `limit`, or all of them
    without a limit. -/
def explainInconsistencyWith (solve : Ontology → Option Bool) (o : Ontology)
    (limit : Option Nat := some 5) (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainMinimal (unsatPred solve) (extractBotModuleFast o Sig.empty).1 limit numWorkers

/-- Decide whether `o ⊨ qAx` and list the justifications: at most `limit`, or all of them without a
    limit. -/
def explainEntailmentWith (solve : Ontology → Option Bool) (o : Ontology) (qAx : Axiom)
    (limit : Option Nat := some 5) (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainMinimal (fun sub => decidesAxiomEntails solve sub qAx)
    (extractBotModuleFast o (axiomSig qAx)).1 limit numWorkers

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

/-- The runtime consistency check of the explainers. A part of the input can use a datatype without
    its definition, which `freeSolve` decides. -/
def explainCheck (o : Ontology) : Option Bool := freeSolve Classification.fastConsistencyCheck [] o

/-- The runtime inconsistency explainer. -/
def explainInconsistencyRuntime (o : Ontology) (limit : Option Nat := some 5)
    (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainInconsistencyWith explainCheck o limit numWorkers

/-- The runtime entailment explainer. -/
def explainEntailmentRuntime (o : Ontology) (qAx : Axiom) (limit : Option Nat := some 5)
    (numWorkers : Nat := 8) : Option (Explained Axiom) :=
  explainEntailmentWith explainCheck o qAx limit numWorkers

end Sabrina.OWL2.Justification
