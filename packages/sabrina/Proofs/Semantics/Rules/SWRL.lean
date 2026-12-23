import Sabrina.Semantics.Rules.SWRL
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.Data.Datatypes
import Proofs.Semantics.Data.Datatypes.RealDatatype

/-! Proofs about `Sabrina.Semantics.Rules.SWRL`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ### 6. Fundamental Semantic Lemmas -/

theorem modelsWithRules_nil_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (namedInds : List IRI) (i : Interpretation dm) (o : Ontology) :
    modelsWithRules bSem namedInds i o [] ↔ models i o := by
  simp [modelsWithRules, models]

theorem satisfiableWithRules_nil_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (namedInds : List IRI) (o : Ontology) :
    SatisfiableWithRules dm bSem namedInds o [] ↔ Satisfiable dm o := by
  simp [SatisfiableWithRules, Satisfiable, modelsWithRules_nil_iff]

theorem entailsWithRules_nil_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (namedInds : List IRI) (o q : Ontology) :
    EntailsWithRules dm bSem namedInds o [] q ↔ Entails dm o q := by
  simp [EntailsWithRules, Entails, modelsWithRules_nil_iff]

theorem evalIArg_subst {dm : DatatypeMap} (i : Interpretation dm)
    (envI : List (IRI × Individual)) (σI : IRI → i.Object) (a : IArg) :
    evalIArg i σI (a.subst envI) = evalIArg i (applyEnvI i envI σI) a := by
  cases a with
  | ind _ => rfl
  | var v =>
    simp only [IArg.subst, applyEnvI, evalIArg]
    cases envI.lookup v <;> rfl

theorem evalDArg_subst {dm : DatatypeMap} (i : Interpretation dm)
    (envD : List (IRI × Literal)) (σD : IRI → i.Data) (a : DArg) :
    evalDArg i σD (a.subst envD) = evalDArg i (applyEnvD i envD σD) a := by
  cases a with
  | lit _ => rfl
  | var v =>
    simp only [DArg.subst, applyEnvD, evalDArg]
    cases envD.lookup v <;> rfl

theorem atomHolds_subst_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (envI : List (IRI × Individual)) (envD : List (IRI × Literal))
    (σI : IRI → i.Object) (σD : IRI → i.Data) (a : SWRLAtom) :
    atomHolds bSem i σI σD (a.subst envI envD) ↔
      atomHolds bSem i (applyEnvI i envI σI) (applyEnvD i envD σD) a := by
  cases a with
  | classAtom c x => simp [SWRLAtom.subst, atomHolds, evalIArg_subst]
  | dataRangeAtom d x => simp [SWRLAtom.subst, atomHolds, evalDArg_subst]
  | objectPropertyAtom r x y => simp [SWRLAtom.subst, atomHolds, evalIArg_subst]
  | dataPropertyAtom p x y => simp [SWRLAtom.subst, atomHolds, evalIArg_subst, evalDArg_subst]
  | sameIndividualAtom x y => simp [SWRLAtom.subst, atomHolds, evalIArg_subst]
  | differentIndividualsAtom x y => simp [SWRLAtom.subst, atomHolds, evalIArg_subst]
  | builtinAtom b args =>
    simp only [SWRLAtom.subst, atomHolds, List.map_map]
    have hEq : (evalDArg i σD ∘ DArg.subst envD) = evalDArg i (applyEnvD i envD σD) := by
      funext x; exact evalDArg_subst i envD σD x
    rw [hEq]

private theorem eraseDups_cons_ne_nil {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs : List α) :
    (a :: xs).eraseDups ≠ [] := fun h => by
  have hm : a ∈ (a :: xs).eraseDups := List.mem_eraseDups.mpr (List.mem_cons_self ..)
  rw [h] at hm; cases hm

/-- If `a` has no individual variables and no data variables, `atomHolds` is
    independent of the variable assignments `σI` and `σD`. -/
theorem atomHolds_ground_irrel {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (σI₁ σI₂ : IRI → i.Object) (σD₁ σD₂ : IRI → i.Data)
    {a : SWRLAtom} (hg : a.isGround = true) :
    atomHolds bSem i σI₁ σD₁ a ↔ atomHolds bSem i σI₂ σD₂ a := by
  obtain ⟨hi, hd⟩ := Bool.and_eq_true_iff.mp hg
  have hiNil : a.iVars = [] := List.isEmpty_iff.mp hi
  have hdNil : a.dVars = [] := List.isEmpty_iff.mp hd
  cases a with
  | classAtom c x =>
    cases x with
    | var _ => simp [SWRLAtom.iVars, IArg.vars] at hiNil
    | ind _ => rfl
  | dataRangeAtom d x =>
    cases x with
    | var _ => simp [SWRLAtom.dVars, DArg.vars] at hdNil
    | lit _ => rfl
  | objectPropertyAtom r x y =>
    cases x with
    | var v => exact (eraseDups_cons_ne_nil v _ (by simpa [SWRLAtom.iVars, IArg.vars] using hiNil)).elim
    | ind _ =>
      cases y with
      | var v => exact (eraseDups_cons_ne_nil v [] (by simpa [SWRLAtom.iVars, IArg.vars] using hiNil)).elim
      | ind _ => rfl
  | dataPropertyAtom p x y =>
    cases x with
    | var _ => simp [SWRLAtom.iVars, IArg.vars] at hiNil
    | ind _ =>
      cases y with
      | var _ => simp [SWRLAtom.dVars, DArg.vars] at hdNil
      | lit _ => rfl
  | sameIndividualAtom x y =>
    cases x with
    | var v => exact (eraseDups_cons_ne_nil v _ (by simpa [SWRLAtom.iVars, IArg.vars] using hiNil)).elim
    | ind _ =>
      cases y with
      | var v => exact (eraseDups_cons_ne_nil v [] (by simpa [SWRLAtom.iVars, IArg.vars] using hiNil)).elim
      | ind _ => rfl
  | differentIndividualsAtom x y =>
    cases x with
    | var v => exact (eraseDups_cons_ne_nil v _ (by simpa [SWRLAtom.iVars, IArg.vars] using hiNil)).elim
    | ind _ =>
      cases y with
      | var v => exact (eraseDups_cons_ne_nil v [] (by simpa [SWRLAtom.iVars, IArg.vars] using hiNil)).elim
      | ind _ => rfl
  | builtinAtom b args =>
    have hmap : args.map (evalDArg i σD₁) = args.map (evalDArg i σD₂) := by
      apply List.map_congr_left
      intro x hx
      cases x with
      | lit _ => rfl
      | var v =>
        have hmem : v ∈ (args.flatMap DArg.vars).eraseDups :=
          List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨.var v, hx, List.mem_cons_self ..⟩)
        rw [SWRLAtom.dVars] at hdNil
        rw [hdNil] at hmem; cases hmem
    simp [atomHolds, hmap]

private theorem lookup_map_named (envI : List (IRI × IRI)) (v x : IRI)
    (h : envI.lookup v = some x) :
    (envI.map fun (w, a) => (w, Individual.named a)).lookup v = some (.named x) := by
  induction envI with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hvk : (v == k) with
    | true =>
      simp only [hvk] at h ⊢
      cases h; rfl
    | false =>
      simp only [hvk] at h ⊢
      exact ih h

/-- Any named-individual grounding of a DL-safe rule is a semantic consequence of
    `satisfiesDLSafeRule`. -/
theorem satisfiesDLSafeRule_ground_instance {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r : SWRLRule}
    (hr : satisfiesDLSafeRule bSem namedInds i r)
    (envI : List (IRI × IRI)) (envD : List (IRI × Literal))
    (hBound : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, envI.lookup v = some a)
    (σI : IRI → i.Object) (σD : IRI → i.Data) :
    (∀ a ∈ (r.subst (envI.map fun (v, x) => (v, .named x)) envD).body,
      atomHolds bSem i σI σD a) →
    (∀ a ∈ (r.subst (envI.map fun (v, x) => (v, .named x)) envD).head,
      atomHolds bSem i σI σD a) := by
  intro hbody a ha
  let envI' := envI.map fun (v, x) => (v, Individual.named x)
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
  rw [atomHolds_subst_iff]
  apply hr (applyEnvI i envI' σI) (applyEnvD i envD σD)
  · intro v hv
    obtain ⟨x, hxMem, hlk⟩ := hBound v hv
    exact ⟨x, hxMem, by simp [applyEnvI, envI', lookup_map_named envI v x hlk]⟩
  · intro b hb
    exact (atomHolds_subst_iff bSem i envI' envD σI σD b).mp
      (hbody (b.subst envI' envD) (List.mem_map_of_mem hb))
  · exact ha₀

#print axioms modelsWithRules_nil_iff

#print axioms atomHolds_subst_iff

#print axioms atomHolds_ground_irrel

#print axioms satisfiesDLSafeRule_ground_instance

end Sabrina.OWL2.SWRL
