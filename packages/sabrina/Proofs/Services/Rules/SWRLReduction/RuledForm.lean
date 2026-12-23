import Sabrina.Services.Rules.SWRLReduction.RuledForm
import Proofs.Semantics.Rules.RealTransferGround
import Proofs.Frontend.Preprocess.Normalize

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.RuledForm`. -/

set_option autoImplicit false

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize

theorem unfoldAtom_vars {defs : DatatypeDefs} {a a' : SWRLAtom} (h : unfoldAtom defs a = some a') :
    a'.iVars = a.iVars := by
  cases a with
  | classAtom c x => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | dataRangeAtom d x => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | _ => cases h; rfl

theorem unfoldRule_spec {defs : DatatypeDefs} {r r' : SWRLRule} (h : unfoldRule defs r = some r') :
    ((∀ a ∈ r.body, ∃ a' ∈ r'.body, unfoldAtom defs a = some a') ∧
      ∀ a' ∈ r'.body, ∃ a ∈ r.body, unfoldAtom defs a = some a') ∧
    (∀ a ∈ r.head, ∃ a' ∈ r'.head, unfoldAtom defs a = some a') ∧
      ∀ a' ∈ r'.head, ∃ a ∈ r.head, unfoldAtom defs a = some a' := by
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hd, hh, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨mapM_unfold_mem hb, mapM_unfold_mem hh⟩

theorem mem_iVars {r : SWRLRule} {v : IRI} :
    v ∈ r.iVars ↔ (∃ a ∈ r.body, v ∈ a.iVars) ∨ ∃ a ∈ r.head, v ∈ a.iVars := by
  simp [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars]

theorem unfoldRule_iVars {defs : DatatypeDefs} {r r' : SWRLRule} (h : unfoldRule defs r = some r')
    (v : IRI) : v ∈ r'.iVars ↔ v ∈ r.iVars := by
  obtain ⟨⟨b1, b2⟩, h1, h2⟩ := unfoldRule_spec h
  rw [mem_iVars, mem_iVars]
  constructor
  · rintro (⟨a', ha, hv⟩ | ⟨a', ha, hv⟩)
    · obtain ⟨a, hm, hu⟩ := b2 a' ha; exact .inl ⟨a, hm, unfoldAtom_vars hu ▸ hv⟩
    · obtain ⟨a, hm, hu⟩ := h2 a' ha; exact .inr ⟨a, hm, unfoldAtom_vars hu ▸ hv⟩
  · rintro (⟨a, ha, hv⟩ | ⟨a, ha, hv⟩)
    · obtain ⟨a', hm, hu⟩ := b1 a ha; exact .inl ⟨a', hm, (unfoldAtom_vars hu).symm ▸ hv⟩
    · obtain ⟨a', hm, hu⟩ := h1 a ha; exact .inr ⟨a', hm, (unfoldAtom_vars hu).symm ▸ hv⟩

section Atoms

variable {dm : DatatypeMap} (bSem : BuiltinSemantics dm) {defs : DatatypeDefs}

theorem unfoldAtom_fwd {i : Interpretation dm} (hdefs : DefsHold i defs) {a a' : SWRLAtom}
    (h : unfoldAtom defs a = some a') (σI : IRI → i.Object) (σD : IRI → i.Data) :
    atomHolds bSem i σI σD a' ↔ atomHolds bSem i σI σD a := by
  cases a with
  | classAtom c x =>
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    exact unfoldClassExpr_fwd hdefs hc _
  | dataRangeAtom d x =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · cases hd; exact expandRange_iff hdefs _ d _
  | _ => cases h; exact Iff.rfl

theorem unfoldAtom_bwd (i : Interpretation dm) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none)
    (hB : ∀ b xs, bSem (withExpandedDefs i defs hlit hbi) b xs ↔ bSem i b xs)
    {a a' : SWRLAtom} (h : unfoldAtom defs a = some a') (σI : IRI → i.Object) (σD : IRI → i.Data) :
    atomHolds bSem (withExpandedDefs i defs hlit hbi) σI σD a ↔ atomHolds bSem i σI σD a' := by
  have hI : ∀ x, evalIArg (withExpandedDefs i defs hlit hbi) σI x = evalIArg i σI x := by
    intro x; cases x <;> rfl
  have hD : ∀ x, evalDArg (withExpandedDefs i defs hlit hbi) σD x = evalDArg i σD x := by
    intro x; cases x <;> rfl
  cases a with
  | classAtom c x =>
    obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [atomHolds, hI]
    exact unfoldClassExpr_bwd i hlit hbi hc _
  | dataRangeAtom d x =>
    obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold unfoldDataRange at hd
    split at hd
    · cases hd
    · rename_i hno
      cases hd
      simp only [atomHolds, hD]
      exact withExpandedDefs_dataHolds i hlit hbi d _ (by simpa using hno)
  | builtinAtom b args =>
    cases h
    simp only [atomHolds]
    rw [show args.map (evalDArg (withExpandedDefs i defs hlit hbi) σD) = args.map (evalDArg i σD)
      from List.map_congr_left fun x _ => hD x]
    exact hB b _
  | objectPropertyAtom r x y => cases h; simp only [atomHolds, hI]; exact Iff.rfl
  | dataPropertyAtom p x y => cases h; simp only [atomHolds, hI, hD]
  | sameIndividualAtom x y | differentIndividualsAtom x y => cases h; simp only [atomHolds, hI]

theorem unfoldRule_fwd {i : Interpretation dm} (hdefs : DefsHold i defs) {N : List IRI}
    {r r' : SWRLRule} (h : unfoldRule defs r = some r') (hr : satisfiesDLSafeRule bSem N i r) :
    satisfiesDLSafeRule bSem N i r' := by
  obtain ⟨⟨b1, -⟩, -, h2⟩ := unfoldRule_spec h
  intro σI σD hv hb a' ha'
  obtain ⟨a, ha, hu⟩ := h2 a' ha'
  refine (unfoldAtom_fwd bSem hdefs hu σI σD).mpr
    (hr σI σD (fun v hvm => hv v ((unfoldRule_iVars h v).mpr hvm)) (fun b hbm => ?_) a ha)
  obtain ⟨b', hb', hub⟩ := b1 b hbm
  exact (unfoldAtom_fwd bSem hdefs hub σI σD).mp (hb b' hb')

theorem unfoldRule_bwd (i : Interpretation dm) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none)
    (hB : ∀ b xs, bSem (withExpandedDefs i defs hlit hbi) b xs ↔ bSem i b xs) {N : List IRI}
    {r r' : SWRLRule} (h : unfoldRule defs r = some r') (hr : satisfiesDLSafeRule bSem N i r') :
    satisfiesDLSafeRule bSem N (withExpandedDefs i defs hlit hbi) r := by
  obtain ⟨⟨-, b2⟩, h1, -⟩ := unfoldRule_spec h
  intro σI σD hv hb a ha
  obtain ⟨a', ha', hu⟩ := h1 a ha
  refine (unfoldAtom_bwd bSem i hlit hbi hB hu σI σD).mpr
    (hr σI σD (fun v hvm => hv v ((unfoldRule_iVars h v).mp hvm)) (fun b' hbm => ?_) a' ha')
  obtain ⟨b, hbm', hub⟩ := b2 b' hbm
  exact (unfoldAtom_bwd bSem i hlit hbi hB hub σI σD).mp (hb b hbm')

end Atoms

section Document

variable {N : List IRI} {o o' : Ontology} {rules rules' : List SWRLRule}

/-- A model of the document is a model of its unfolding. -/
theorem unfoldRuled_fwd (h : unfoldRuled o rules = some (o', rules'))
    {i : Interpretation realDatatypeMap} (ho : satisfies i o)
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r) :
    satisfies i o' ∧ ∀ r ∈ rules', satisfiesDLSafeRule realBuiltinSem N i r := by
  unfold unfoldRuled at h
  split at h
  · obtain ⟨⟨defs, o1⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hm, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    obtain ⟨hdefs, hs⟩ := unfoldOntology_satisfies_fwd hu i ho
    refine ⟨hs, fun r' hr' => ?_⟩
    obtain ⟨r, hrm, hur⟩ := (mapM_unfold_mem hm).2 r' hr'
    exact unfoldRule_fwd realBuiltinSem hdefs hur (hr r hrm)
  · cases h; exact ⟨ho, hr⟩

/-- A model of the unfolding is a model of the document for some reading of its datatypes; nothing
    else changes. -/
theorem unfoldRuled_bwd (h : unfoldRuled o rules = some (o', rules'))
    {i : Interpretation realDatatypeMap} (ho : satisfies i o')
    (hr : ∀ r ∈ rules', satisfiesDLSafeRule realBuiltinSem N i r) :
    ∃ (ts : IRI → i.Data → Prop) (hL : ∀ y, ts literalDatatype y)
      (hA : ∀ t, realDatatypeMap.builtin t →
        ∀ y, ts t y ↔ ∃ v, realDatatypeMap.valueSpace t v ∧ i.embedValue v = y),
      let j : Interpretation realDatatypeMap :=
        { i with datatypes := ts, literalDatatypeExt := hL, datatypeAgreement := hA }
      satisfies j o ∧ ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N j r := by
  unfold unfoldRuled at h
  split at h
  · obtain ⟨⟨defs, o1⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs, hm, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    obtain ⟨hlit, hbi, hs⟩ := unfoldOntology_satisfies_bwd (dm := realDatatypeMap)
      (fun _ h => h) hu i ho
    refine ⟨_, _, _, hs, fun r hrm => ?_⟩
    obtain ⟨r', hr', hur⟩ := (mapM_unfold_mem hm).1 r hrm
    exact unfoldRule_bwd realBuiltinSem i hlit hbi
      (fun b xs => realBuiltinSem_datatypes_irrel i _ _ _ b xs) hur (hr r' hr')
  · cases h
    exact ⟨i.datatypes, i.literalDatatypeExt, i.datatypeAgreement, ho, hr⟩

/-- **Unfolding the datatype definitions of a document with rules keeps its satisfiability** under
    the official semantics. -/
theorem unfoldRuled_sat_iff (h : unfoldRuled o rules = some (o', rules')) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem N o' rules' := by
  constructor
  · rintro ⟨i, assign, ho, hr⟩
    exact ⟨i, assign, unfoldRuled_fwd h ho hr⟩
  · rintro ⟨i, assign, ho, hr⟩
    obtain ⟨ts, hL, hA, hs, hrs⟩ := unfoldRuled_bwd h ho hr
    exact ⟨_, modelsWithRules_of_holds hs hrs⟩

/-- What the document entails, its unfolding does, for axioms that do not read datatypes. -/
theorem ent_unfoldRuled (h : unfoldRuled o rules = some (o', rules')) {φ : Axiom}
    (hφ : φ.readsNoDatatype)
    (hE : EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ]) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o' rules' [φ] := by
  rintro i ⟨assign, ho, hr⟩
  obtain ⟨ts, hL, hA, hs, hrs⟩ := unfoldRuled_bwd h ho hr
  obtain ⟨assign', hq⟩ := hE _ (modelsWithRules_of_holds hs hrs)
  refine ⟨assign', fun ax hax => ?_⟩
  have := hq _ (List.mem_singleton_self _)
  rw [List.mem_singleton.mp hax]
  exact (hφ (i.withAnonymous assign') ts hL hA).mp this

/-- **The document and its unfolding entail the same axioms** that do not read datatypes. -/
theorem ent_unfoldRuled_iff (h : unfoldRuled o rules = some (o', rules')) {φ : Axiom}
    (hφ : φ.readsNoDatatype) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem N o' rules' [φ] :=
  ⟨ent_unfoldRuled h hφ, fun hE i ⟨assign, ho, hr⟩ => hE i ⟨assign, unfoldRuled_fwd h ho hr⟩⟩

end Document

theorem ruledForm_spec {o o' : Ontology} {rules rules' : List SWRLRule}
    (h : ruledForm o rules = some (o', rules')) :
    unfoldRuled o rules = some (o', rules') ∧ o'.realFree = true ∧
      rulesRealSafeBuiltins rules' = true := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨h1, by simpa using h2⟩

end Sabrina.OWL2.SWRL
