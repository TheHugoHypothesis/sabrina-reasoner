import Sabrina.Services.Rules.SWRLReduction.RuleClassifySound

/-!
# Entailment transfer through a guarded SWRL lowering

`lowering_sound` and `lowering_complete` relate satisfiability of an ontology with its DL-safe
rules to satisfiability of its guarded lowering `L = o ++ guardAxs ++ encAxs ++ more`. This file
lifts them to single axioms under `realDatatypeMap` and `realBuiltinSem`:

* `lowering_model`: every model of `o` with the rules gives a model of `L` that agrees on every
  axiom without the guard class;
* `lowered_entails_sound`: an axiom without the guard class that `L` entails is entailed by `o`
  with the rules (also with extra axioms added to both sides, `lowered_entails_sound_ext`);
* `lowered_entails_complete`: a query axiom with a negation (`negateQueryAxiom`) that leaves the
  concrete grounding's source properties alone, entailed by `o` with the rules, is entailed by `L`;
* `lowered_entails_subObject_complete` / `lowered_entails_subData_complete`: the same for property
  inclusions, which have no negation axiom. They use the model of `lowering_complete_model`: a
  model of `L` with its data edges restricted on the source properties, so a counterexample pair
  carries over unless its sub-property is a source property.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- The axioms of a guarded lowering. -/
abbrev loweredOnt (o : Ontology) (guardAxs encAxs : List Axiom) (more : List (Axiom × SWRLRule)) :
    Ontology :=
  o ++ guardAxs ++ encAxs ++ more.map Prod.fst

/-- An axiom without the guard class. -/
def GuardFree (guard? : Option IRI) (ax : Axiom) : Prop :=
  ∀ g, guard? = some g → axiomHasClass g ax = false

/-- `guard_model` without extra axioms, keeping every axiom without the guard class. -/
theorem guard_model_agree {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guardAxs : List Axiom} :
    ∀ {guard? : Option IRI}, GuardOK o N rules0 guard? guardAxs →
      ∀ j0 : Interpretation realDatatypeMap,
      (∀ r ∈ rules0, satisfiesDLSafeRule realBuiltinSem N j0 r) →
      ∃ j : Interpretation realDatatypeMap,
        (∀ ax, GuardFree guard? ax → (axiomHolds j ax ↔ axiomHolds j0 ax)) ∧
        (∀ r ∈ rules0, satisfiesDLSafeRule realBuiltinSem N j r) ∧
        GuardExact N j (guardExprOf N guard?) ∧ satisfies j guardAxs
  | none, hguard, j0, hr0 => by
    refine ⟨j0, fun _ _ => Iff.rfl, hr0, guardExact_oneOf N _, ?_⟩
    simp only [GuardOK] at hguard
    rw [hguard]; intro _ h; cases h
  | some g, hguard, j0, hr0 => by
    obtain ⟨hga, hT, hN, -, hrs⟩ := hguard
    obtain ⟨j, hjax, hjr, hjex⟩ := guard_ext N j0 hT hN
    refine ⟨j, fun ax hax => hjax ax (hax g rfl), fun r hr => ?_, hjex, ?_⟩
    · refine (hjr r ?_).mpr (hr0 r hr)
      simp only [rulesHaveClass, List.any_eq_false] at hrs
      exact Bool.eq_false_iff.mpr (hrs r hr)
    · rw [hga]
      intro ax hax
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hax
      exact hjex.covers a ha

theorem guardFree_of_ont {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs : List Axiom} (hg : GuardOK o N rules0 guard? guardAxs)
    {ax : Axiom} (hax : ax ∈ o) : GuardFree guard? ax := by
  intro g hgs
  subst hgs
  obtain ⟨-, -, -, ho, -⟩ := hg
  simp only [ontologyHasClass, List.any_eq_false] at ho
  exact Bool.eq_false_iff.mpr (ho ax hax)

/-- **Model transfer**: a model of `o` with the rules gives a model of the lowering that agrees
    on every axiom without the guard class. -/
theorem lowering_model {o : Ontology} {N : List IRI} {rules0 : List SWRLRule} {guard? : Option IRI}
    {guardAxs encAxs : List Axiom} {lazy : List SWRLRule} {more : List (Axiom × SWRLRule)}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs lazy more)
    (hx : concreteGroundingExact o rules0 = true)
    (j0 : Interpretation realDatatypeMap) (hs0 : satisfies j0 o)
    (hr0 : ∀ r ∈ rules0, satisfiesDLSafeRule realBuiltinSem N j0 r) :
    ∃ j : Interpretation realDatatypeMap,
      satisfies j (loweredOnt o guardAxs encAxs more) ∧
      ∀ ax, GuardFree guard? ax → (axiomHolds j ax ↔ axiomHolds j0 ax) := by
  obtain ⟨concrete, static, hpart, hground, hfrom, -, -⟩ := hL.part
  obtain ⟨hcm, hsm⟩ := mem_partition_snd hpart
  obtain ⟨j, hag, hrule, hex, hgax⟩ := guard_model_agree hL.guard j0 hr0
  have hrolled : ∀ r ∈ rules0.map rollupLocalDataVars,
      satisfiesDLSafeRule realBuiltinSem N j r := by
    intro r hr
    obtain ⟨r0, hr0', rfl⟩ := List.mem_map.mp hr
    exact (rollupLocalDataVars_real_holds_iff N j r0).mpr (hrule r0 hr0')
  have henc : satisfies j encAxs := fromEncodings_holds realBuiltinSem hfrom hex fun r hr => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨r0, hr0', he⟩ := hsm p hp
    rw [he]; exact hrolled _ (List.mem_map_of_mem hr0')
  have hmore := groundConcreteRules_sound (I := j) (fun p hp => by
    obtain ⟨r0, hr0', he, hn⟩ := hcm p hp
    rw [he] at hn ⊢
    exact ⟨atomOK_of_exact hx hr0' hn, hrolled _ (List.mem_map_of_mem hr0')⟩) hground
  refine ⟨j, fun ax hax => ?_, hag⟩
  simp only [loweredOnt, List.mem_append, List.mem_map] at hax
  rcases hax with ((hax | hax) | hax) | ⟨p, hp, rfl⟩
  · exact (hag ax (guardFree_of_ont hL.guard hax)).mpr (hs0 ax hax)
  · exact hgax ax hax
  · exact henc ax hax
  · exact hmore p hp

/-- **Soundness transfer**, with extra axioms on both sides: an anonymous-free axiom without the
    guard class that the lowering with `extra` entails is entailed by `o ++ extra` with the rules,
    when `extra` has no guard class either. -/
theorem lowered_entails_sound_ext {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom} {lazy : List SWRLRule}
    {more : List (Axiom × SWRLRule)} {extra : List Axiom} {ax : Axiom}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs lazy more)
    (hx : concreteGroundingExact o rules0 = true)
    (hext : ∀ e ∈ extra, GuardFree guard? e ∧ axiomAnonDocs e = [])
    (hg : GuardFree guard? ax) (hno : axiomAnonDocs ax = [])
    (h : Entails realDatatypeMap (loweredOnt o guardAxs encAxs more ++ extra) [ax]) :
    EntailsWithRules realDatatypeMap realBuiltinSem N (o ++ extra) rules0 [ax] := by
  intro i ⟨assign, hs, hr⟩
  have hsO : satisfies (i.withAnonymous assign) o := fun a ha => hs a (List.mem_append_left _ ha)
  obtain ⟨j, hj, hag⟩ := lowering_model hL hx _ hsO hr
  have hjE : satisfies j (loweredOnt o guardAxs encAxs more ++ extra) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hj a ha
    · exact (hag a (hext a ha).1).mpr (hs a (List.mem_append_right _ ha))
  have hq : axiomHolds j ax := by
    obtain ⟨assign', hq⟩ := h j ⟨fun d l => j.individuals (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hjE⟩
    have h1 := hq ax (List.mem_singleton_self _)
    have h2 := (axiomHolds_withAnonymous_agree j (a1 := fun d k => j.individuals (.anonymous d k))
      (a2 := assign') (ax := ax) (fun d hd => by simp [hno] at hd)).mpr h1
    rwa [Interpretation.withAnonymous_self'] at h2
  exact ⟨assign, fun a ha => by rw [List.mem_singleton.mp ha]; exact (hag ax hg).mp hq⟩

theorem lowered_entails_sound {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom} {lazy : List SWRLRule}
    {more : List (Axiom × SWRLRule)} {ax : Axiom}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs lazy more)
    (hx : concreteGroundingExact o rules0 = true)
    (hg : GuardFree guard? ax) (hno : axiomAnonDocs ax = [])
    (h : Entails realDatatypeMap (loweredOnt o guardAxs encAxs more) [ax]) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules0 [ax] := by
  have := lowered_entails_sound_ext (extra := []) hL hx (fun _ h => nomatch h) hg hno
    (by simpa using h)
  simpa using this

/-- **Satisfiability transfer** in both directions. -/
theorem lowered_sat_iff {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom}
    {more : List (Axiom × SWRLRule)}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs [] more)
    (hx : concreteGroundingExact o rules0 = true) :
    Satisfiable realDatatypeMap (loweredOnt o guardAxs encAxs more) ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules0 := by
  constructor
  · rintro ⟨i, assign, hs⟩
    have := lowering_complete (extra := []) hL hx (fun _ h => nomatch h) _
      (by simpa using hs) (fun _ h => nomatch h)
    simpa using this
  · intro h
    obtain ⟨j, hj, -⟩ := lowering_sound (extra := []) hL hx (fun _ _ => rfl) (by simpa using h)
    exact sat_of_interp j (by simpa using hj)

/-- **Completeness transfer**: a query axiom with a negation that leaves the concrete
    grounding's source properties alone, entailed by `o` with the rules, is entailed by the
    lowering. -/
theorem lowered_entails_complete {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom}
    {more : List (Axiom × SWRLRule)} {q nq : Axiom}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs [] more)
    (hx : concreteGroundingExact o rules0 = true)
    (hneg : negateQueryAxiom q = some nq)
    (hquiet : DataQuiet (concreteSourceProps o rules0) [nq])
    (h : EntailsWithRules realDatatypeMap realBuiltinSem N o rules0 [q]) :
    Entails realDatatypeMap (loweredOnt o guardAxs encAxs more) [q] := by
  classical
  intro J ⟨assign, hJ⟩
  refine ⟨assign, fun a ha => ?_⟩
  rw [List.mem_singleton.mp ha]
  refine Classical.byContradiction fun hnq => ?_
  have hn : axiomHolds (J.withAnonymous assign) nq :=
    ((negateQueryAxiom_spec (J.withAnonymous assign) hneg).1).mpr hnq
  have hsat := lowering_complete (extra := [nq]) hL hx hquiet (J.withAnonymous assign)
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hJ a ha
      · rw [List.mem_singleton.mp ha]; exact hn)
    (fun _ h => nomatch h)
  exact (counterexample_satWithRules_iff realBuiltinSem N o rules0 hneg).mp hsat h

/-- The model of `o` with the rules that `lowering_complete_model` gives from a model of the
    lowering. -/
theorem lowered_restrict_model {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom}
    {more : List (Axiom × SWRLRule)}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs [] more)
    (hx : concreteGroundingExact o rules0 = true)
    (j : Interpretation realDatatypeMap) (hj : satisfies j (loweredOnt o guardAxs encAxs more)) :
    ∃ (keep : IRI → j.Data → Prop) (htop : ∀ y, keep topDataProperty y),
      (∀ p, (concreteSourceProps o rules0).contains p = false → ∀ y, keep p y) ∧
      modelsWithRules realBuiltinSem N (restrictData j keep htop) o rules0 := by
  obtain ⟨keep, htop, hP, hsat, hr⟩ := lowering_complete_model (extra := []) hL hx
    (fun _ h => nomatch h) j (by simpa using hj) (fun _ h => nomatch h)
  refine ⟨keep, htop, hP, fun d l => (restrictData j keep htop).individuals (.anonymous d l), ?_, ?_⟩
  · rw [Interpretation.withAnonymous_self']; simpa using hsat
  · rw [Interpretation.withAnonymous_self']; exact hr

/-- **Completeness transfer for sub-object-properties**: one entailed by `o` with the rules is
    entailed by the lowering. -/
theorem lowered_entails_subObject_complete {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom}
    {more : List (Axiom × SWRLRule)} {r s : IRI}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs [] more)
    (hx : concreteGroundingExact o rules0 = true)
    (h : EntailsWithRules realDatatypeMap realBuiltinSem N o rules0
      [.subObjectProperty (.named r) (.named s)]) :
    Entails realDatatypeMap (loweredOnt o guardAxs encAxs more)
      [.subObjectProperty (.named r) (.named s)] := by
  intro J ⟨assign, hJ⟩
  refine ⟨assign, fun a ha => ?_⟩
  rw [List.mem_singleton.mp ha]
  intro x y hxy
  obtain ⟨keep, htop, -, hm⟩ := lowered_restrict_model hL hx _ hJ
  obtain ⟨a3, hq⟩ := h _ hm
  exact hq _ (List.mem_singleton_self _) x y hxy

/-- **Completeness transfer for sub-data-properties**: one entailed by `o` with the rules is
    entailed by the lowering, when the concrete grounding does not read from the sub-property. -/
theorem lowered_entails_subData_complete {o : Ontology} {N : List IRI} {rules0 : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom}
    {more : List (Axiom × SWRLRule)} {r s : IRI}
    (hL : LoweringOK o N rules0 guard? guardAxs encAxs [] more)
    (hx : concreteGroundingExact o rules0 = true)
    (hr : (concreteSourceProps o rules0).contains r = false)
    (h : EntailsWithRules realDatatypeMap realBuiltinSem N o rules0 [.subDataProperty r s]) :
    Entails realDatatypeMap (loweredOnt o guardAxs encAxs more) [.subDataProperty r s] := by
  intro J ⟨assign, hJ⟩
  refine ⟨assign, fun a ha => ?_⟩
  rw [List.mem_singleton.mp ha]
  intro x y hxy
  obtain ⟨keep, htop, hP, hm⟩ := lowered_restrict_model hL hx _ hJ
  obtain ⟨a3, hq⟩ := h _ hm
  exact (hq _ (List.mem_singleton_self _) x y ⟨hxy, hP r hr y⟩).1

end Sabrina.OWL2.SWRL
