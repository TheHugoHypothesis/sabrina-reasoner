import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Services.Rules.SWRLReduction.FastCheckSound

/-!
# Sub-data-property entailment with DL-safe rules

A data value cannot be named, so `o` with the rules does not entail `SubDataPropertyOf(r s)`
exactly when, for a data property `dF` that neither `o` nor the rules mention, the branch
`dF ⊑ r`, `DisjointDataProperties(dF s)`, `_:u : ∃dF.rdfs:Literal` has a model with `o` and the
rules (`subDataRuleBranch_sat_iff`), for an anonymous `_:u` of a document `o` does not use and rules
without anonymous individuals (`ruleNoAnon`). An anonymous individual is not named, so the
individuals the rules range over do not change. `subDataRuleCheck` decides the branch with the data-value CEGAR check
(`decideWithSWRLDataCegar_sound`), which is exact without concrete grounding.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-- Data-property IRIs occurring in an atom. -/
def atomDataPropIRIs : SWRLAtom → List IRI
  | .classAtom c _ => exprDataPropIRIs c
  | .dataPropertyAtom p _ _ => [p]
  | _ => []

/-- Data-property IRIs occurring in a rule. -/
def ruleDataPropIRIs (rl : SWRLRule) : List IRI :=
  rl.body.flatMap atomDataPropIRIs ++ rl.head.flatMap atomDataPropIRIs

/-- An individual argument that is not an anonymous individual. -/
def iargNoAnon : IArg → Bool
  | .ind (.anonymous _ _) => false
  | _ => true

/-- An atom without anonymous individuals. -/
def atomNoAnon : SWRLAtom → Bool
  | .classAtom c a => hasNoAnonIndsClassExpr c && iargNoAnon a
  | .objectPropertyAtom _ a b | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    iargNoAnon a && iargNoAnon b
  | .dataPropertyAtom _ a _ => iargNoAnon a
  | _ => true

/-- A rule without anonymous individuals. -/
def ruleNoAnon (rl : SWRLRule) : Bool := rl.body.all atomNoAnon && rl.head.all atomNoAnon

section WithAnonymous

variable {dm : DatatypeMap} (i : Interpretation dm) (asg : String → String → i.Object)

theorem evalIArg_withAnonymous {x : IArg} (h : iargNoAnon x = true) (σI : IRI → i.Object) :
    evalIArg (i.withAnonymous asg) σI x = evalIArg i σI x := by
  cases x with
  | var => rfl
  | ind a => cases a with
    | named => rfl
    | anonymous => simp [iargNoAnon] at h

theorem atomHolds_withAnonymous {a : SWRLAtom} (h : atomNoAnon a = true)
    (i : Interpretation realDatatypeMap) (asg : String → String → i.Object)
    (σI : IRI → i.Object) (σD : IRI → i.Data) :
    atomHolds realBuiltinSem (i.withAnonymous asg) σI σD a ↔ atomHolds realBuiltinSem i σI σD a := by
  cases a with
  | classAtom c x =>
    simp only [atomNoAnon, Bool.and_eq_true] at h
    simp only [atomHolds, evalIArg_withAnonymous i asg h.2]
    exact classHolds_withAnonymous_of_noAnon i asg _ h.1
  | dataRangeAtom d x => exact RealTransferFull.dataHolds_withAnonymous i asg _ d
  | objectPropertyAtom r x y =>
    simp only [atomNoAnon, Bool.and_eq_true] at h
    simp only [atomHolds, evalIArg_withAnonymous i asg h.1, evalIArg_withAnonymous i asg h.2]
    cases r <;> exact Iff.rfl
  | dataPropertyAtom p x y =>
    simp only [atomNoAnon] at h
    simp only [atomHolds, evalIArg_withAnonymous i asg h]
    exact Iff.rfl
  | sameIndividualAtom x y =>
    simp only [atomNoAnon, Bool.and_eq_true] at h
    simp only [atomHolds, evalIArg_withAnonymous i asg h.1, evalIArg_withAnonymous i asg h.2]
    exact Iff.rfl
  | differentIndividualsAtom x y =>
    simp only [atomNoAnon, Bool.and_eq_true] at h
    simp only [atomHolds, evalIArg_withAnonymous i asg h.1, evalIArg_withAnonymous i asg h.2]
    exact Iff.rfl
  | builtinAtom b args => exact realBuiltinSem_withAnonymous_irrel i asg b _

theorem satisfiesDLSafeRule_withAnonymous {N : List IRI} {rl : SWRLRule} (h : ruleNoAnon rl = true)
    (i : Interpretation realDatatypeMap) (asg : String → String → i.Object) :
    satisfiesDLSafeRule realBuiltinSem N (i.withAnonymous asg) rl ↔
      satisfiesDLSafeRule realBuiltinSem N i rl := by
  simp only [ruleNoAnon, Bool.and_eq_true, List.all_eq_true] at h
  unfold satisfiesDLSafeRule
  exact forall_congr' fun σI => forall_congr' fun σD => imp_congr Iff.rfl
    (imp_congr (forall₂_congr fun a ha => atomHolds_withAnonymous (h.1 a ha) i asg σI σD)
      (forall₂_congr fun a ha => atomHolds_withAnonymous (h.2 a ha) i asg σI σD))

end WithAnonymous

section WithDataProp

variable (i : Interpretation realDatatypeMap) (X : IRI)
  (htop : (topDataProperty == X) = false) (hbot : (bottomDataProperty == X) = false)
  (R : i.Object → i.Data → Prop)

theorem realBuiltinSem_withDataProp (b : IRI) (vs : List i.Data) :
    realBuiltinSem (withDataProp i X htop hbot R) b vs ↔ realBuiltinSem i b vs :=
  realBuiltinSem_dataProps_irrel i _ _ _ b vs

theorem atomHolds_withDataProp {a : SWRLAtom} (h : X ∉ atomDataPropIRIs a)
    (σI : IRI → i.Object) (σD : IRI → i.Data) :
    atomHolds realBuiltinSem (withDataProp i X htop hbot R) σI σD a ↔
      atomHolds realBuiltinSem i σI σD a := by
  cases a with
  | classAtom c x => exact classHolds_withDataProp_of_fresh i X htop hbot R h _
  | dataRangeAtom d x => exact dataHolds_withDataProp i X htop hbot R _ d
  | objectPropertyAtom r x y => cases r <;> exact Iff.rfl
  | dataPropertyAtom p x y =>
    exact dp_withDataProp i X htop hbot R (fun e => h (by simp [atomDataPropIRIs, e])) _ _
  | sameIndividualAtom x y => exact Iff.rfl
  | differentIndividualsAtom x y => exact Iff.rfl
  | builtinAtom b args => exact realBuiltinSem_withDataProp i X htop hbot R b _

theorem satisfiesDLSafeRule_withDataProp {N : List IRI} {rl : SWRLRule}
    (h : X ∉ ruleDataPropIRIs rl) :
    satisfiesDLSafeRule realBuiltinSem N (withDataProp i X htop hbot R) rl ↔
      satisfiesDLSafeRule realBuiltinSem N i rl := by
  have hb : ∀ a ∈ rl.body, X ∉ atomDataPropIRIs a := fun a ha hx =>
    h (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩))
  have hh : ∀ a ∈ rl.head, X ∉ atomDataPropIRIs a := fun a ha hx =>
    h (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hx⟩))
  unfold satisfiesDLSafeRule
  exact forall_congr' fun σI => forall_congr' fun σD => imp_congr Iff.rfl
    (imp_congr (forall₂_congr fun a ha => atomHolds_withDataProp i X htop hbot R (hb a ha) σI σD)
      (forall₂_congr fun a ha => atomHolds_withDataProp i X htop hbot R (hh a ha) σI σD))

end WithDataProp

/-- The counterexample branch for `SubDataPropertyOf(r s)` with witness property `dF` and an
    anonymous witness of document `d`. -/
def subDataRuleBranch (d dF r s : IRI) : List Axiom :=
  [.subDataProperty dF r, .disjointDataProperties [dF, s],
   .classAssertion (.dataSome dF (.datatype literalDatatype)) (.anonymous d "0")]

/-- A data property that `o`, the rules, `r`, `s` and the reserved properties do not use. -/
def freshSubDataRuleProp (o : Ontology) (rules : List SWRLRule) (r s : IRI) : IRI :=
  freshDataPropIRI (o ++ (rules.flatMap ruleDataPropIRIs).map Axiom.functionalDataProperty) r s

theorem freshSubDataRuleProp_spec (o : Ontology) (rules : List SWRLRule) (r s : IRI) :
    freshSubDataRuleProp o rules r s ∉ dataPropAvoid o r s ∧
      ∀ rl ∈ rules, freshSubDataRuleProp o rules r s ∉ ruleDataPropIRIs rl := by
  have h := freshDataPropIRI_not_mem
    (o ++ (rules.flatMap ruleDataPropIRIs).map Axiom.functionalDataProperty) r s
  unfold freshSubDataRuleProp
  generalize freshDataPropIRI _ r s = dF at h ⊢
  simp only [dataPropAvoid, List.mem_cons, List.flatMap_append, List.mem_append, not_or] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5⟩, fun rl hrl hx => h6 ?_⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨_, ⟨dF, ⟨rl, hrl, hx⟩, rfl⟩, by simp [axiomDataPropIRIs]⟩

/-- **`o` with the rules does not entail `SubDataPropertyOf(r s)` iff the branch with a fresh
    witness property has a model with `o` and the rules.** -/
theorem subDataRuleBranch_sat_iff {o : Ontology} {rules : List SWRLRule} {N : List IRI}
    {d r s dF : IRI} (hf : dF ∉ dataPropAvoid o r s) (hfr : ∀ rl ∈ rules, dF ∉ ruleDataPropIRIs rl)
    (hd : d ∉ ontAnonDocs o) (hna : ∀ rl ∈ rules, ruleNoAnon rl = true) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (subDataRuleBranch d dF r s ++ o) rules ↔
      ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s] := by
  classical
  simp only [dataPropAvoid, List.mem_cons, not_or] at hf
  obtain ⟨htop, hbot, hr, hs, ho⟩ := hf
  constructor
  · rintro ⟨i, assign, hsat, hrl⟩ hent
    obtain ⟨a3, hq⟩ := hent i ⟨assign, fun a ha => hsat a (List.mem_append_right _ ha), hrl⟩
    have hsub : ∀ x y, i.dataProperties r x y → i.dataProperties s x y :=
      hq _ (List.mem_singleton_self _)
    have h1 : ∀ x y, i.dataProperties dF x y → i.dataProperties r x y :=
      hsat (.subDataProperty dF r) (by simp [subDataRuleBranch])
    have h2 := hsat (.disjointDataProperties [dF, s]) (by simp [subDataRuleBranch])
    have h3 := hsat (.classAssertion (.dataSome dF (.datatype literalDatatype)) (.anonymous d "0"))
      (by simp [subDataRuleBranch])
    obtain ⟨v, hv, -⟩ := h3
    simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.Pairwise.nil, and_true] at h2
    exact h2.1 _ _ ⟨hv, hsub _ _ (h1 _ _ hv)⟩
  · intro hnot
    obtain ⟨i, hmo, hnq⟩ : ∃ i : Interpretation realDatatypeMap,
        modelsWithRules realBuiltinSem N i o rules ∧ ¬ models i [.subDataProperty r s] :=
      Classical.byContradiction fun hno => hnot fun i hmo =>
        Classical.byContradiction fun hnq => hno ⟨i, hmo, hnq⟩
    obtain ⟨x, v, hrv, hsv⟩ : ∃ x v, i.dataProperties r x v ∧ ¬ i.dataProperties s x v :=
      Classical.byContradiction fun hno => hnq ⟨fun _ _ => Classical.choice i.objectNonempty, fun a ha => by
        rw [List.mem_singleton.mp ha]
        intro x v hrv
        exact Classical.byContradiction fun hsv => hno ⟨x, v, hrv, hsv⟩⟩
    obtain ⟨assign, hso, hro⟩ := hmo
    let i' := i.withAnonymous assign
    have htop' : (topDataProperty == dF) = false := beq_eq_false_iff_ne.mpr (Ne.symm htop)
    have hbot' : (bottomDataProperty == dF) = false := beq_eq_false_iff_ne.mpr (Ne.symm hbot)
    let j := withDataProp i' dF htop' hbot' (fun a b => a = x ∧ b = v)
    have hjF : ∀ a b, j.dataProperties dF a b ↔ (a = x ∧ b = v) := by
      intro a b; simp only [j, withDataProp, beq_self_eq_true, ite_true]
    have hjO : ∀ t, t ≠ dF → ∀ a b, j.dataProperties t a b ↔ i.dataProperties t a b := by
      intro t ht a b
      simp only [j, i', beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ite_false]
      exact Iff.rfl
    let asg : String → String → j.Object := fun d' l =>
      if d' = d then x else j.individuals (.anonymous d' l)
    refine ⟨j, asg, ?_, ?_⟩
    · intro ax hax
      rcases List.mem_append.mp hax with hb | hob
      · simp only [subDataRuleBranch, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · intro a b hab
          obtain ⟨ha, hb⟩ := (hjF a b).mp hab
          exact (hjO r (Ne.symm hr) _ _).mpr (ha ▸ hb ▸ hrv)
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
          intro t ht a b hcon
          rw [List.mem_singleton] at ht
          subst ht
          obtain ⟨hab, hsab⟩ := hcon
          obtain ⟨ha, hb⟩ := (hjF a b).mp hab
          exact hsv (ha ▸ hb ▸ (hjO _ (Ne.symm hs) _ _).mp hsab)
        · refine ⟨v, ?_, i.literalDatatypeExt v⟩
          show j.dataProperties dF (asg d "0") v
          simp only [asg, ↓reduceIte]
          exact (hjF x v).mpr ⟨rfl, rfl⟩
      · have hag : ∀ d' ∈ axiomAnonDocs ax, ∀ loc,
            asg d' loc = (fun d' l => j.individuals (.anonymous d' l)) d' loc := by
          intro d' hd' loc
          have hne : d' ≠ d := fun he => hd (he ▸ List.mem_flatMap.mpr ⟨ax, hob, hd'⟩)
          simp only [asg, hne, ↓reduceIte]
        refine (axiomHolds_withAnonymous_agree j hag).mpr ?_
        rw [Interpretation.withAnonymous_self']
        exact (axiomHolds_withDataProp_of_fresh i' dF htop' hbot' _ fun hx =>
          ho (List.mem_flatMap.mpr ⟨ax, hob, hx⟩)).mpr (hso ax hob)
    · intro rl hrl
      refine (satisfiesDLSafeRule_withAnonymous (hna rl hrl) j asg).mpr ?_
      exact (satisfiesDLSafeRule_withDataProp i' dF htop' hbot' _ (hfr rl hrl)).mpr (hro rl hrl)

/-- Decide `SubDataPropertyOf(r s)` for `o` with the rules: `some true` when entailed,
    `some false` when not, `none` when the data-value CEGAR check does not decide. -/
def subDataRuleCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  let o' := subDataRuleBranch (freshAnonDoc o) (freshSubDataRuleProp o rules r s) r s ++ o
  if !(Ontology.realFree o' && rulesRealSafeBuiltins rules && rules.all ruleNoAnon) then none else
  match decideWithSWRLDataCegar? o' N rules with
  | .ok (some b, _) => some !b
  | _ => none

theorem subDataRuleCheck_sound {o : Ontology} {rules : List SWRLRule} {N : List IRI} {r s : IRI}
    {b : Bool} (h : subDataRuleCheck o rules N r s = some b) :
    (b = true ↔ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s]) := by
  unfold subDataRuleCheck at h
  dsimp only at h
  split at h
  · cases h
  rename_i hok
  simp at hok
  split at h
  · rename_i b0 w hd
    simp only [Option.some.injEq] at h
    subst h
    have hdec := decideWithSWRLDataCegar_sound hok.1.1 hok.1.2 hd
    obtain ⟨hf, hfr⟩ := freshSubDataRuleProp_spec o rules r s
    have hiff := subDataRuleBranch_sat_iff (N := N) hf hfr (freshAnonDoc_not_mem o)
      hok.2
    cases b0 with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      exact hiff.mp (hdec.mp rfl)
    | false =>
      simp only [Bool.not_false, true_iff]
      exact Classical.byContradiction fun hn => by
        have := hdec.mpr (hiff.mpr hn)
        cases this
  · cases h

end Sabrina.OWL2.SWRL
