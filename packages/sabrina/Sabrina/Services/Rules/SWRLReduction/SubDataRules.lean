import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.Services.Rules.SWRLReduction.OpenDecide
import Sabrina.Semantics.Rules.DataRelabel

/-!
# Sub-data-property entailment with DL-safe rules

A data value cannot be named, so `o` with the rules does not entail `SubDataPropertyOf(r s)`
exactly when, for a data property `dF` that neither `o` nor the rules mention, the branch
`dF ⊑ r`, `DisjointDataProperties(dF s)`, `_:u : ∃dF.rdfs:Literal` has a model with `o` and the
rules (`subDataRuleBranch_sat_iff`), for an anonymous `_:u` of a document that neither `o` nor the
rules use (`freshRuleAnonDoc`); a rule depends only on the anonymous individuals it names
(`satisfiesDLSafeRule_withAnonymous_agree`). An anonymous individual is not named, so the
individuals the rules range over do not change. `subDataRuleCheck` decides the branch with the data-value CEGAR check
(`decideOpenRules_sound`), which is exact without concrete grounding.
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

/-! ### Rules naming anonymous individuals -/

def iargAnonDocs : IArg → List String
  | .ind a => indAnonDocs a
  | .var _ => []

/-- The documents of the anonymous individuals an atom names. -/
def atomAnonDocs : SWRLAtom → List String
  | .classAtom c a => classAnonDocs c ++ iargAnonDocs a
  | .objectPropertyAtom _ a b | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    iargAnonDocs a ++ iargAnonDocs b
  | .dataPropertyAtom _ a _ => iargAnonDocs a
  | _ => []

def ruleAnonDocs (rl : SWRLRule) : List String := (rl.body ++ rl.head).flatMap atomAnonDocs

theorem evalIArg_withAnonymous_agree {dm : DatatypeMap} (i : Interpretation dm)
    {a1 a2 : String → String → i.Object} (σI : IRI → i.Object) {x : IArg}
    (hag : ∀ d ∈ iargAnonDocs x, ∀ loc, a1 d loc = a2 d loc) :
    evalIArg (i.withAnonymous a1) σI x = evalIArg (i.withAnonymous a2) σI x := by
  cases x with
  | var => rfl
  | ind a => cases a with
    | named => rfl
    | anonymous d l => exact hag d (by simp [iargAnonDocs, indAnonDocs]) l

/-- An atom depends only on the anonymous individuals it names. -/
theorem atomHolds_withAnonymous_agree (i : Interpretation realDatatypeMap)
    {a1 a2 : String → String → i.Object} (σI : IRI → i.Object) (σD : IRI → i.Data)
    {a : SWRLAtom} (hag : ∀ d ∈ atomAnonDocs a, ∀ loc, a1 d loc = a2 d loc) :
    atomHolds realBuiltinSem (i.withAnonymous a1) σI σD a ↔
      atomHolds realBuiltinSem (i.withAnonymous a2) σI σD a := by
  have l : ∀ {u v : List String}, (∀ d ∈ u ++ v, ∀ loc, a1 d loc = a2 d loc) →
      (∀ d ∈ u, ∀ loc, a1 d loc = a2 d loc) ∧ (∀ d ∈ v, ∀ loc, a1 d loc = a2 d loc) :=
    fun h => ⟨fun d hd => h d (List.mem_append_left _ hd), fun d hd => h d (List.mem_append_right _ hd)⟩
  cases a with
  | classAtom c x =>
    simp only [atomHolds, evalIArg_withAnonymous_agree i σI (l hag).2]
    exact classHolds_withAnonymous_agree i _ (l hag).1
  | dataRangeAtom d x =>
    exact (RealTransferFull.dataHolds_withAnonymous i a1 _ d).trans
      (RealTransferFull.dataHolds_withAnonymous i a2 _ d).symm
  | objectPropertyAtom r x y =>
    simp only [atomHolds, evalIArg_withAnonymous_agree i σI (l hag).1,
      evalIArg_withAnonymous_agree i σI (l hag).2]
    cases r <;> exact Iff.rfl
  | dataPropertyAtom p x y =>
    simp only [atomHolds, evalIArg_withAnonymous_agree i σI hag]; exact Iff.rfl
  | sameIndividualAtom x y =>
    simp only [atomHolds, evalIArg_withAnonymous_agree i σI (l hag).1,
      evalIArg_withAnonymous_agree i σI (l hag).2]; exact Iff.rfl
  | differentIndividualsAtom x y =>
    simp only [atomHolds, evalIArg_withAnonymous_agree i σI (l hag).1,
      evalIArg_withAnonymous_agree i σI (l hag).2]; exact Iff.rfl
  | builtinAtom b args =>
    exact (realBuiltinSem_withAnonymous_irrel i a1 b _).trans
      (realBuiltinSem_withAnonymous_irrel i a2 b _).symm

/-- **A rule depends only on the anonymous individuals it names.** -/
theorem satisfiesDLSafeRule_withAnonymous_agree {N : List IRI} {rl : SWRLRule}
    (i : Interpretation realDatatypeMap) {a1 a2 : String → String → i.Object}
    (hag : ∀ d ∈ ruleAnonDocs rl, ∀ loc, a1 d loc = a2 d loc) :
    satisfiesDLSafeRule realBuiltinSem N (i.withAnonymous a1) rl ↔
      satisfiesDLSafeRule realBuiltinSem N (i.withAnonymous a2) rl := by
  have hat : ∀ a ∈ rl.body ++ rl.head, ∀ d ∈ atomAnonDocs a, ∀ loc, a1 d loc = a2 d loc :=
    fun a ha d hd => hag d (List.mem_flatMap.mpr ⟨a, ha, hd⟩)
  unfold satisfiesDLSafeRule
  exact forall_congr' fun σI => forall_congr' fun σD => imp_congr Iff.rfl
    (imp_congr (forall₂_congr fun a ha =>
        atomHolds_withAnonymous_agree i σI σD (hat a (List.mem_append_left _ ha)))
      (forall₂_congr fun a ha =>
        atomHolds_withAnonymous_agree i σI σD (hat a (List.mem_append_right _ ha))))

/-- An anonymous document that neither `o` nor the rules use. -/
def freshRuleAnonDoc (o : Ontology) (rules : List SWRLRule) : String :=
  freshAnonDoc (o ++ (rules.flatMap ruleAnonDocs).map fun d =>
    .classAssertion (.named thing) (.anonymous d ""))

theorem freshRuleAnonDoc_spec (o : Ontology) (rules : List SWRLRule) :
    freshRuleAnonDoc o rules ∉ ontAnonDocs o ∧
      ∀ rl ∈ rules, freshRuleAnonDoc o rules ∉ ruleAnonDocs rl := by
  have h := freshAnonDoc_not_mem (o ++ (rules.flatMap ruleAnonDocs).map fun d =>
    Axiom.classAssertion (.named thing) (.anonymous d ""))
  unfold freshRuleAnonDoc
  generalize freshAnonDoc _ = d at h ⊢
  simp only [ontAnonDocs, List.flatMap_append, List.mem_append, not_or] at h
  refine ⟨h.1, fun rl hrl hd => h.2 ?_⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨_, ⟨d, ⟨rl, hrl, hd⟩, rfl⟩, by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]⟩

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
    (hd : d ∉ ontAnonDocs o) (hdr : ∀ rl ∈ rules, d ∉ ruleAnonDocs rl) :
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
      have hag : ∀ d' ∈ ruleAnonDocs rl, ∀ loc,
          asg d' loc = (fun d' l => j.individuals (.anonymous d' l)) d' loc := by
        intro d' hd' loc
        have hne : d' ≠ d := fun he => hdr rl hrl (he ▸ hd')
        simp only [asg, hne, ↓reduceIte]
      refine (satisfiesDLSafeRule_withAnonymous_agree j hag).mpr ?_
      rw [Interpretation.withAnonymous_self']
      exact (satisfiesDLSafeRule_withDataProp i' dF htop' hbot' _ (hfr rl hrl)).mpr (hro rl hrl)

/-- Decide `SubDataPropertyOf(r s)` for `o` with the rules on the open-value branch: `some true`
    when entailed, `some false` when not, `none` when the data-value CEGAR check does not
    decide. -/
def subDataRuleCegarCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  let o' := subDataRuleBranch (freshRuleAnonDoc o rules) (freshSubDataRuleProp o rules r s) r s ++ o
  if !openForm o' rules then none else
  match decideOpenRules? o' N rules with
  | .ok (some b, _) => some !b
  | _ => none

theorem subDataRuleCegarCheck_sound {o : Ontology} {rules : List SWRLRule} {N : List IRI}
    {r s : IRI} {b : Bool} (h : subDataRuleCegarCheck o rules N r s = some b) :
    (b = true ↔ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s]) := by
  unfold subDataRuleCegarCheck at h
  dsimp only at h
  split at h
  · cases h
  rename_i hok
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hok
  split at h
  · rename_i b0 w hd
    simp only [Option.some.injEq] at h
    subst h
    have hdec := decideOpenRules_sound hok hd
    obtain ⟨hf, hfr⟩ := freshSubDataRuleProp_spec o rules r s
    have hiff := subDataRuleBranch_sat_iff (N := N) hf hfr (freshRuleAnonDoc_spec o rules).1
      (freshRuleAnonDoc_spec o rules).2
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

/-! ## Representative values

When a rule copies the value into its head, the CEGAR check on the open-value branch need not
converge: each counter-model offers a new value. Every data element of a model agrees, on the
data ranges that `o`, the branch and the rules test (`relabelAtoms`), with one of finitely many
literals; swapping the two moves the witness value onto the literal and keeps the model
(`modelsWithRules_swap`). So the open branch is satisfiable iff the branch with the witness
fixed to one representative literal is (`subDataRuleBranch_sat_iff_reps`), and with the value
fixed CEGAR grounds the rules once.

The representatives are untrusted candidates. Each one's cell over the atoms, and the claim that
the cells cover every data element, are proved by `decideRealOntology?` (`repCover_sound`). -/

/-- `R` is empty in every interpretation, by the real-semantics decision. -/
def dataRangeEmpty (R : DataRange) : Bool :=
  SROIQD.Termination.WiderData.decideRealOntology? [.classAssertion (.dataSome topDataProperty R) (.named "urn:sabrina:probe")]
    == some false

theorem dataRangeEmpty_sound {R : DataRange} (h : dataRangeEmpty R = true)
    (i : Interpretation realDatatypeMap) (y : i.Data) : ¬ dataHolds i y R := by
  intro hy
  have hd : SROIQD.Termination.WiderData.decideRealOntology? [.classAssertion (.dataSome topDataProperty R)
      (.named "urn:sabrina:probe")] = some false := by
    simpa [dataRangeEmpty] using h
  have hns : ¬ Satisfiable realDatatypeMap [.classAssertion (.dataSome topDataProperty R)
      (.named "urn:sabrina:probe")] := fun hs =>
    Bool.false_ne_true ((SROIQD.Termination.WiderData.decideRealOntology_iff hd).mpr hs)
  refine hns ⟨i, fun _ _ => Classical.choice i.objectNonempty, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  exact ⟨y, i.topDataExt _ y, (dataHolds_withAnonymous' i _ y R).mpr hy⟩

/-- The cell of a membership vector: each atom or its complement. -/
def cellRange (ps : List (DataRange × Bool)) : DataRange :=
  DataRange.intersect (ps.map fun p => if p.2 then p.1 else .complement p.1)

theorem cellRange_agree {d : DatatypeMap} (i : Interpretation d) {ps : List (DataRange × Bool)}
    {y z : i.Data} (hy : dataHolds i y (cellRange ps)) (hz : dataHolds i z (cellRange ps)) :
    ∀ p ∈ ps, dataHolds i y p.1 ↔ dataHolds i z p.1 := by
  intro p hp
  have hy' := (dataHolds_intersect i y _).mp hy _ (List.mem_map_of_mem hp)
  have hz' := (dataHolds_intersect i z _).mp hz _ (List.mem_map_of_mem hp)
  cases hb : p.2 <;> simp only [hb] at hy' hz' <;> simp [dataHolds] at hy' hz' <;> simp [hy', hz']

/-- The membership vector of the literal `c` over `U`, as far as it is provable. -/
def litBits (U : List DataRange) (c : Literal) : List (DataRange × Bool) :=
  U.map fun u => (u, dataRangeEmpty (.intersection (.oneOf [c]) (.complement u)))

/-- One literal per membership vector. -/
def repDedup (U : List DataRange) (cands : List Literal) : List Literal :=
  (cands.foldl (fun acc c =>
    let bs := (litBits U c).map Prod.snd
    if acc.any (fun p => p.2 == bs) then acc else acc ++ [(c, bs)]) []).map Prod.fst

/-- Each representative lies in its cell, and the cells cover every data element. -/
def repCheck (U : List DataRange) (reps : List Literal) : Bool :=
  reps.all (fun c => dataRangeEmpty (.intersection (.oneOf [c]) (.complement (cellRange (litBits U c)))))
    && dataRangeEmpty (DataRange.intersect (reps.map fun c => .complement (cellRange (litBits U c))))

/-- The representatives of `cands` over `U`, when `repCheck` proves them. -/
def repCover? (U : List DataRange) (cands : List Literal) : Option (List Literal) :=
  if repCheck U (repDedup U cands) then some (repDedup U cands) else none

theorem repCover_sound {U : List DataRange} {cands reps : List Literal}
    (h : repCover? U cands = some reps) (i : Interpretation realDatatypeMap) (y : i.Data) :
    ∃ c ∈ reps, ∀ t ∈ U, dataHolds i y t ↔ dataHolds i (i.literalValue c) t := by
  unfold repCover? at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    generalize repDedup U cands = reps at hc
    simp only [repCheck, Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨hin, hcov⟩ := hc
    have hy := dataRangeEmpty_sound hcov i y
    obtain ⟨c, hcm, hyc⟩ : ∃ c ∈ reps, dataHolds i y (cellRange (litBits U c)) :=
      Classical.byContradiction fun hn => hy ((dataHolds_intersect i y _).mpr fun R hR => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
        exact fun hcell => hn ⟨c, hc, hcell⟩)
    have hcc : dataHolds i (i.literalValue c) (cellRange (litBits U c)) :=
      Classical.byContradiction fun hn => dataRangeEmpty_sound (hin c hcm) i (i.literalValue c)
        ⟨⟨c, List.mem_singleton_self c, rfl⟩, hn⟩
    exact ⟨c, hcm, fun t ht => cellRange_agree i hyc hcc (t, _) (List.mem_map_of_mem (f := fun u =>
      (u, dataRangeEmpty (.intersection (.oneOf [c]) (.complement u)))) ht)⟩
  · cases h

/-- Candidate representatives: the literals of the atoms, neighbours of their numeric literals,
    and one literal of each common datatype. Untrusted: `repCover?` checks them. -/
def repCandidates (U : List DataRange) : List Literal :=
  let rec lits : DataRange → List Literal
    | .oneOf ls => ls
    | .restriction _ fs => fs.map Facet.bound
    | .complement r => lits r
    | .intersection a b | .union a b => lits a ++ lits b
    | .datatype _ => []
  let base := U.flatMap lits
  let near := base.flatMap fun l => match decodeLiteral l with
    | some (.number q) =>
      [q - 1, q + 1, q - 1/2, q + 1/2, q - 1/1000, q + 1/1000].filterMap fun q' =>
        valueToLiteral? (.number q')
    | _ => []
  let generic : List Literal :=
    [⟨"a", xsd "string"⟩, ⟨"true", xsd "boolean"⟩, ⟨"false", xsd "boolean"⟩,
     ⟨"0", xsd "integer"⟩, ⟨"1/2", owlRational⟩, ⟨"urn:sabrina:a", xsd "anyURI"⟩,
     ⟨"00", xsd "hexBinary"⟩, ⟨"0.5", xsd "double"⟩, ⟨"0.5", xsd "float"⟩,
     ⟨"2000-01-01T00:00:00Z", xsd "dateTime"⟩]
  (base ++ near ++ generic).eraseDups

/-- The branch with the witness value fixed to the literal `c`. -/
def subDataRuleBranchAt (d dF r s : IRI) (c : Literal) : List Axiom :=
  [.subDataProperty dF r, .disjointDataProperties [dF, s],
   .classAssertion (.dataSome dF (.oneOf [c])) (.anonymous d "0")]

theorem branch_sat_of_branchAt {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {d dF r s : IRI} {c : Literal}
    (h : SatisfiableWithRules realDatatypeMap realBuiltinSem N (subDataRuleBranchAt d dF r s c ++ o)
      rules) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (subDataRuleBranch d dF r s ++ o) rules := by
  obtain ⟨i, assign, hs, hr⟩ := h
  refine ⟨i, assign, fun ax hax => ?_, hr⟩
  rcases List.mem_append.mp hax with hb | ho
  · simp only [subDataRuleBranch, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hs _ (by simp [subDataRuleBranchAt])
    · exact hs _ (by simp [subDataRuleBranchAt])
    · obtain ⟨y, hy, -⟩ := hs _ (by simp [subDataRuleBranchAt] : Axiom.classAssertion
        (.dataSome dF (.oneOf [c])) (.anonymous d "0") ∈ subDataRuleBranchAt d dF r s c ++ o)
      exact ⟨y, hy, (i.withAnonymous assign).literalDatatypeExt y⟩
  · exact hs ax (List.mem_append_right _ ho)

/-- **The open branch is satisfiable iff a representative branch is.** -/
theorem branchAt_sat_of_branch {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {d dF r s : IRI} {reps : List Literal}
    (hsafe : ∀ rl ∈ rules, rl.relabelSafe = true)
    (hcov : ∀ (i : Interpretation realDatatypeMap) (y : i.Data), ∃ c ∈ reps,
      ∀ t ∈ relabelAtoms (subDataRuleBranch d dF r s ++ o) rules,
        dataHolds i y t ↔ dataHolds i (i.literalValue c) t)
    (h : SatisfiableWithRules realDatatypeMap realBuiltinSem N (subDataRuleBranch d dF r s ++ o)
      rules) :
    ∃ c ∈ reps, SatisfiableWithRules realDatatypeMap realBuiltinSem N
      (subDataRuleBranchAt d dF r s c ++ o) rules := by
  obtain ⟨i, assign, hs, hr⟩ := h
  obtain ⟨y, hy, -⟩ := hs (.classAssertion (.dataSome dF (.datatype literalDatatype))
    (.anonymous d "0")) (by simp [subDataRuleBranch])
  obtain ⟨c, hc, hU⟩ := hcov i y
  obtain ⟨⟨hs', hr'⟩, hdp⟩ := modelsWithRules_swap N hsafe i y (i.literalValue c) hU assign ⟨hs, hr⟩
  refine ⟨c, hc, i.relabelData (swapData y (i.literalValue c)), assign, fun ax hax => ?_, hr'⟩
  rcases List.mem_append.mp hax with hb | ho
  · simp only [subDataRuleBranchAt, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact hs' _ (by simp [subDataRuleBranch])
    · exact hs' _ (by simp [subDataRuleBranch])
    · exact ⟨i.literalValue c, (hdp dF _).mpr hy, c, List.mem_singleton_self c, rfl⟩
  · exact hs' ax (List.mem_append_right _ ho)

/-- Decide the branch with witness value `c` by the data-value CEGAR check. -/
def branchAtDecide (o : Ontology) (rules : List SWRLRule) (N : List IRI) (d dF r s : IRI)
    (c : Literal) : Option Bool :=
  let oc := subDataRuleBranchAt d dF r s c ++ o
  if openForm oc rules then
    match decideOpenRules? oc N rules with
    | .ok (some b, _) => some b
    | _ => none
  else none

theorem branchAtDecide_sound {o : Ontology} {rules : List SWRLRule} {N : List IRI}
    {d dF r s : IRI} {c : Literal} {b : Bool}
    (h : branchAtDecide o rules N d dF r s c = some b) :
    (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N
      (subDataRuleBranchAt d dF r s c ++ o) rules) := by
  unfold branchAtDecide at h
  dsimp only at h
  split at h
  · rename_i hf
    split at h
    · rename_i b0 w hd
      obtain rfl := Option.some.inj h
      exact decideOpenRules_sound hf hd
    · cases h
  · cases h

/-- The rule base admits the representative check. -/
def repRulesOk (rules : List SWRLRule) : Bool := rules.all SWRLRule.relabelSafe

/-- Decide the pair on the representative branches: `some false` when one is satisfiable,
    `some true` when all are unsatisfiable, `none` otherwise. -/
def subDataRuleRepCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  if !repRulesOk rules then none else
  let d := freshRuleAnonDoc o rules
  let dF := freshSubDataRuleProp o rules r s
  match repCover? (relabelAtoms (subDataRuleBranch d dF r s ++ o) rules)
      (repCandidates (relabelAtoms (subDataRuleBranch d dF r s ++ o) rules)) with
  | none => none
  | some reps =>
    let res := reps.map (branchAtDecide o rules N d dF r s)
    if res.any (· == some true) then some false
    else if res.all (· == some false) then some true
    else none

theorem subDataRuleRepCheck_sound {o : Ontology} {rules : List SWRLRule} {N : List IRI}
    {r s : IRI} {b : Bool} (h : subDataRuleRepCheck o rules N r s = some b) :
    (b = true ↔ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s]) := by
  unfold subDataRuleRepCheck at h
  split at h
  · cases h
  rename_i hok
  have hok' : repRulesOk rules = true := by simpa using hok
  have hsafe := List.all_eq_true.mp hok'
  dsimp only at h
  generalize hd : freshRuleAnonDoc o rules = d at h
  generalize hdF : freshSubDataRuleProp o rules r s = dF at h
  split at h
  · cases h
  rename_i reps hrep
  obtain ⟨hf, hfr⟩ := freshSubDataRuleProp_spec o rules r s
  rw [hdF] at hf hfr
  have hdm := freshRuleAnonDoc_spec o rules
  rw [hd] at hdm
  have hiff := subDataRuleBranch_sat_iff (N := N) hf hfr hdm.1 hdm.2
  have hcov := fun i y => repCover_sound hrep i y
  split at h
  · rename_i hany
    obtain rfl := Option.some.inj h
    simp only [Bool.false_eq_true, false_iff]
    obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hany
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    have hsat := (branchAtDecide_sound (beq_iff_eq.mp hxe)).mp rfl
    exact hiff.mp (branch_sat_of_branchAt hsat)
  · split at h
    · rename_i hall
      obtain rfl := Option.some.inj h
      simp only [true_iff]
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨c, hc, hsat⟩ := branchAt_sat_of_branch hsafe hcov (hiff.mpr hn)
      have hfalse := List.all_eq_true.mp hall _ (List.mem_map_of_mem hc)
      have := (branchAtDecide_sound (beq_iff_eq.mp hfalse)).mpr hsat
      cases this
    · cases h

/-- The open-value branch first, then the representative branches. -/
def subDataRuleCheckCore (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  match subDataRuleCegarCheck o rules N r s with
  | some b => some b
  | none => subDataRuleRepCheck o rules N r s

theorem subDataRuleCheckCore_sound {o : Ontology} {rules : List SWRLRule} {N : List IRI} {r s : IRI}
    {b : Bool} (h : subDataRuleCheckCore o rules N r s = some b) :
    (b = true ↔ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s]) := by
  unfold subDataRuleCheckCore at h
  split at h
  · rename_i b0 h0
    obtain rfl := Option.some.inj h
    exact subDataRuleCegarCheck_sound h0
  · exact subDataRuleRepCheck_sound h

/-- Decide `SubDataPropertyOf(r s)` for `o` with the rules, on their form without datatype
    definitions (`ruledForm`): the representatives of the values are computed over the ranges of
    that form. -/
def subDataRuleCheck (o : Ontology) (rules : List SWRLRule) (N : List IRI) (r s : IRI) :
    Option Bool :=
  (ruledForm o rules).bind fun (o', rules') => subDataRuleCheckCore o' rules' N r s

theorem subDataRuleCheck_sound {o : Ontology} {rules : List SWRLRule} {N : List IRI} {r s : IRI}
    {b : Bool} (h : subDataRuleCheck o rules N r s = some b) :
    (b = true ↔ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s]) := by
  obtain ⟨⟨o', rules'⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  rw [ent_unfoldRuled_iff (ruledForm_spec hf).1 fun _ _ _ _ => Iff.rfl]
  exact subDataRuleCheckCore_sound h

end Sabrina.OWL2.SWRL
