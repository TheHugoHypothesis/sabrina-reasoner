import Sabrina.Services.Explain.RuntimeSound
import Sabrina.Services.Rules.SWRLReduction.FastQuery
import Sabrina.Services.ABox.SWRLAbstraction

/-!
# Minimal justifications with SWRL rules

With rules, a justification is a minimal set of axioms **and source rules**. Searching the lowered
ontology instead gives sets that are minimal in rule *instances*: the rules behind them can form a
set that contains another justification. `explainRuleInconsistency` and `explainRuleEntailment`
search the axioms and rules themselves, over the named individuals of the whole input, and decide
each subset with the exact rule-aware checks (`ruleUnsat?_exact`, `ruleEntails?_exact`).

`explainRuleInconsistency_correct` and `explainRuleEntailment_correct` give the guarantees of the
rule-free explainers under `EntailsWithRules` and `SatisfiableWithRules`. The answer is `none` when
some check is undecided or outside the certified rule fragment.
-/

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Materialize
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-! ## 1. Axioms and rules as one input -/

/-- An axiom or a rule of the input. -/
inductive Source where
  | ax (a : Axiom)
  | rule (r : SWRLRule)
  deriving DecidableEq

def axiomsOf (S : List Source) : Ontology :=
  S.filterMap fun | .ax a => some a | .rule _ => none

def rulesOf (S : List Source) : List SWRLRule :=
  S.filterMap fun | .rule r => some r | .ax _ => none

def sourcesOf (o : Ontology) (rules : List SWRLRule) : List Source :=
  o.map .ax ++ rules.map .rule

theorem mem_axiomsOf {S : List Source} {a : Axiom} : a ∈ axiomsOf S ↔ .ax a ∈ S := by
  simp only [axiomsOf, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s <;> simp at h
    exact h ▸ hs
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_rulesOf {S : List Source} {r : SWRLRule} : r ∈ rulesOf S ↔ .rule r ∈ S := by
  simp only [rulesOf, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s <;> simp at h
    exact h ▸ hs
  · exact fun h => ⟨_, h, rfl⟩

theorem axiomsOf_sourcesOf (o : Ontology) (rules : List SWRLRule) :
    axiomsOf (sourcesOf o rules) = o := by
  simp [axiomsOf, sourcesOf, List.filterMap_append, List.filterMap_map, Function.comp_def]

theorem rulesOf_sourcesOf (o : Ontology) (rules : List SWRLRule) :
    rulesOf (sourcesOf o rules) = rules := by
  simp [rulesOf, sourcesOf, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- The axioms and rules of `S` have no model, over the named individuals `N`. -/
def InconsistentR (N : List IRI) (S : List Source) : Prop :=
  ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N (axiomsOf S) (rulesOf S)

/-- The axioms and rules of `S` entail `q`, over the named individuals `N`. -/
def EntailsR (N : List IRI) (q : Axiom) (S : List Source) : Prop :=
  EntailsWithRules realDatatypeMap realBuiltinSem N (axiomsOf S) (rulesOf S) [q]

theorem modelsWithRules_of_subset {N : List IRI} {S1 S2 : List Source}
    (hsub : ∀ s ∈ S1, s ∈ S2) {i : Interpretation realDatatypeMap}
    (h : modelsWithRules realBuiltinSem N i (axiomsOf S2) (rulesOf S2)) :
    modelsWithRules realBuiltinSem N i (axiomsOf S1) (rulesOf S1) := by
  obtain ⟨assign, hs, hr⟩ := h
  exact ⟨assign, fun a ha => hs a (mem_axiomsOf.mpr (hsub _ (mem_axiomsOf.mp ha))),
    fun r hr' => hr r (mem_rulesOf.mpr (hsub _ (mem_rulesOf.mp hr')))⟩

theorem inconsistentR_mono {N : List IRI} {S1 S2 : List Source} (hsub : ∀ s ∈ S1, s ∈ S2)
    (h : InconsistentR N S1) : InconsistentR N S2 :=
  fun ⟨i, hi⟩ => h ⟨i, modelsWithRules_of_subset hsub hi⟩

theorem entailsR_mono {N : List IRI} {q : Axiom} {S1 S2 : List Source} (hsub : ∀ s ∈ S1, s ∈ S2)
    (h : EntailsR N q S1) : EntailsR N q S2 :=
  fun i hi => h i (modelsWithRules_of_subset hsub hi)

/-! ## 2. The checks -/

/-- The lowering of `o` with `rules` over `N`, when it is exact (`concreteGroundingExact`) and its
    guard class is fresh. -/
def lowerExact? (N : List IRI) (o : Ontology) (rules : List SWRLRule) :
    Option (Ontology × Option IRI) :=
  if concreteGroundingExact o rules then
    match lowerSWRLRulesGuardedWithProvenance o N rules with
    | .ok (guard?, guardAxs, prov) =>
      if guard?.all fun g => guardFresh g o rules [] then
        some (o ++ guardAxs ++ prov.map Prod.fst, guard?)
      else none
    | .error _ => none
  else none

theorem lowerExact?_ok {N : List IRI} {o L : Ontology} {rules : List SWRLRule} {guard? : Option IRI}
    (h : lowerExact? N o rules = some (L, guard?)) :
    concreteGroundingExact o rules = true ∧ ∃ guardAxs encAxs more,
      L = loweredOnt o guardAxs encAxs more ∧
      LoweringOK o N rules guard? guardAxs encAxs [] more := by
  unfold lowerExact? at h
  split at h
  · rename_i hx
    split at h
    · rename_i g? guardAxs prov hlow
      split at h
      · rename_i hf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨encAxs, more, hprov, hL⟩ := lowerGuarded_ok hlow
          (fun g hg => by subst hg; simpa using hf)
        exact ⟨hx, guardAxs, encAxs, more, by simp [loweredOnt, hprov], hL⟩
      · cases h
    · cases h
  · cases h

/-- Axioms about object properties only. -/
def isObjectPropertyAxiom : Axiom → Bool
  | .subObjectProperty .. | .subObjectPropertyChain .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties .. | .functionalObjectProperty ..
  | .inverseFunctionalObjectProperty .. | .reflexiveObjectProperty .. | .irreflexiveObjectProperty ..
  | .symmetricObjectProperty .. | .asymmetricObjectProperty .. | .transitiveObjectProperty .. => true
  | _ => false

theorem restrict_objectPropertyAxiom {dm : DatatypeMap} (I : Interpretation dm)
    (keep : IRI → I.Data → Prop) (htop : ∀ y, keep topDataProperty y) {q : Axiom}
    (hq : isObjectPropertyAxiom q = true) :
    axiomHolds (restrictData I keep htop) q ↔ axiomHolds I q := by
  have h1 : ∀ r (x y : I.Object), objectHolds (restrictData I keep htop) r x y = objectHolds I r x y :=
    fun r x y => propext (restrict_objectHolds I keep htop r x y)
  cases q <;> simp only [isObjectPropertyAxiom, Bool.false_eq_true] at hq
  case subObjectPropertyChain rs s =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (restrict_rolePath I keep htop rs x y) (restrict_objectHolds I keep htop s x y)
  all_goals
    simp only [axiomHolds]
    simp only [show ∀ r x y, objectHolds (restrictData I keep htop) r x y = objectHolds I r x y from h1]
    exact Iff.rfl

def dataQuietB (P : List IRI) (a : Axiom) : Bool :=
  !axiomDataOpen P a && (axiomDataValues a).all (fun q => !P.contains q.1) &&
    (axiomDataEdges a).all fun e => !P.contains e.2

/-- The lowering answers `q` exactly: `q` names neither the guard class nor an anonymous individual,
    and it does not depend on the data properties `P` the concrete grounding reads. -/
def transfersQuery (P : List IRI) (guard? : Option IRI) (q : Axiom) : Bool :=
  guard?.all (fun g => !axiomHasClass g q) && (axiomAnonDocs q).isEmpty &&
    (P.isEmpty || isObjectPropertyAxiom q || (negateQueryAxiom q).any (dataQuietB P))

theorem lowered_entails_iff {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {guard? : Option IRI} {guardAxs encAxs : List Axiom} {more : List (Axiom × SWRLRule)} {q : Axiom}
    (hL : LoweringOK o N rules guard? guardAxs encAxs [] more)
    (hx : concreteGroundingExact o rules = true)
    (hq : transfersQuery (concreteSourceProps o rules) guard? q = true) :
    Entails realDatatypeMap (loweredOnt o guardAxs encAxs more) [q] ↔
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [q] := by
  simp only [transfersQuery, Bool.and_eq_true, Bool.or_eq_true] at hq
  obtain ⟨⟨hg, hno⟩, hP⟩ := hq
  refine ⟨lowered_entails_sound hL (concreteAtomsOK_of_exact hx) (fun g hg' => by subst hg'; simpa using hg)
    (List.isEmpty_iff.mp hno), fun h => ?_⟩
  have key : (∀ (J : Interpretation realDatatypeMap) (keep : IRI → J.Data → Prop)
      (htop : ∀ y, keep topDataProperty y),
      (∀ p, (concreteSourceProps o rules).contains p = false → ∀ y, keep p y) →
      axiomHolds (restrictData J keep htop) q → axiomHolds J q) →
      Entails realDatatypeMap (loweredOnt o guardAxs encAxs more) [q] := by
    intro hback J ⟨assign, hJ⟩
    obtain ⟨keep, htop, hkeep, hm⟩ := lowered_restrict_model hL hx _ hJ
    obtain ⟨a3, h3⟩ := h _ hm
    refine ⟨a3, fun a ha => ?_⟩
    rw [List.mem_singleton.mp ha]
    exact hback (J.withAnonymous a3) keep htop hkeep (h3 q (List.mem_singleton_self _))
  rcases hP with (hP | hP) | hP
  · refine key fun J keep htop hkeep hr => ?_
    have hall : keep = fun _ _ => True := by
      funext p y
      exact eq_true (hkeep p (by rw [List.isEmpty_iff.mp hP]; rfl) y)
    subst hall
    have e : restrictData J (fun _ _ => True) htop = J := by
      cases J; simp [restrictData]
    rwa [e] at hr
  · exact key fun J keep htop _ hr => (restrict_objectPropertyAxiom J keep htop hP).mp hr
  · obtain ⟨nq, hn, hd⟩ : ∃ nq, negateQueryAxiom q = some nq ∧
        dataQuietB (concreteSourceProps o rules) nq = true := by
      cases hnq : negateQueryAxiom q with
      | none => simp [hnq] at hP
      | some nq => exact ⟨nq, rfl, by simpa [hnq] using hP⟩
    refine lowered_entails_complete hL hx hn (fun a ha => ?_) h
    rw [List.mem_singleton.mp ha]
    simpa [dataQuietB, and_assoc] using hd

/-- Exact consistency of `o` with `rules` by the model search over the rules
    (`decideWithSWRLFastWitness?`, `decideOpenRules?`), or `none`. -/
def rulesSat? (N : List IRI) (rules : List SWRLRule) (o : Ontology) : Option Bool :=
  let exact := concreteGroundingExact o rules
  if exact || openForm o rules then
    match (if exact then decideWithSWRLFastWitness? o N rules else decideOpenRules? o N rules) with
    | .ok (b?, _) => b?
    | .error _ => none
  else none

theorem rulesSat?_exact {N : List IRI} {rules : List SWRLRule} {o : Ontology} {b : Bool}
    (h : rulesSat? N rules o = some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold rulesSat? at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · rename_i b? w hd
      subst h
      split at hd
      · rename_i hx
        exact decideWithSWRLFastWitness_sound hx hd
      · rename_i hx
        simp only [hx, Bool.false_eq_true, Bool.false_or] at hc
        exact decideOpenRules_sound hc hd
    · cases h
  · cases h

/-- Exact consistency of `extra` with the axioms and rules of `S` by the model search over the
    rules, with datatypes that lost their definition decided by `freeSolve`; or `none`. -/
def ruleSearchSat? (N : List IRI) (extra : Ontology) (S : List Source) : Option Bool :=
  freeSolve (rulesSat? N (rulesOf S)) (rulesOf S) (extra ++ axiomsOf S)

theorem ruleSearchSat?_exact {N : List IRI} {extra : Ontology} {S : List Source} {b : Bool}
    (h : ruleSearchSat? N extra S = some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ axiomsOf S)
      (rulesOf S) :=
  freeSolve_exact (fun _ _ hs => rulesSat?_exact hs) h

/-- Exact inconsistency of the axioms and rules of `S`, or `none`: over the lowering where it is
    exact, else by the search over the rules. -/
def ruleUnsat? (N : List IRI) (S : List Source) : Option Bool :=
  let o := axiomsOf S
  let rules := rulesOf S
  if rules.isEmpty then (explainCheck o).map (!·)
  else match lowerExact? N o rules with
    | some (L, _) => (explainCheck L).map (!·)
    | none => (ruleSearchSat? N [] S).map (!·)

theorem ruleUnsat?_exact {N : List IRI} {S : List Source} {b : Bool}
    (h : ruleUnsat? N S = some b) : b = true ↔ InconsistentR N S := by
  have neg : ∀ {sat : Bool} {P : Prop}, (sat = true ↔ P) → ((!sat) = true ↔ ¬ P) := by
    intro sat P hP; rw [← hP]; cases sat <;> simp
  unfold ruleUnsat? at h
  dsimp only at h
  unfold InconsistentR
  split at h
  · rename_i hemp
    obtain ⟨sat, hsat, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.isEmpty_iff.mp hemp, satisfiableWithRules_nil_iff]
    exact neg (explainCheck_exact hsat)
  · split at h
    · rename_i L g? hlow
      obtain ⟨sat, hsat, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hx, guardAxs, encAxs, more, rfl, hL⟩ := lowerExact?_ok hlow
      exact neg ((explainCheck_exact hsat).trans (lowered_sat_iff hL hx))
    · obtain ⟨sat, hsat, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ruleSearchSat?_exact hsat
      rw [List.nil_append] at this
      exact neg this

/-- Exact entailment of `q` by the axioms and rules of `S`, or `none`: over the query's module of
    the lowering where that is exact, else by the search over the rules. -/
def ruleEntails? (N : List IRI) (q : Axiom) (S : List Source) : Option Bool :=
  let o := axiomsOf S
  let rules := rulesOf S
  if rules.isEmpty then decidesAxiomEntails explainCheck o q
  else match (lowerExact? N o rules).filter fun (_, g?) =>
      transfersQuery (concreteSourceProps o rules) g? q with
    | some (L, _) =>
      decidesAxiomEntails explainCheck (extractBotModuleFast L (axiomSig q)).1 q
    | none => (negateQueryAxiom q).bind fun neg => (ruleSearchSat? N [neg] S).map (!·)

theorem ruleEntails?_exact {N : List IRI} {q : Axiom} {S : List Source} {b : Bool}
    (h : ruleEntails? N q S = some b) : b = true ↔ EntailsR N q S := by
  unfold ruleEntails? at h
  dsimp only at h
  unfold EntailsR
  split at h
  · rename_i hemp
    rw [List.isEmpty_iff.mp hemp, entailsWithRules_nil_iff]
    exact decidesAxiomEntails_explain h
  · split at h
    · rename_i L g? hlow
      obtain ⟨hlow, hq⟩ := Option.filter_eq_some_iff.mp hlow
      obtain ⟨hx, guardAxs, encAxs, more, rfl, hL⟩ := lowerExact?_ok hlow
      refine (decidesAxiomEntails_explain h).trans (Iff.trans ?_ (lowered_entails_iff hL hx hq))
      exact ((extractBotModuleFast_valid _ (axiomSig q)).entails_iff fun q' hq' => by
        rw [List.mem_singleton.mp hq']; exact Sig.Subset.refl _).symm
    · obtain ⟨neg, hneg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨sat, hsat, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := ruleSearchSat?_exact hsat
      have h2 := counterexample_satWithRules_iff realBuiltinSem N (axiomsOf S) (rulesOf S) hneg
      rw [List.singleton_append, h2] at h1
      cases sat <;> simpa using h1

/-! ## 3. The module of the axioms, with every rule kept -/

def atomSig : SWRLAtom → Sig
  | .classAtom c _ => exprSig c
  | .objectPropertyAtom r _ _ => Sig.empty.addObj (objPropIRI r)
  | .dataPropertyAtom p _ _ => Sig.empty.addData p
  | _ => Sig.empty

/-- `seed` with the names of the rules added. -/
def rulesSig (seed : Sig) (rules : List SWRLRule) : Sig :=
  (rules.flatMap fun r => r.body ++ r.head).foldr (fun a σ => (atomSig a).union σ) seed

theorem rulesSig_spec (seed : Sig) (rules : List SWRLRule) :
    seed.Subset (rulesSig seed rules) ∧
    ∀ r ∈ rules, ∀ a ∈ r.body ++ r.head, (atomSig a).Subset (rulesSig seed rules) := by
  have key : ∀ as : List SWRLAtom,
      seed.Subset (as.foldr (fun a σ => (atomSig a).union σ) seed) ∧
      ∀ a ∈ as, (atomSig a).Subset (as.foldr (fun a σ => (atomSig a).union σ) seed) := by
    intro as
    induction as with
    | nil => exact ⟨Sig.Subset.refl _, fun _ h => nomatch h⟩
    | cons a as ih =>
      refine ⟨Sig.Subset.trans ih.1 (Sig.subset_union_right _ _), fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Sig.subset_union_left _ _
      · exact Sig.Subset.trans (ih.2 b hb) (Sig.subset_union_right _ _)
  obtain ⟨h1, h2⟩ := key (rules.flatMap fun r => r.body ++ r.head)
  exact ⟨h1, fun r hr a ha => h2 a (List.mem_flatMap.mpr ⟨r, hr, ha⟩)⟩

theorem restrictToSig_atomHolds (i : Interpretation realDatatypeMap) {σ : Sig} {a : SWRLAtom}
    (h : (atomSig a).Subset σ) (σI : IRI → i.Object) (σD : IRI → i.Data) :
    atomHolds realBuiltinSem (restrictToSig i σ) σI σD a ↔ atomHolds realBuiltinSem i σI σD a := by
  cases a with
  | classAtom c a =>
    have e : evalIArg (restrictToSig i σ) σI a = evalIArg i σI a := by cases a <;> rfl
    simp only [atomHolds]
    rw [e]
    exact restrictToSig_classHolds i h _
  | dataRangeAtom d a =>
    have e : evalDArg (restrictToSig i σ) σD a = evalDArg i σD a := by cases a <;> rfl
    simp only [atomHolds]
    rw [e]
    exact restrictToSig_dataHolds i σ _ d
  | objectPropertyAtom r a b =>
    have ea : evalIArg (restrictToSig i σ) σI a = evalIArg i σI a := by cases a <;> rfl
    have eb : evalIArg (restrictToSig i σ) σI b = evalIArg i σI b := by cases b <;> rfl
    simp only [atomHolds]
    rw [ea, eb]
    exact restrictToSig_obj_eq i
      (fun h1 h2 => h.2.1 _ (Sig.hasObj_addObj_self Sig.empty _ h1 h2)) _ _
  | dataPropertyAtom p a b =>
    have ea : evalIArg (restrictToSig i σ) σI a = evalIArg i σI a := by cases a <;> rfl
    have eb : evalDArg (restrictToSig i σ) σD b = evalDArg i σD b := by cases b <;> rfl
    simp only [atomHolds]
    rw [ea, eb]
    exact restrictToSig_data_eq i
      (fun h1 h2 => h.2.2 _ (Sig.hasData_addData_self Sig.empty _ h1 h2)) _ _
  | sameIndividualAtom a b => cases a <;> cases b <;> exact Iff.rfl
  | differentIndividualsAtom a b => cases a <;> cases b <;> exact Iff.rfl
  | builtinAtom b args =>
    have e : args.map (evalDArg (restrictToSig i σ) σD) = args.map (evalDArg i σD) :=
      List.map_congr_left fun a _ => by cases a <;> rfl
    simp only [atomHolds]
    rw [e]
    let r := restrictToSig i σ
    let i1 : Interpretation realDatatypeMap :=
      { i with classes := r.classes, thingExt := r.thingExt, nothingExt := r.nothingExt }
    let i2 : Interpretation realDatatypeMap :=
      { i1 with
        objectProperties := r.objectProperties
        topObjectExt := r.topObjectExt
        bottomObjectExt := r.bottomObjectExt }
    exact (realBuiltinSem_dataProps_irrel i2 r.dataProperties r.topDataExt r.bottomDataExt b _).trans
      ((realBuiltinSem_objects_irrel i1 r.objectProperties r.topObjectExt r.bottomObjectExt b _).trans
        (realBuiltinSem_classes_irrel i r.classes r.thingExt r.nothingExt b _))

theorem restrictToSig_rule (i : Interpretation realDatatypeMap) {σ : Sig} {N : List IRI}
    {r : SWRLRule} (h : ∀ a ∈ r.body ++ r.head, (atomSig a).Subset σ)
    (hr : satisfiesDLSafeRule realBuiltinSem N i r) :
    satisfiesDLSafeRule realBuiltinSem N (restrictToSig i σ) r := by
  intro σI σD hb hbody a ha
  exact (restrictToSig_atomHolds i (h a (List.mem_append_right _ ha)) σI σD).mpr
    (hr σI σD hb (fun b hb' =>
      (restrictToSig_atomHolds i (h b (List.mem_append_left _ hb')) σI σD).mp (hbody b hb')) a ha)

/-- A model of a module and the rules gives one of the ontology and the rules. -/
theorem models_ext_rules {o M : Ontology} {seed σ : Sig} (hv : ValidBotModule o seed M σ)
    {rules : List SWRLRule} (hr : ∀ r ∈ rules, ∀ a ∈ r.body ++ r.head, (atomSig a).Subset σ)
    {N : List IRI} {i : Interpretation realDatatypeMap}
    (h : modelsWithRules realBuiltinSem N i M rules) :
    modelsWithRules realBuiltinSem N (restrictToSig i σ) o rules := by
  obtain ⟨assign, hs, hrl⟩ := h
  refine ⟨assign, fun a ha => ?_, fun r hr' => ?_⟩
  · rw [restrictToSig_withAnonymous]
    by_cases hin : a ∈ M
    · exact (restrictToSig_axiomHolds (i.withAnonymous assign) (hv.modSig a hin)).mpr (hs a hin)
    · exact isBotLocalAxiom_sound (i.withAnonymous assign) σ (hv.localRest a ha hin)
  · rw [restrictToSig_withAnonymous]
    exact restrictToSig_rule _ (hr r hr') (hrl r hr')

/-- The sources a search needs: the ⊥-locality module of the query's and the rules' names, and every
    rule. -/
def ruleCore (o : Ontology) (rules : List SWRLRule) (seed : Sig) : List Source :=
  sourcesOf (extractBotModuleFast o (rulesSig seed rules)).1 rules

theorem ruleCore_subset {o : Ontology} {rules : List SWRLRule} {seed : Sig} :
    ∀ s ∈ ruleCore o rules seed, s ∈ sourcesOf o rules := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨a, (extractBotModuleFast_valid o _).subset a ha, rfl⟩)
  · exact List.mem_append_right _ h

/-- A model of the core part of `J` gives a model of `J`, which agrees on the names of `seed`. -/
theorem ruleCore_models {o : Ontology} {rules : List SWRLRule} {seed : Sig} {J : List Source}
    (hJ : ∀ s ∈ J, s ∈ sourcesOf o rules) :
    ∃ σ : Sig, seed.Subset σ ∧ ∀ (N : List IRI) (i : Interpretation realDatatypeMap),
      let C := J.filter ((ruleCore o rules seed).contains ·)
      modelsWithRules realBuiltinSem N i (axiomsOf C) (rulesOf C) →
      modelsWithRules realBuiltinSem N (restrictToSig i σ) (axiomsOf J) (rulesOf J) := by
  have hv := extractBotModuleFast_valid o (rulesSig seed rules)
  obtain ⟨hseed, hrs⟩ := rulesSig_spec seed rules
  have hJo : ∀ a ∈ axiomsOf J, a ∈ o := fun a ha => by
    have := mem_axiomsOf.mpr (hJ _ (mem_axiomsOf.mp ha))
    rwa [axiomsOf_sourcesOf] at this
  have hJr : ∀ r ∈ rulesOf J, r ∈ rules := fun r hr => by
    have := mem_rulesOf.mpr (hJ _ (mem_rulesOf.mp hr))
    rwa [rulesOf_sourcesOf] at this
  refine ⟨_, Sig.Subset.trans hseed hv.seedSub, fun N i ⟨assign, hs, hr⟩ => ?_⟩
  refine models_ext_rules (hv.filter hJo)
    (fun r hr a ha => Sig.Subset.trans (hrs r (hJr r hr) a ha) hv.seedSub)
    ⟨assign, fun a ha => hs a ?_, fun r hr' => hr r ?_⟩
  · obtain ⟨ha, haM⟩ := List.mem_filter.mp ha
    refine mem_axiomsOf.mpr (List.mem_filter.mpr ⟨mem_axiomsOf.mp ha, List.contains_iff_mem.mpr ?_⟩)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.contains_iff_mem.mp haM, rfl⟩)
  · refine mem_rulesOf.mpr (List.mem_filter.mpr ⟨mem_rulesOf.mp hr', List.contains_iff_mem.mpr ?_⟩)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hJr r hr', rfl⟩)

/-! ## 4. The explainers -/

/-- Decide whether `o` with its rules is inconsistent and list the justifications: at most `limit`,
    or all of them without a limit. -/
def explainRuleInconsistency (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (limit : Option Nat := some 5) (numWorkers : Nat := 8) :
    Option (Explained Source) :=
  let N := collectNamedIndividuals o rules (declaredInds decls)
  explainMinimal (ruleUnsat? N) (ruleCore o rules Sig.empty) limit numWorkers

/-- Decide whether `o` with its rules entails `q` and list the justifications: at most `limit`, or
    all of them without a limit. -/
def explainRuleEntailment (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (q : Axiom) (limit : Option Nat := some 5) (numWorkers : Nat := 8) :
    Option (Explained Source) :=
  let N := collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds q)
  explainMinimal (ruleEntails? N q) (ruleCore o rules (axiomSig q)) limit numWorkers

/-- **Inconsistency explanations with SWRL rules**, under the official semantics: the verdict is
    exact, every listed set is a minimal inconsistent set of axioms and rules, none is listed twice,
    an answer with `complete = true` lists every one, and so does every answer without a limit. -/
theorem explainRuleInconsistency_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {limit : Option Nat} {numWorkers : Nat} {r : Explained Source}
    (h : explainRuleInconsistency o decls rules limit numWorkers = some r) :
    let N := collectNamedIndividuals o rules (declaredInds decls)
    (r.holds = true ↔ ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
    (∀ J ∈ r.minimal, MinimalSet (InconsistentR N) (sourcesOf o rules) J) ∧
    r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (r.complete = true → ∀ J, MinimalSet (InconsistentR N) (sourcesOf o rules) J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) ∧
    (limit = none → r.complete = true) := by
  intro N
  have hd : Decides (ruleUnsat? N) (InconsistentR N) (ruleCore o rules Sig.empty) :=
    ⟨inconsistentR_mono, fun _ hb => ruleUnsat?_exact hb⟩
  have hs := (explainMinimal_spec hd h).of_core ruleCore_subset inconsistentR_mono
    fun J hJ hP ⟨i, hi⟩ => by
      obtain ⟨σ, -, hm⟩ := ruleCore_models (seed := Sig.empty) hJ
      exact hP ⟨_, hm N i hi⟩
  refine ⟨hs.holds.trans ?_, hs.sound, hs.distinct, hs.complete, hs.unlimited⟩
  simp only [InconsistentR, axiomsOf_sourcesOf, rulesOf_sourcesOf]

/-- **Entailment explanations with SWRL rules**, under the official semantics: as
    `explainRuleInconsistency_correct`. -/
theorem explainRuleEntailment_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {rules : List SWRLRule} {q : Axiom} {limit : Option Nat} {numWorkers : Nat}
    {r : Explained Source}
    (h : explainRuleEntailment o decls rules q limit numWorkers = some r) :
    let N := collectNamedIndividuals o rules (declaredInds decls ++ axiomNamedInds q)
    (r.holds = true ↔ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [q]) ∧
    (∀ J ∈ r.minimal, MinimalSet (EntailsR N q) (sourcesOf o rules) J) ∧
    r.minimal.Pairwise (fun F G => ¬ ∀ a, a ∈ F ↔ a ∈ G) ∧
    (r.complete = true → ∀ J, MinimalSet (EntailsR N q) (sourcesOf o rules) J →
      ∃ F ∈ r.minimal, ∀ a, a ∈ F ↔ a ∈ J) ∧
    (limit = none → r.complete = true) := by
  intro N
  have hs := (explainMinimal_spec (P := EntailsR N q)
    ⟨entailsR_mono, fun _ hb => ruleEntails?_exact hb⟩ h).of_core ruleCore_subset entailsR_mono
    fun J hJ hP i hi => by
      obtain ⟨σ, hσ, hm⟩ := ruleCore_models (seed := axiomSig q) hJ
      obtain ⟨assign, hq⟩ := hP _ (hm N i hi)
      let assign' : String → String → i.Object := assign
      refine ⟨assign', fun a ha => ?_⟩
      have := hq a ha
      rw [List.mem_singleton.mp ha] at this ⊢
      exact (restrictToSig_axiomHolds (i.withAnonymous assign') hσ).mp this
  refine ⟨hs.holds.trans ?_, hs.sound, hs.distinct, hs.complete, hs.unlimited⟩
  simp only [EntailsR, axiomsOf_sourcesOf, rulesOf_sourcesOf]

end Sabrina.OWL2.Justification
