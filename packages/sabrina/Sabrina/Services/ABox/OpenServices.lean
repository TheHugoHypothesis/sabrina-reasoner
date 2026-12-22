import Sabrina.Services.ABox.MaterializeCertify

/-!
# Classification, realization and materialization over data values that are not asserted

When a rule reads a data property whose values are not all asserted, lowering the rules to axioms
misses instances, and only the case search decides `o` with the rules (`SWRL.openDecide`). The
services here use it for single facts:

* `baseFacts`: the facts of the lowering. It is incomplete here but sound (`baseFacts_sound`).
* `fillFacts`: each candidate that these facts do not reach and no known model refutes is decided on its
  counterexample branch (`cex`). An answer adds the fact, or a model that refutes it and more.
* The result is checked: every candidate is reached or refuted (`subsOK`, `typesOK`, ...). So the
  facts are complete whatever the search did, and sound since each was proved.

`openClassify_correct`, `openRealize_correct` and `openMaterialize_correct` are the results.
-/

namespace Sabrina.OWL2.OpenServices

open Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.Materialize Sabrina.OWL2.MaterializeCertify
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (EntityDecl)
open Sabrina.OWL2.Classification (ClassHierarchy RealizationResult)
open Sabrina.OWL2.Classifiers (computeDirectTypesFast mem_computeDirectTypesFast)

/-- `o` with the rules entails `φ` under the official semantics. -/
abbrev Ent (N : List IRI) (o : Ontology) (rules : List SWRLRule) (φ : Axiom) : Prop :=
  EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ]

/-! ## 1. Deciding one fact -/

/-- The branch in which `φ` fails, with anonymous witnesses of document `d`. -/
def cex (d : String) : Axiom → Option (List Axiom)
  | .subClassOf (.named a) (.named b) =>
    some [.classAssertion (.intersection (.named a) (.complement (.named b))) (.anonymous d "0")]
  | .classAssertion (.named c) (.named a) =>
    some [.classAssertion (.complement (.named c)) (.named a)]
  | .sameIndividuals [.named a, .named b] => some [.differentIndividuals [.named a, .named b]]
  | .subObjectProperty (.named r) (.named s) =>
    some [.objectAssertion (.named r) (.anonymous d "0") (.anonymous d "1"),
      .negativeObjectAssertion (.named s) (.anonymous d "0") (.anonymous d "1")]
  | .objectAssertion (.named r) (.named a) (.named b) =>
    some [.negativeObjectAssertion (.named r) (.named a) (.named b)]
  | .dataAssertion p (.named a) l => some [.negativeDataAssertion p (.named a) l]
  | _ => none

/-- A model of `o` with the rules, changed on the individuals of a fresh document. -/
theorem sat_with_fresh {o bs : Ontology} {rules : List SWRLRule} {N : List IRI} {d : String}
    (hd : d ∉ ontAnonDocs o) (hdr : ∀ rl ∈ rules, d ∉ ruleAnonDocs rl)
    {i : Interpretation realDatatypeMap} {assign asg : String → String → i.Object}
    (hs : satisfies (i.withAnonymous assign) o)
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N (i.withAnonymous assign) r)
    (hag : ∀ d', d' ≠ d → ∀ l, asg d' l = assign d' l)
    (hb : satisfies (i.withAnonymous asg) bs) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (bs ++ o) rules := by
  refine ⟨i, asg, fun ax hax => ?_, fun rl hrl => ?_⟩
  · rcases List.mem_append.mp hax with h | h
    · exact hb ax h
    · exact (axiomHolds_withAnonymous_agree i fun d' hd' loc =>
        hag d' (fun he => hd (he ▸ List.mem_flatMap.mpr ⟨ax, h, hd'⟩)) loc).mpr (hs ax h)
  · exact (satisfiesDLSafeRule_withAnonymous_agree i fun d' hd' loc =>
      hag d' (fun he => hdr rl hrl (he ▸ hd')) loc).mpr (hr rl hrl)

/-- When `φ` is not entailed, its counterexample branch is satisfiable. -/
theorem cex_sat {o bs : Ontology} {rules : List SWRLRule} {N : List IRI} {d : String} {φ : Axiom}
    (hd : d ∉ ontAnonDocs o) (hdr : ∀ rl ∈ rules, d ∉ ruleAnonDocs rl) (hc : cex d φ = some bs)
    (hn : ¬ Ent N o rules φ) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N (bs ++ o) rules := by
  classical
  obtain ⟨i, ⟨assign, hs, hr⟩, hnq⟩ : ∃ i : Interpretation realDatatypeMap,
      modelsWithRules realBuiltinSem N i o rules ∧ ¬ models i [φ] :=
    Classical.byContradiction fun hno => hn fun i hmo =>
      Classical.byContradiction fun hnq => hno ⟨i, hmo, hnq⟩
  have hf : ¬ axiomHolds (i.withAnonymous assign) φ := fun h =>
    hnq ⟨assign, fun a ha => by rw [List.mem_singleton.mp ha]; exact h⟩
  have same : satisfies (i.withAnonymous assign) bs →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N (bs ++ o) rules := fun hb =>
    sat_with_fresh hd hdr hs hr (fun _ _ _ => rfl) hb
  unfold cex at hc
  split at hc <;> first | cases hc | skip
  · rename_i a b
    obtain ⟨(x : i.Object), hx⟩ := Classical.not_forall.mp hf
    obtain ⟨hxa, hxb⟩ := Classical.not_imp.mp hx
    let asg : String → String → i.Object := fun d' l => if d' = d then x else assign d' l
    have h0 : asg d "0" = x := if_pos rfl
    refine sat_with_fresh (i := i) (assign := assign) (asg := asg) hd hdr hs hr
      (fun d' hne l => if_neg hne) (fun ax hax => ?_)
    rw [List.mem_singleton.mp hax]
    show classHolds (i.withAnonymous asg) (asg d "0") _
    rw [h0]
    exact ⟨hxa, hxb⟩
  · exact same fun ax hax => by rw [List.mem_singleton.mp hax]; exact hf
  · refine same fun ax hax => ?_
    rw [List.mem_singleton.mp hax]
    refine List.pairwise_cons.mpr ⟨fun u hu => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hu]
    intro he
    refine hf fun u hu v hv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact he
    · exact he.symm
    · rfl
  · rename_i r s
    obtain ⟨(x : i.Object), hx⟩ := Classical.not_forall.mp hf
    obtain ⟨(y : i.Object), hy⟩ := Classical.not_forall.mp hx
    obtain ⟨hr', hs'⟩ := Classical.not_imp.mp hy
    let asg : String → String → i.Object := fun d' l =>
      if d' = d then (if l = "0" then x else y) else assign d' l
    have h0 : asg d "0" = x := by simp [asg]
    have h1 : asg d "1" = y := by simp [asg]
    refine sat_with_fresh (i := i) (assign := assign) (asg := asg) hd hdr hs hr
      (fun d' hne l => if_neg hne) (fun ax hax => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl
    · show objectHolds (i.withAnonymous asg) (.named r) (asg d "0") (asg d "1")
      rw [h0, h1]; exact hr'
    · show ¬ objectHolds (i.withAnonymous asg) (.named s) (asg d "0") (asg d "1")
      rw [h0, h1]; exact hs'
  · exact same fun ax hax => by rw [List.mem_singleton.mp hax]; exact hf
  · exact same fun ax hax => by rw [List.mem_singleton.mp hax]; exact hf

/-- Decide whether `o` with the rules entails `φ`: `unsat` when it does, a counterexample when it
    does not. -/
def decideFact (o : Ontology) (N : List IRI) (rules : List SWRLRule) (φ : Axiom) : OpenResult :=
  match cex (freshRuleAnonDoc o rules) φ with
  | some bs => openDecide (bs ++ o) N rules
  | none => .unknown

theorem decideFact_unsat {o : Ontology} {N : List IRI} {rules : List SWRLRule} {φ : Axiom}
    (h : decideFact o N rules φ = .unsat) : Ent N o rules φ := by
  unfold decideFact at h
  split at h
  · rename_i bs hc
    obtain ⟨hd, hdr⟩ := freshRuleAnonDoc_spec o rules
    exact Classical.byContradiction fun hn => openDecide_unsat_sound h (cex_sat hd hdr hc hn)
  · cases h

/-! ## 2. Models as refutations -/

/-- A pool entry refutes only facts that are not entailed. -/
def Refutes (N : List IRI) (o : Ontology) (rules : List SWRLRule) (p : PoolM) : Prop :=
  p.Faithful ∧ ∀ φ, axiomAnonDocs φ = [] → Ontology.realFree [φ] = true → φ.readsNoDatatype →
    (∀ defs hlit hbi,
      ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi) φ) →
    ¬ Ent N o rules φ

theorem refutes_of_openDecide {o extra : Ontology} {N : List IRI} {rules : List SWRLRule}
    {c : List Axiom} {m : SROIQD.SROIQDModel}
    (h : openDecide (extra ++ o) N rules = .sat c m) : Refutes N o rules (mkPoolM m) := by
  obtain ⟨o', rules', hu, hd⟩ := openDecide_sat h
  obtain ⟨hrf, hsafe, defs, hlit, hbi, hs, hr⟩ := openDecideCore_sat hd
  refine ⟨mkPoolM_faithful m, fun φ hno hφ hnd hn hE => ?_⟩
  have hE' : EntailsWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules [φ] :=
    fun i ⟨assign, hs, hr⟩ => hE i ⟨assign, fun ax hax => hs ax (List.mem_append_right _ hax), hr⟩
  have hD := (entailsWithRules_real_iff_builtins N hrf hsafe hφ).mpr (ent_unfoldRuled hu hnd hE')
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  obtain ⟨assign, hq⟩ := hD j ⟨fun d l => j.individuals (.anonymous d l),
    by rw [Interpretation.withAnonymous_self']; exact hs,
    by rw [Interpretation.withAnonymous_self']; exact hr⟩
  have h2 := (axiomHolds_withAnonymous_agree j (a1 := fun d l => j.individuals (.anonymous d l))
    (a2 := assign) (fun d hd => by simp [hno] at hd)).mpr (hq φ (List.mem_singleton_self _))
  rw [Interpretation.withAnonymous_self'] at h2
  exact hn defs hlit hbi h2

/-- `a` has an instance in an entry. -/
def nonemptyP (p : PoolM) (a : IRI) : Bool :=
  a != thing && a != nothing && (p.classWorlds.getD a #[]).any fun w =>
    if w < p.m.graph.additionalWorlds + 1 then p.atoms.contains (a, w) else false

theorem nonemptyP_fails {p : PoolM} (hp : p.Faithful) {a : IRI} (h : nonemptyP p a = true)
    (defs hlit hbi) : ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.subClassOf (.named a) (.named nothing)) := by
  simp only [nonemptyP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨haT, haN⟩, hw⟩ := h
  obtain ⟨w, -, hw⟩ := Array.any_eq_true'.mp hw
  split at hw
  · rename_i hlt
    rw [hp.1] at hw
    let x : p.m.graph.World := ⟨w, hlt⟩
    have hx := (atomIdx_iff p.m a x).mp hw
    intro hs
    exact (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi).nothingExt x
      (hs x (by simp [classHolds, haT, haN, hx]))
  · cases hw

/-! ## 3. The checks: every candidate is reached or refuted -/

section Checks
variable (g : Graph) (pool : Array PoolM)

/-- `a` is reached to be empty. -/
def emptyReached (a : IRI) : Bool := (reachSet g (.cls a)).contains (.cls nothing)

def unsatOK (NC : List IRI) : Bool :=
  NC.all fun a => emptyReached g a || pool.any (nonemptyP · a)

def subsOK (NC : List IRI) : Bool :=
  NC.all fun a =>
    let R := reachSet g (.cls a)
    NC.all fun b => subReached R b || pool.any (subP · a b)

def typesOK (inds NC : List IRI) : Bool :=
  inds.all fun a =>
    let R := reachSet g (.ind a)
    NC.all fun c => typeReached R c || pool.any (typeP · c a)

def samesOK (inds : List IRI) : Bool :=
  inds.all fun a =>
    let R := reachSet g (.ind a)
    inds.all fun b => sameReached R b || pool.any (sameP · a b)

def objsOK (ps : List IRI) : Bool :=
  ps.all fun r =>
    let R := reachSet g (.obj r)
    ps.all fun s => r == s || objReached R s || pool.any (objP · r s)

end Checks

section Complete
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule} {g : Graph} {pool : Array PoolM}
  (hp : ∀ p ∈ pool, Refutes N o rules p)
include hp

theorem not_refuted {φ : Axiom} {ref : PoolM → Bool} (hφ : axiomAnonDocs φ = [])
    (hrf : Ontology.realFree [φ] = true) (hnd : φ.readsNoDatatype)
    (hfail : ∀ p, p.Faithful → ∀ defs hlit hbi, ref p = true →
      ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi) φ)
    (hent : Ent N o rules φ) : pool.any ref = false := by
  cases hany : pool.any ref with
  | false => rfl
  | true =>
    obtain ⟨p, hm, hr⟩ := array_any_mem hany
    exact absurd hent ((hp p hm).2 φ hφ hrf hnd fun defs hlit hbi => hfail p (hp p hm).1 defs hlit hbi hr)

theorem unsatOK_spec {NC : List IRI} (h : unsatOK g pool NC = true) {a : IRI} (ha : a ∈ NC)
    (hent : Ent N o rules (.subClassOf (.named a) (.named nothing))) : emptyReached g a = true := by
  have h1 := List.all_eq_true.mp h a ha
  rwa [not_refuted hp (by simp [axiomAnonDocs, classAnonDocs]) (sub_rf a nothing) (fun _ _ _ _ => Iff.rfl)
    (fun p hf _ _ _ h => nonemptyP_fails hf h _ _ _) hent, Bool.or_false] at h1

theorem subsOK_spec {NC : List IRI} (h : subsOK g pool NC = true) {a b : IRI} (ha : a ∈ NC)
    (hb : b ∈ NC) (hent : Ent N o rules (.subClassOf (.named a) (.named b))) :
    subReached (reachSet g (.cls a)) b = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  rwa [not_refuted hp (by simp [axiomAnonDocs, classAnonDocs]) (sub_rf a b) (fun _ _ _ _ => Iff.rfl)
    (fun p hf _ _ _ h => subP_fails p hf _ _ _ h) hent, Bool.or_false] at h1

theorem typesOK_spec {inds NC : List IRI} (h : typesOK g pool inds NC = true) {a c : IRI}
    (ha : a ∈ inds) (hc : c ∈ NC) (hent : Ent N o rules (.classAssertion (.named c) (.named a))) :
    typeReached (reachSet g (.ind a)) c = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a ha) c hc
  rwa [not_refuted hp (by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]) (type_rf c a) (fun _ _ _ _ => Iff.rfl)
    (fun p hf _ _ _ h => typeP_fails p hf _ _ _ h) hent, Bool.or_false] at h1

theorem samesOK_spec {inds : List IRI} (h : samesOK g pool inds = true) {a b : IRI}
    (ha : a ∈ inds) (hb : b ∈ inds)
    (hent : Ent N o rules (.sameIndividuals [.named a, .named b])) :
    sameReached (reachSet g (.ind a)) b = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  rwa [not_refuted hp (by simp [axiomAnonDocs, indAnonDocs]) (same_rf a b) (fun _ _ _ _ => Iff.rfl)
    (fun p hf _ _ _ h => sameP_fails p hf _ _ _ h) hent, Bool.or_false] at h1

theorem objsOK_spec {ps : List IRI} (h : objsOK g pool ps = true) {r s : IRI} (hr : r ∈ ps)
    (hs : s ∈ ps) (hne : r ≠ s) (hent : Ent N o rules (.subObjectProperty (.named r) (.named s))) :
    objReached (reachSet g (.obj r)) s = true := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h r hr) s hs
  rwa [not_refuted hp (by simp [axiomAnonDocs]) (obj_rf r s) (fun _ _ _ _ => Iff.rfl)
    (fun p hf _ _ _ h => objP_fails p hf _ _ _ h) hent, Bool.or_false,
    beq_eq_false_iff_ne.mpr hne, Bool.false_or] at h1

end Complete

/-! ## 4. The facts of the lowering -/

/-- Facts the lowered ontology `L` entails, where the lowering is sound; else those of `o` alone,
    as also when no individual is named: DL-safe rules then say nothing, and the axioms of their
    lowering only cost time.
    `false`: the ontology is inconsistent already without the missing rule instances. -/
def baseFacts (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (w : Nat) (strategy : Strategy) : List Axiom :=
  let own := fun (_ : Unit) =>
    match materializeRuleFreePipeline o decls opts w strategy with
    | some res => if res.consistent then res.inferredAxioms else []
    | none => []
  if rules.isEmpty || (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)).isEmpty then
    own () else
  match SWRL.lowerRulesGuarded o decls rules with
  | .error _ => own ()
  | .ok (L, _, guard?) =>
    if !(concreteAtomsOK rules && guard?.all fun g => SWRL.guardFresh g o rules []) then own () else
    match swrlEngine L decls opts w strategy guard? with
    | none => own ()
    | some res =>
      if !res.consistent then [] else
      let subData := (subDataStep L decls opts w strategy).getD []
      selectSubProperties opts o (filterFreshInferred o
        (res.inferredAxioms ++ subData ++ L.filter isNamedFact) (swrlKeep guard?))

theorem ent_of_entails {N : List IRI} {o : Ontology} {rules : List SWRLRule} {φ : Axiom}
    (h : Entails realDatatypeMap o [φ]) : Ent N o rules φ :=
  fun i ⟨assign, hs, _⟩ => h i ⟨assign, hs⟩

theorem baseFacts_sound {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {opts : MaterializeOptions} {w : Nat} {strategy : Strategy} :
    ∀ ax ∈ baseFacts o decls rules opts w strategy,
      Ent (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) o rules ax := by
  have own : ∀ ax ∈ (match materializeRuleFreePipeline o decls opts w strategy with
      | some res => if res.consistent then res.inferredAxioms else []
      | none => []),
      Ent (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) o rules ax := by
    intro ax hax
    split at hax
    · rename_i res hres
      split at hax
      · rename_i hc
        exact ent_of_entails (((materializeRuleFreePipeline_sound_complete hres).2 hc).2.1 ax hax)
      · cases hax
    · cases hax
  intro ax hax
  unfold baseFacts at hax
  dsimp only at hax
  split at hax
  · exact own ax hax
  rename_i hemp
  split at hax
  · exact own ax hax
  rename_i L prov g? hlow
  split at hax
  · exact own ax hax
  rename_i hck
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hck
  split at hax
  · exact own ax hax
  rename_i res heng
  split at hax
  · cases hax
  rename_i hcons
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hcons
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hemp
  obtain ⟨guardAxs, encAxs, more, rfl, hL⟩ := lowerRulesGuarded_ok hemp.1 hlow
    fun g hg => by subst hg; simpa using hck.2
  have hE := (swrlEngine_spec (fun _ h => by cases h) heng).2 hcons
  obtain ⟨hr, hk⟩ := mem_filterFreshInferred_keep (mem_selectSubProperties hax)
  have hk' := swrlKeep_spec hk
  refine SWRL.lowered_entails_sound hL hck.1 hk'.1 hk'.2 ?_
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hE.2.1 ax hr).1
    · cases hsd : subDataStep (SWRL.loweredOnt o guardAxs encAxs more) decls opts w strategy with
      | none => rw [hsd] at hr; cases hr
      | some sd => rw [hsd] at hr; exact (subDataStep_spec hE.1 hsd).1 ax hr
  · exact entails_of_mem (List.mem_filter.mp hr).1

/-! ## 5. Filling in the missing facts -/

/-- The search state: verified models, and the facts proved so far (newest first) with the graph
    of all known hierarchy facts. -/
structure Fill where
  pool : Array PoolM
  facts : List Axiom
  graph : Graph

/-- What the search keeps: refuting models and entailed facts. -/
def Fill.Sound (N : List IRI) (o : Ontology) (rules : List SWRLRule) (s : Fill) : Prop :=
  (∀ p ∈ s.pool, Refutes N o rules p) ∧ ∀ ax ∈ s.facts, Ent N o rules ax

/-- One candidate `φ`: known when `reached`, refuted when `ref` holds of a model; else decided. -/
def fillOne (o : Ontology) (N : List IRI) (rules : List SWRLRule) (base : List Axiom) (φ : Axiom)
    (reached : Graph → Bool) (ref : PoolM → Bool) (s : Fill) : Fill :=
  if s.pool.any ref || reached s.graph then s else
  match Observability.timed "open.fact" (fun _ => decideFact o N rules φ)
      (fun r => [("entailed", .str (match r with | .sat .. => "no" | .unsat => "yes" | .unknown => "?")),
        ("pool", .nat s.pool.size)]) with
  | .sat _ m => { s with pool := s.pool.push (mkPoolM m) }
  | .unsat =>
    let facts := φ :: s.facts
    { s with facts := facts, graph := mkGraph (hierarchyFacts (o ++ (base ++ facts))) }
  | .unknown => s

/-- Models in which many classes and properties have instances, by one search for all of `seeds`,
    then for halves. They only save later searches. -/
def seedPool (o : Ontology) (N : List IRI) (rules : List SWRLRule) :
    Nat → List Axiom → Array PoolM → Array PoolM
  | 0, _, pool => pool
  | n + 1, seeds, pool =>
    if seeds.isEmpty then pool else
    match openDecide (seeds ++ o) N rules with
    | .sat _ m => pool.push (mkPoolM m)
    | _ =>
      if seeds.length ≤ 1 then pool else
      let k := seeds.length / 2
      seedPool o N rules n (seeds.drop k) (seedPool o N rules n (seeds.take k) pool)

theorem push_refutes {N : List IRI} {o extra : Ontology} {rules : List SWRLRule}
    {pool : Array PoolM} {c : List Axiom} {m : SROIQD.SROIQDModel}
    (h : ∀ p ∈ pool, Refutes N o rules p) (hd : openDecide (extra ++ o) N rules = .sat c m) :
    ∀ p ∈ pool.push (mkPoolM m), Refutes N o rules p := by
  intro p hp
  rcases Array.mem_push.mp hp with hp | rfl
  · exact h p hp
  · exact refutes_of_openDecide hd

theorem seedPool_sound {N : List IRI} {o : Ontology} {rules : List SWRLRule} :
    ∀ (n : Nat) (seeds : List Axiom) (pool : Array PoolM), (∀ p ∈ pool, Refutes N o rules p) →
      ∀ p ∈ seedPool o N rules n seeds pool, Refutes N o rules p
  | 0, _, _, h => h
  | n + 1, seeds, pool, h => by
    unfold seedPool
    split
    · exact h
    split
    · rename_i hd; exact push_refutes h hd
    · split
      · exact h
      · exact seedPool_sound n _ _ (seedPool_sound n _ _ h)

theorem fillOne_sound {N : List IRI} {o : Ontology} {rules : List SWRLRule} {base : List Axiom}
    {φ : Axiom} {reached : Graph → Bool} {ref : PoolM → Bool} {s : Fill} (h : s.Sound N o rules) :
    (fillOne o N rules base φ reached ref s).Sound N o rules := by
  unfold fillOne
  dsimp only [Observability.timed]
  split
  · exact h
  split
  · rename_i hd
    refine ⟨?_, h.2⟩
    unfold decideFact at hd
    split at hd
    · exact push_refutes h.1 hd
    · cases hd
  · rename_i hd
    exact ⟨h.1, List.forall_mem_cons.mpr ⟨decideFact_unsat hd, h.2⟩⟩
  · exact h

theorem foldl_sound {α : Type} {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {f : Fill → α → Fill} (hf : ∀ s a, s.Sound N o rules → (f s a).Sound N o rules) :
    ∀ (xs : List α) (s : Fill), s.Sound N o rules → (xs.foldl f s).Sound N o rules
  | [], _, h => h
  | a :: xs, s, h => foldl_sound hf xs _ (hf s a h)

/-- What a service asks for. -/
structure Wants where
  classes : List IRI := []
  inds : List IRI := []
  /-- Unsatisfiable classes and sub-classes. -/
  subs : Bool := false
  types : Bool := false
  sames : Bool := false
  /-- Object properties to compare. -/
  objs : List IRI := []
  /-- Properties whose assertions between named individuals are looked for. -/
  objAssertions : List IRI := []
  dataAssertions : List IRI := []

/-- One witness for each class and property. -/
def seedsOf (d : String) (want : Wants) : List Axiom :=
  let cs := if want.subs then want.classes else []
  (cs.zipIdx.map fun (c, i) => .classAssertion (.named c) (.anonymous d s!"c{i}")) ++
  want.objs.zipIdx.map fun (r, i) =>
    .objectAssertion (.named r) (.anonymous d s!"r{i}") (.anonymous d s!"s{i}")

/-- The property assertions between named individuals that hold in a model. -/
def assertionCands (p : PoolM) (inds : List IRI) (want : Wants) : List (Axiom × (PoolM → Bool)) :=
  let at_ : Std.HashMap Nat (List IRI) :=
    inds.foldl (fun m a => m.alter (p.nom a) fun l => some (a :: l.getD [])) {}
  (want.objAssertions.flatMap fun r => (p.propEdges.getD r #[]).toList.flatMap fun (u, v) =>
    (at_.getD u []).flatMap fun a => (at_.getD v []).map fun b =>
      (.objectAssertion (.named r) (.named a) (.named b),
        fun q => !q.edges.contains (r, q.nom a, q.nom b))) ++
  want.dataAssertions.flatMap fun dp => (p.dataByProp.getD dp []).flatMap fun uv =>
    match DataModelCheck.valueToLiteralChecked? uv.2 with
    | some l => (at_.getD uv.1.val []).map fun a =>
        (.dataAssertion dp (.named a) l,
          fun (q : PoolM) => !q.m.hasDataEdge dp (q.m.nomVal a) uv.2)
    | none => []

/-- Decide the candidates of `want` that `base` does not reach. -/
def fillFacts (o : Ontology) (N : List IRI) (rules : List SWRLRule) (base : List Axiom)
    (want : Wants) (pool : Array PoolM) : Fill :=
  let seeds := seedsOf (freshRuleAnonDoc o rules) want
  let one := fillOne o N rules base
  let s : Fill := { pool := seedPool o N rules (seeds.length.log2 + 2) seeds pool, facts := []
                    graph := mkGraph (hierarchyFacts (o ++ base)) }
  let s := if !want.subs then s else want.classes.foldl (fun s a =>
    one (.subClassOf (.named a) (.named nothing)) (emptyReached · a) (nonemptyP · a) s) s
  let s := if !want.subs then s else want.classes.foldl (fun s a => want.classes.foldl (fun s b =>
    one (.subClassOf (.named a) (.named b)) (fun g => subReached (reachSet g (.cls a)) b)
      (subP · a b) s) s) s
  let s := if !want.sames then s else want.inds.foldl (fun s a => want.inds.foldl (fun s b =>
    one (.sameIndividuals [.named a, .named b]) (fun g => sameReached (reachSet g (.ind a)) b)
      (sameP · a b) s) s) s
  let s := if !want.types then s else want.inds.foldl (fun s a => want.classes.foldl (fun s c =>
    one (.classAssertion (.named c) (.named a)) (fun g => typeReached (reachSet g (.ind a)) c)
      (typeP · c a) s) s) s
  let s := want.objs.foldl (fun s r => want.objs.foldl (fun s t => if r == t then s else
    one (.subObjectProperty (.named r) (.named t)) (fun g => objReached (reachSet g (.obj r)) t)
      (objP · r t) s) s) s
  if want.objAssertions.isEmpty && want.dataAssertions.isEmpty then s else
  let known := Std.HashSet.ofList ((o ++ base).filter isNamedFact |>.map fun a => reprStr a)
  let cands := match s.pool[0]? with | some p => assertionCands p want.inds want | none => []
  cands.foldl (fun s (φ, ref) => if known.contains (reprStr φ) then s else
    one φ (fun _ => false) ref s) s

theorem fillFacts_sound {N : List IRI} {o : Ontology} {rules : List SWRLRule} {base : List Axiom}
    {want : Wants} {pool : Array PoolM} (h : ∀ p ∈ pool, Refutes N o rules p) :
    (fillFacts o N rules base want pool).Sound N o rules := by
  have cond : ∀ {c : Bool} {s t : Fill}, s.Sound N o rules → t.Sound N o rules →
      (if c then s else t).Sound N o rules := by intro c s t hs ht; split <;> assumption
  have h0 : Fill.Sound N o rules
      { pool := seedPool o N rules ((seedsOf (freshRuleAnonDoc o rules) want).length.log2 + 2)
          (seedsOf (freshRuleAnonDoc o rules) want) pool, facts := []
        graph := mkGraph (hierarchyFacts (o ++ base)) } :=
    ⟨seedPool_sound _ _ _ h, fun _ h => nomatch h⟩
  unfold fillFacts
  dsimp only
  have h1 := cond (c := !want.subs) h0 (foldl_sound (fun s a hs => fillOne_sound (base := base)
    (φ := .subClassOf (.named a) (.named nothing)) (reached := (emptyReached · a))
    (ref := (nonemptyP · a)) hs) want.classes _ h0)
  have h2 := cond (c := !want.subs) h1 (foldl_sound (fun s a hs => foldl_sound (fun s b hs =>
    fillOne_sound (base := base) (φ := .subClassOf (.named a) (.named b))
      (reached := fun g => subReached (reachSet g (.cls a)) b) (ref := (subP · a b)) hs)
    want.classes s hs) want.classes _ h1)
  have h3 := cond (c := !want.sames) h2 (foldl_sound (fun s a hs => foldl_sound (fun s b hs =>
    fillOne_sound (base := base) (φ := .sameIndividuals [.named a, .named b])
      (reached := fun g => sameReached (reachSet g (.ind a)) b) (ref := (sameP · a b)) hs)
    want.inds s hs) want.inds _ h2)
  have h4 := cond (c := !want.types) h3 (foldl_sound (fun s a hs => foldl_sound (fun s c hs =>
    fillOne_sound (base := base) (φ := .classAssertion (.named c) (.named a))
      (reached := fun g => typeReached (reachSet g (.ind a)) c) (ref := (typeP · c a)) hs)
    want.classes s hs) want.inds _ h3)
  have h5 := foldl_sound (fun s r hs => foldl_sound (fun s t hs => cond (c := r == t) hs
    (fillOne_sound (base := base) (φ := .subObjectProperty (.named r) (.named t))
      (reached := fun g => objReached (reachSet g (.obj r)) t) (ref := (objP · r t)) hs))
    want.objs s hs) want.objs _ h4
  split
  · exact h5
  · refine foldl_sound (fun s q hs => ?_) _ _ h5
    split
    · exact hs
    · exact fillOne_sound hs

/-- `g` reaches the named fact. -/
def factReached (g : Graph) : Axiom → Bool
  | .subClassOf (.named a) (.named b) => subReached (reachSet g (.cls a)) b
  | .classAssertion (.named c) (.named a) => typeReached (reachSet g (.ind a)) c
  | .sameIndividuals [.named a, .named b] => sameReached (reachSet g (.ind a)) b
  | .subObjectProperty (.named r) (.named s) => objReached (reachSet g (.obj r)) s
  | _ => false

/-- Leave out the facts that the others reach. -/
def pruneFacts (known : List Axiom) : List Axiom → List Axiom → List Axiom
  | kept, [] => kept
  | kept, φ :: rest =>
    let known' := hierarchyFacts (known ++ (kept ++ rest))
    pruneFacts known (if factReached (mkGraph known') φ then kept else φ :: kept) rest

theorem mem_pruneFacts {known : List Axiom} : ∀ {rest kept : List Axiom} {φ : Axiom},
    φ ∈ pruneFacts known kept rest → φ ∈ kept ∨ φ ∈ rest
  | [], _, _, h => .inl h
  | ψ :: rest, kept, φ, h => by
    unfold pruneFacts at h
    dsimp only at h
    rcases mem_pruneFacts h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (List.mem_cons_self ..)
        · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-! ## 6. The facts of a service -/

inductive OpenFacts where
  | inconsistent
  /-- Entailed facts `out` and refuting models. -/
  | facts (out : List Axiom) (pool : Array PoolM)
  | undecided

def openFacts (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (want : Wants) (w : Nat) (strategy : Strategy) : OpenFacts :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  match Observability.timed "open.base_model" (fun _ => openDecide ([] ++ o) N rules) (fun _ => []) with
  | .unsat => .inconsistent
  | .unknown => .undecided
  | .sat _ m =>
    let base := Observability.timed "open.base_facts"
      (fun _ => baseFacts o decls rules opts w strategy) (fun b => [("facts", .nat b.length)])
    let s := Observability.timed "open.fill" (fun _ => fillFacts o N rules base want #[mkPoolM m])
      (fun s => [("facts", .nat s.facts.length), ("pool", .nat s.pool.size)])
    .facts (base ++ pruneFacts (o ++ base) [] s.facts) s.pool

theorem openFacts_inconsistent {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {opts : MaterializeOptions} {want : Wants} {w : Nat} {strategy : Strategy}
    (h : openFacts o decls rules opts want w strategy = .inconsistent) :
    ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem
      (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) o rules := by
  unfold openFacts at h
  dsimp only [Observability.timed] at h
  split at h
  · rename_i hd; exact openDecide_unsat_sound hd
  · cases h
  · cases h

theorem openFacts_spec {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {opts : MaterializeOptions} {want : Wants} {w : Nat} {strategy : Strategy} {out : List Axiom}
    {pool : Array PoolM} (h : openFacts o decls rules opts want w strategy = .facts out pool) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
    (∀ p ∈ pool, Refutes N o rules p) ∧ ∀ ax ∈ out, Ent N o rules ax := by
  intro N
  unfold openFacts at h
  dsimp only [Observability.timed] at h
  split at h
  · cases h
  · cases h
  rename_i m hd
  simp only [OpenFacts.facts.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hf := fillFacts_sound (base := baseFacts o decls rules opts w strategy) (want := want)
    (pool := #[mkPoolM m]) (N := N) (o := o) (rules := rules) fun p hp => by
      simp only [List.mem_toArray, List.mem_singleton] at hp
      subst hp; exact refutes_of_openDecide hd
  refine ⟨openDecide_sat_sound hd, hf.1, fun ax hax => ?_⟩
  rcases List.mem_append.mp hax with hax | hax
  · exact baseFacts_sound ax hax
  · rcases mem_pruneFacts hax with h | h
    · cases h
    · exact hf.2 ax h

/-- What the hierarchy facts of `o` and entailed facts reach is entailed. -/
theorem ent_of_holds {N : List IRI} {o : Ontology} {rules : List SWRLRule} {out : List Axiom}
    {φ : Axiom} (hout : ∀ ax ∈ out, Ent N o rules ax) (hno : ∀ ax ∈ out, axiomAnonDocs ax = [])
    (h : ∀ J : Interpretation realDatatypeMap, satisfies J (hierarchyFacts (o ++ out)) →
      axiomHolds J φ) : Ent N o rules φ := by
  intro i ⟨assign, hs, hr⟩
  refine ⟨assign, fun a ha => ?_⟩
  rw [List.mem_singleton.mp ha]
  refine h _ fun ax hax => ?_
  rcases List.mem_append.mp (mem_hierarchyFacts.mp hax).1 with hm | hm
  · exact hs ax hm
  · obtain ⟨a2, h2⟩ := hout ax hm i ⟨assign, hs, hr⟩
    exact (axiomHolds_withAnonymous_agree i fun d hd => by simp [hno ax hm] at hd).mp
      (h2 ax (List.mem_singleton_self _))

/-! ## 7. Classification -/

/-- The hierarchy over `NC` that `g` reaches. -/
def reachedHierarchy (g : Graph) (NC : List IRI) : ClassHierarchy :=
  { consistent := true, classes := NC, unsatisfiable := NC.filter (emptyReached g)
    subsumptions := NC.flatMap fun a =>
      let R := reachSet g (.cls a)
      (NC.filter (subReached R)).map (a, ·) }

/-- Named facts only: without anonymous individuals. -/
def anonFree (out : List Axiom) : Bool := out.all fun a => (axiomAnonDocs a).isEmpty

theorem reachedHierarchy_correct {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {out : List Axiom} {pool : Array PoolM} {NC : List IRI}
    (hsat : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
    (hp : ∀ p ∈ pool, Refutes N o rules p) (hout : ∀ ax ∈ out, Ent N o rules ax)
    (hno : anonFree out = true)
    (hU : unsatOK (mkGraph (hierarchyFacts (o ++ out))) pool NC = true)
    (hS : subsOK (mkGraph (hierarchyFacts (o ++ out))) pool NC = true) :
    HierarchyCorrectR N o rules NC
      (reachedHierarchy (mkGraph (hierarchyFacts (o ++ out))) NC) := by
  have hno' : ∀ ax ∈ out, axiomAnonDocs ax = [] := by simpa [anonFree] using hno
  refine ⟨fun h => (by cases h), fun _ => ⟨hsat, fun c => ?_, fun a b => ?_⟩⟩
  · simp only [reachedHierarchy, List.mem_filter]
    refine and_congr_right fun hc => ⟨fun h => ?_, unsatOK_spec hp hU hc⟩
    refine ent_of_holds hout hno' fun J hJ => subReached_holds hJ ?_
    unfold emptyReached at h
    simp [subReached, h]
  · simp only [reachedHierarchy, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha, b', ⟨hb, hr⟩, rfl, rfl⟩
      exact ⟨ha, hb, ent_of_holds hout hno' fun J hJ => subReached_holds hJ hr⟩
    · rintro ⟨ha, hb, hent⟩
      exact ⟨a, ha, b, ⟨hb, subsOK_spec hp hS ha hb hent⟩, rfl, rfl⟩

/-- Options that leave out what classification does not need. -/
def hierarchyOnly : MaterializeOptions :=
  { includeSubObjectProperties := false, includeSubDataProperties := false
    includeDirectTypes := false, includeObjectPropertyAssertions := false
    includeDataPropertyAssertions := false, includeSameIndividuals := false }

/-- Classify `o` with DL-safe rules that may read data values nobody asserted, over
    `ruleOutputClasses`. `none` when the case search leaves a fact undecided. -/
def openClassify (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) (w : Nat := 8)
    (strategy : Strategy := {}) : Option ClassHierarchy :=
  let NC := ruleOutputClasses o decls rules
  match openFacts o decls rules hierarchyOnly { classes := NC, subs := true } w strategy with
  | .inconsistent => some (SWRL.inconsistentOver NC)
  | .undecided => none
  | .facts out pool =>
    let g := mkGraph (hierarchyFacts (o ++ out))
    if anonFree out && unsatOK g pool NC && subsOK g pool NC then some (reachedHierarchy g NC)
    else none

/-- **Classification is exact** where rules read data values nobody asserted. -/
theorem openClassify_correct {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {w : Nat} {strategy : Strategy} {h : ClassHierarchy}
    (hc : openClassify o decls rules w strategy = some h) :
    HierarchyCorrectR (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)) o rules
      (ruleOutputClasses o decls rules) h := by
  unfold openClassify at hc
  dsimp only at hc
  split at hc
  · rename_i hf
    cases hc
    exact ⟨fun _ => openFacts_inconsistent hf, fun h => by cases h⟩
  · cases hc
  · rename_i out pool hf
    split at hc
    · rename_i hck
      cases hc
      simp only [Bool.and_eq_true] at hck
      obtain ⟨hsat, hp, hout⟩ := openFacts_spec hf
      exact reachedHierarchy_correct hsat hp hout hck.1.1 hck.1.2 hck.2
    · cases hc

/-- Everything printed for `openClassify`'s hierarchy is exact. -/
theorem openClassify_answer {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {w nw : Nat} {strategy : Strategy} {h : ClassHierarchy}
    (hc : openClassify o decls rules w strategy = some h) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    Classification.AnswerCorrect (SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
      (ruleOutputClasses o decls rules)
      (fun c => Ent N o rules (.subClassOf (.named c) (.named nothing)))
      (fun a b => Ent N o rules (.subClassOf (.named a) (.named b)))
      (h.answer (fun _ => ruleOutputClasses o decls rules) nw) :=
  (openClassify_correct hc).answer

/-! ## 8. Realization -/

def typesOnly : MaterializeOptions := { hierarchyOnly with includeDirectTypes := true }

/-- Realize `o` with DL-safe rules that may read data values nobody asserted, over the named
    individuals of the input and `ruleOutputClasses`. -/
def openRealize (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule) (w : Nat := 8)
    (strategy : Strategy := {}) : Option RealizationResult :=
  let NC := ruleOutputClasses o decls rules
  let inds := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  match openFacts o decls rules typesOnly
      { classes := NC, inds := inds, subs := true, types := true } w strategy with
  | .inconsistent => some { consistent := false, individuals := [], entries := [] }
  | .undecided => none
  | .facts out pool =>
    let g := mkGraph (hierarchyFacts (o ++ out))
    if anonFree out && unsatOK g pool NC && subsOK g pool NC && typesOK g pool inds NC then
      let subs := Classifiers.setOfPairs (reachedHierarchy g NC).subsumptions
      some { consistent := true, individuals := inds
             entries := inds.map fun a =>
               let R := reachSet g (.ind a)
               let all := NC.filter (typeReached R)
               { individual := a, allTypes := all, directTypes := computeDirectTypesFast all subs } }
    else none

/-- **Realization is exact** where rules read data values nobody asserted. -/
theorem openRealize_correct {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {w : Nat} {strategy : Strategy} {r : RealizationResult}
    (hc : openRealize o decls rules w strategy = some r) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    RealizeExact (SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
      (fun c a => Ent N o rules (.classAssertion (.named c) (.named a)))
      (fun a b => Ent N o rules (.subClassOf (.named a) (.named b)))
      (ruleOutputClasses o decls rules) N r := by
  intro N
  unfold openRealize at hc
  dsimp only at hc
  split at hc
  · rename_i hf
    cases hc
    exact ⟨fun _ => openFacts_inconsistent hf, fun h => by cases h⟩
  · cases hc
  · rename_i out pool hf
    split at hc
    · rename_i hck
      cases hc
      simp only [Bool.and_eq_true] at hck
      obtain ⟨⟨⟨hno, hU⟩, hS⟩, hT⟩ := hck
      obtain ⟨hsat, hp, hout⟩ := openFacts_spec hf
      have hH := ((reachedHierarchy_correct hsat hp hout hno hU hS).2 rfl).2.2
      have hno' : ∀ ax ∈ out, axiomAnonDocs ax = [] := by simpa [anonFree] using hno
      refine ⟨fun h => (by cases h), fun _ => ⟨hsat, rfl, fun e he => ?_, fun a ha =>
        ⟨_, List.mem_map_of_mem ha, rfl⟩⟩⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      dsimp only
      refine ⟨ha, fun c => ?_, fun c => ?_⟩
      · rw [List.mem_filter]
        exact and_congr_right fun hcm =>
          ⟨fun h => ent_of_holds hout hno' fun J hJ => typeReached_holds hJ h,
            typesOK_spec hp hT ha hcm⟩
      · rw [mem_computeDirectTypesFast]
        refine and_congr_right fun hca => forall_congr' fun d => imp_congr_right fun hda => ?_
        have mc := (List.mem_filter.mp hca).1
        have md := (List.mem_filter.mp hda).1
        exact ⟨fun h he => ((hH _ _).mp (h ((hH _ _).mpr ⟨md, mc, he⟩))).2.2,
          fun h he => (hH _ _).mpr ⟨mc, md, h ((hH _ _).mp he).2.2⟩⟩
    · cases hc

/-! ## 9. Materialization -/

/-- `xs`, then the members of `ys` it lacks. -/
def withNew (xs ys : List IRI) : List IRI := xs ++ (ys.filter fun y => !xs.contains y).eraseDups

theorem mem_withNew {xs ys : List IRI} {x : IRI} (h : x ∈ xs) : x ∈ withNew xs ys :=
  List.mem_append_left _ h

/-- The object properties of the rules, which need not occur in the ontology. -/
def ruleObjProps (rules : List SWRLRule) : List IRI :=
  rules.flatMap fun r => (r.body ++ r.head).filterMap fun
    | .objectPropertyAtom r _ _ =>
      let p := atomRoleIRI r
      if p == topObjectProperty || p == bottomObjectProperty then none else some p
    | _ => none

def ruleDataProps (rules : List SWRLRule) : List IRI :=
  rules.flatMap fun r => (r.body ++ r.head).filterMap fun
    | .dataPropertyAtom p _ _ =>
      if p == topDataProperty || p == bottomDataProperty then none else some p
    | _ => none

/-- Materialize `o` with DL-safe rules that may read data values nobody asserted. The vocabulary
    includes the classes and properties that only the rules name. -/
def openMaterialize (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions := {}) (w : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  let NC := withNew (CoupledMaterialize.matClasses o decls)
    ((ruleOutputClasses o decls rules).filter SROIQD.isCoreClassIRI)
  let inds := withNew (Classification.collectNamedIndividuals o decls) N
  let ps := withNew (collectNamedObjectProperties o decls) (ruleObjProps rules)
  let dps := withNew (namedDataProperties o decls) (ruleDataProps rules)
  let subs := CoupledMaterialize.wantSub opts
  let types := CoupledMaterialize.wantTypes opts
  let want : Wants :=
    { classes := NC, inds := inds, subs := subs, types := types
      sames := opts.includeSameIndividuals
      objs := if opts.includeSubObjectProperties then ps else []
      objAssertions := if opts.includeObjectPropertyAssertions then ps else []
      dataAssertions := if opts.includeDataPropertyAssertions then dps else [] }
  match openFacts o decls rules opts want w strategy with
  | .inconsistent => some { consistent := false, assertedAxioms := o, inferredAxioms := []
                            materializedOntology := if opts.includeAsserted then o else [] }
  | .undecided => none
  | .facts out pool =>
    let g := mkGraph (hierarchyFacts (o ++ out))
    if (!subs || subsOK g pool NC) && (!types || typesOK g pool inds NC) &&
        (!opts.includeSameIndividuals || samesOK g pool inds) &&
        (!opts.includeSubObjectProperties || objsOK g pool ps) then
      let dats := if opts.includeSubDataProperties then
        datCands g opts.includeAllSubDataProperties (o ++ out) dps else []
      (dataExtra o rules N dats).map fun extra =>
        let out' := out ++ extra
        { consistent := true, assertedAxioms := o, inferredAxioms := out'
          materializedOntology := if opts.includeAsserted then o ++ out' else out' }
    else none

/-- **Materialization is sound and complete** where rules read data values nobody asserted: the
    verdict, every written axiom entailed by `o` with the rules, and every entailed sub-class,
    type, same-individual, sub-object- and sub-data-property axiom following from the hierarchy
    facts of `o` and the output (`SWRLCoreComplete`). -/
theorem openMaterialize_correct {o : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {opts : MaterializeOptions} {w : Nat} {strategy : Strategy} {res : MaterializeResult}
    (h : openMaterialize o decls rules opts w strategy = some res) :
    let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
    (res.consistent = false → ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
    (res.consistent = true →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
      (∀ ax ∈ res.inferredAxioms, Ent N o rules ax) ∧
      SWRLCoreComplete N opts o decls rules res.inferredAxioms) := by
  intro N
  unfold openMaterialize at h
  dsimp only at h
  split at h
  · rename_i hf
    cases h
    exact ⟨fun _ => openFacts_inconsistent hf, fun h => by cases h⟩
  · cases h
  rename_i out pool hf
  split at h
  rotate_left
  · cases h
  rename_i hck
  obtain ⟨extra, hext, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨⟨hS, hT⟩, hQ⟩, hO⟩ := hck
  obtain ⟨hsat, hp, hout⟩ := openFacts_spec hf
  obtain ⟨hextS, hextC⟩ := dataExtra_spec hext
  have use : ∀ {b c : Bool}, (b = false ∨ c = true) → b = true → c = true := by
    intro b c h hb; subst hb; exact h.resolve_left (by simp)
  have lift : ∀ {φ : Axiom}, (∀ J : Interpretation realDatatypeMap,
      satisfies J (hierarchyFacts (o ++ out)) → axiomHolds J φ) →
      Entails realDatatypeMap (hierarchyFacts (o ++ (out ++ extra))) [φ] := fun h =>
    entails_hierarchyFacts_mono mem_hf_mono (entails_hierarchyFacts_of_holds h)
  refine ⟨fun h => (by cases h), fun _ => ⟨hsat, fun ax hax => ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact (List.mem_append.mp hax).elim (hout ax) (hextS ax)
  · intro hw a b ha hb hent
    exact lift fun J hJ => subReached_holds hJ (subsOK_spec hp (use hS hw) (mem_withNew ha) (mem_withNew hb) hent)
  · intro hw a c ha hc hent
    exact lift fun J hJ => typeReached_holds hJ (typesOK_spec hp (use hT hw) (mem_withNew ha) (mem_withNew hc) hent)
  · intro hw a b ha hb _ hent
    exact lift fun J hJ => sameReached_holds hJ (samesOK_spec hp (use hQ hw) (mem_withNew ha) (mem_withNew hb) hent)
  · intro hw r s hr hs hne hent
    exact lift fun J hJ => objReached_holds hJ (objsOK_spec hp (use hO hw) (mem_withNew hr) (mem_withNew hs) hne hent)
  · intro hw r s hr hs hne hent
    simp only [hw, ↓reduceIte] at hextC
    have hmem : ∀ q : Bool, q = false →
        (if opts.includeAllSubDataProperties then !(o ++ out).contains (.subDataProperty r s)
          else !datReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.dat r)) s) = !q →
        Axiom.subDataProperty r s ∈ o ++ (out ++ extra) := fun q hq he => by
      refine List.mem_append_right _ (List.mem_append_right _ (hextC r s ?_ hent))
      exact mem_cands (mem_withNew hr) (List.mem_filter.mpr ⟨mem_withNew hs, by
        rw [Bool.and_eq_true]; exact ⟨by simpa using hne, by rw [he, hq]; rfl⟩⟩)
    have ofMem : Axiom.subDataProperty r s ∈ o ++ (out ++ extra) →
        Entails realDatatypeMap (hierarchyFacts (o ++ (out ++ extra))) [.subDataProperty r s] :=
      fun h => entails_hierarchyFacts_of_mem h (dat_fact r s)
    cases hall : opts.includeAllSubDataProperties
    · refine ⟨?_, fun h => by cases h⟩
      cases hr' : datReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.dat r)) s
      · exact ofMem (hmem false rfl (by simp [hall, hr']))
      · exact lift fun J hJ => datReached_holds hJ hr'
    · have hin : Axiom.subDataProperty r s ∈ o ++ (out ++ extra) := by
        cases hc : (o ++ out).contains (.subDataProperty r s)
        · exact hmem false rfl (by simp only [hall, ↓reduceIte, hc])
        · exact mem_hf_mono _ (List.elem_iff.mp hc) rfl
      exact ⟨ofMem hin, fun _ => hin⟩

end Sabrina.OWL2.OpenServices
