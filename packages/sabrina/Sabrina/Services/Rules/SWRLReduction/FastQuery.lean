import Sabrina.Services.Rules.SWRLReduction.FastCheckSound
import Sabrina.Semantics.Rules.QueryEntailment
import Sabrina.Logics.ALC.Query
import Sabrina.Observability.Trace

/-!
# Entailment queries through the fast SWRL check

`entailsFast?` decides an entailment query against an ontology with DL-safe rules by the
consistency reduction (`counterexample_satWithRules_iff`), deciding each consistency with
`decideWithSWRLFast?` or with the model the consistency check found (`FastWitness`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.ALC (InclusionVerdict)

/-- The runtime condition for answers under the official semantics (as in
    `decideWithSWRLFastWitness?`). -/
def fastCert (o : Ontology) (rules : List SWRLRule) : Bool :=
  o.realFree && rulesRealSafeBuiltins rules

/-- A consistency check of `extra ++ o` may be answered by `decideWithSWRLFast?`: when `cert`
    holds, `extra ++ o` must meet the fast check's certified condition and mention only
    individuals of `names`. -/
def fastDecideOk (cert : Bool) (o : Ontology) (rules : List SWRLRule) (names : List IRI)
    (extra : List Axiom) : Bool :=
  !cert || (Ontology.realFree (extra ++ o) && concreteGroundingExact (extra ++ o) rules &&
    extra.all fun a => (axiomNamedInds a).all names.contains)

/-- A consistency check of `extra ++ o` may be answered by the consistency model: when `cert`
    holds, `extra` must be real-free and leave the concrete grounding's source properties `P`
    alone (no forced value, no value, no inclusion into `P`). -/
def fastModelOk (cert : Bool) (P : List IRI) (extra : List Axiom) : Bool :=
  !cert || extra.all fun a => a.realFree && !axiomDataOpen P a &&
    !(axiomDataValues a).any (fun q => P.contains q.1) &&
    !(axiomDataEdges a).any (fun e => P.contains e.2)

/-- One consistency check of `extra ++ o` by `decideWithSWRLFast?` (`none` when undecided or
    outside `fastDecideOk`). -/
def fastDecide (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (extra : List Axiom) : Option Bool :=
  if !fastDecideOk cert o rules names extra then none else
  let o' := extra ++ o
  match decideWithSWRLFast? o' (collectNamedIndividuals o' rules decls) rules with
  | .ok r => r
  | .error _ => none

/-- One consistency check of `extra ++ o`, first by the consistency model `w?`: when it also
    satisfies `extra` (`FastWitness.satisfies`), or, for one assertion, the model with that fact
    flipped does (`satisfiesPatched`), `extra` is consistent without a search. -/
def fastByModel (cert : Bool) (P : List IRI) (w? : Option FastWitness) (extra : List Axiom) :
    Bool :=
  fastModelOk cert P extra && w?.any fun w =>
    w.satisfies extra || match extra with | [ax] => w.satisfiesPatched ax | _ => false

def fastSat (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (P : List IRI) (w? : Option FastWitness) (extra : List Axiom) : Option Bool :=
  let byModel := Observability.timed "query.model_check"
    (fun _ => fastByModel cert P w? extra) (fun r => [("satisfied", .bool r)])
  if byModel then some true else fastDecide o rules decls names cert extra

/-- The query after the negation is decided: refuted or independent by the query's consistency. -/
def fastQueryVerdict (sat : List Axiom → Option Bool) (qAx : Axiom) : Option InclusionVerdict :=
  (sat [qAx]).map fun b => if b then .independent else .refuted

/-- The role of the witness assertion for class-level queries. -/
def queryWitnessRole : IRI := "urn:sabrina:query-witness"

/-- The witness role is fresh: neither the ontology, the rules nor the witnessed class mention
    it, and it is neither universal nor empty. -/
def witnessRoleFresh (r : IRI) (o : Ontology) (rules : List SWRLRule) (e : ClassExpr) : Bool :=
  r != topObjectProperty && r != bottomObjectProperty && !o.any (axiomHasObjProp r) &&
    !rules.any (ruleHasObjProp r) && !classExprHasObjProp r e

/-- Entailment, refutation or independence of `qAx` on a consistent ontology. A negation
    `existsWitnessAxiom e` (subclass, equivalence and disjointness queries) uses
    `owl:topObjectProperty`, which the fast check handles poorly. A model of the witness
    assertion on a named individual is also a model of the negation
    (`not_entailsWithRules_of_witnessAssertion`), so it shows non-entailment. When it has no model
    and the witness role is fresh, the negation has none either
    (`entailsWithRules_of_witnessAssertion_unsat`), so the query is entailed; otherwise nothing
    is concluded and the full pipeline decides. Other negations are decided directly. -/
def fastEntailsConsistent (o : Ontology) (rules : List SWRLRule) (decls names : List IRI)
    (cert : Bool) (P : List IRI) (w? : Option FastWitness) (qAx negAx : Axiom) :
    Option InclusionVerdict :=
  let sat := fastSat o rules decls names cert P w?
  -- A thunk: the negated query is not needed on the witness branch.
  let general := fun (_ : Unit) =>
    match sat [negAx] with
    | some false => some .entailed
    | some true => fastQueryVerdict sat qAx
    | none => none
  match negAx with
  | .subClassOf (.named t) (.objectSome (.named u) e) =>
    if t == thing && u == topObjectProperty then
      match names.head? with
      | none => none
      | some a =>
        match fastDecide o rules decls names cert [witnessAssertion queryWitnessRole a e] with
        | some true => fastQueryVerdict sat qAx
        | some false =>
          -- With a fresh role the witness assertion is equisatisfiable with the negation
          -- (`entailsWithRules_of_witnessAssertion_unsat`).
          if witnessRoleFresh queryWitnessRole o rules e then some .entailed else none
        | none => none
    else general ()
  | _ => general ()

/-- Rule-aware entailment by consistency through the fast DL-safe check that consistency
    requests use (`decideWithSWRLFast?`): consistency, then the negated query, then the query.
    `none` when any check is undecided, so the caller falls back to the classification engines.
    `declInds` are the declared named individuals. A caller that already decided the ontology
    consistent (a session caches it until the next assert or retract) skips the first check, and
    may pass the model that check found; a model is reused only for the same named individuals,
    since the rules range over them. With at most 8 named individuals the fast check encodes
    rules with `ObjectOneOf` over all of them, which is slow to refute; the classification
    pipeline decides small ABoxes quickly, so the fast reduction is for large ABoxes, where the
    check instantiates rules lazily (CEGAR). -/
def entailsFast? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI) (qAx : Axiom)
    (knownConsistent : Bool := false) (witness? : Option FastWitness := none)
    (lowerBound : Axiom → Bool := fun _ => false) : Option InclusionVerdict :=
  match Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => none
  | some negAx =>
    let decls := declInds ++ axiomNamedInds qAx
    let names := collectNamedIndividuals o rules decls
    if names.length ≤ 1 then none else
    let cert := fastCert o rules
    let P := if cert then concreteSourceProps o rules else []
    let start := if knownConsistent then .ok (some true, witness?.filter (·.namedInds == names))
      else decideWithSWRLFastWitness? o names rules
    match start with
    | .ok (some false, _) => some .inconsistent
    | .ok (some true, w?) =>
      if lowerBound qAx then some .entailed
      else fastEntailsConsistent o rules decls names cert P w? qAx negAx
    | _ => none

/-- Exact rule-aware entailment via pure data-aware CEGAR (`decideWithSWRLDataCegar?`),
    covering open data sources (both small and large ABoxes) without requiring
    `concreteGroundingExact`. Proved exact under `realDatatypeMap`/`realBuiltinSem` by
    `entailsFastDataCegar_sound`. -/
def entailsFastDataCegar? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI)
    (qAx : Axiom) : Option InclusionVerdict :=
  match Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => none
  | some negAx =>
    if o.realFree && qAx.realFree && !negAx.realFree then none else
    let names := collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)
    match decideWithSWRLDataCegar? o names rules with
    | .ok (some false, _) => some .inconsistent
    | .ok (some true, _) =>
      match decideWithSWRLDataCegar? (negAx :: o) names rules with
      | .ok (some false, _) => some .entailed
      | .ok (some true, _) =>
        match decideWithSWRLDataCegar? (qAx :: o) names rules with
        | .ok (some false, _) => some .refuted
        | .ok (some true, _) => some .independent
        | _ => none
      | _ => none
    | _ => none

/-! ## Proofs -/

section Ext

/-- **Concrete grounding stays complete with extra axioms** that leave the source properties
    alone: a model of the grounded ontology, `extra` and the other rules gives a model of the
    ontology, `extra` and the rolled-up rules. -/
theorem concreteGrounding_complete_ext {o : Ontology} {namedInds : List IRI}
    {rules : List SWRLRule} {concrete static : List (SWRLRule × SWRLRule)}
    {out : List (Axiom × SWRLRule)} {extra : List Axiom}
    (hexact : concreteGroundingExact o rules = true)
    (hpart : (rules.map fun r => (r, rollupLocalDataVars r)).partition
      (fun (_, r) => needsConcreteGrounding r) = (concrete, static))
    (h : groundConcreteRules o namedInds concrete
      (static.flatMap fun (_, r) => headDataCandidates r) = .ok out)
    (hext : ∀ a ∈ extra, axiomDataOpen (concreteSourceProps o rules) a = false ∧
      (∀ q ∈ axiomDataValues a, (concreteSourceProps o rules).contains q.1 = false) ∧
      ∀ e ∈ axiomDataEdges a, (concreteSourceProps o rules).contains e.2 = false)
    (hsat0 : SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds
      (o ++ out.map Prod.fst ++ extra) (static.map Prod.snd)) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds (o ++ extra)
      (rules.map rollupLocalDataVars) := by
  classical
  unfold concreteGroundingExact at hexact
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hexact
  obtain ⟨⟨hclosed, -⟩, hokB⟩ := hexact
  have facts := concreteDataClosed_facts hclosed
  rw [List.partition_eq_filter_filter] at hpart
  simp only [Prod.mk.injEq] at hpart
  obtain ⟨hc, hs⟩ := hpart
  have hmemc : ∀ pr ∈ concrete, pr.2 ∈ (rules.map rollupLocalDataVars).filter
      needsConcreteGrounding := by
    intro pr hpr
    rw [← hc] at hpr
    obtain ⟨hpr, hn⟩ := List.mem_filter.mp hpr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpr
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hr, hn⟩
  have hmems : ∀ pr ∈ static, pr.2 ∈ rules.map rollupLocalDataVars ∧
      needsConcreteGrounding pr.2 = false := by
    intro pr hpr
    rw [← hs] at hpr
    obtain ⟨hpr, hn⟩ := List.mem_filter.mp hpr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpr
    exact ⟨List.mem_map_of_mem hr, by simpa using hn⟩
  have hsplit : ∀ r ∈ rules.map rollupLocalDataVars,
      (∃ pr ∈ concrete, pr.2 = r) ∨ (∃ pr ∈ static, pr.2 = r) := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    cases hn : needsConcreteGrounding (rollupLocalDataVars r0)
    · refine .inr ⟨(r0, rollupLocalDataVars r0), ?_, rfl⟩
      rw [← hs]
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun r => (r, rollupLocalDataVars r)) hr0,
        by simp [hn]⟩
    · refine .inl ⟨(r0, rollupLocalDataVars r0), ?_, rfl⟩
      rw [← hc]
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (f := fun r => (r, rollupLocalDataVars r)) hr0,
        hn⟩
  have hok : ∀ pr ∈ concrete, ∀ a ∈ pr.2.body, AtomOK a := fun pr hpr a ha =>
    atomOK_of_concreteOK (hokB _ (hmemc pr hpr) a ha)
  obtain ⟨I0, assign, hsat, hstatic⟩ := hsat0
  let I := I0.withAnonymous assign
  let P := concreteSourceProps o rules
  have hseed : ∀ g ∈ dataCandidateSeed o ++ static.flatMap (fun (_, r) => headDataCandidates r),
      P.contains g.1 = true → (decodeLiteral g.2).isSome = true := by
    intro g hg hP
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨a, ha, hp, hl⟩ := mem_dataCandidateSeed hg
      exact facts.lits a ha (List.any_eq_true.mpr ⟨g.1, hp, hP⟩) g.2 hl
    · obtain ⟨pr, hpr, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨a, ha, hga⟩ := List.mem_filterMap.mp hg
      cases a with
      | dataPropertyAtom p x y =>
        cases y with
        | lit l =>
          simp only [Option.some.injEq] at hga
          subst hga
          have := facts.values _ (hmems pr hpr).1 _ (List.mem_append_right _ ha)
          simp only [atomValueOpen, Bool.and_eq_false_iff] at this
          rcases this with h1 | h1
          · rw [hP] at h1; cases h1
          · simpa using h1
        | var => cases hga
      | _ => cases hga
  obtain ⟨keep, htop, hPkeep, hseedK, hmono, hconc⟩ := groundConcreteRules_complete
    (out := out) I P h (fun pr hpr => facts.src _ (hmemc pr hpr)) facts.down facts.top hseed hok
    (fun pr hpr => facts.body _ (List.mem_filter.mp (hmemc pr hpr)).1)
    (fun pr hpr => facts.head _ (List.mem_filter.mp (hmemc pr hpr)).1)
    (fun x hx => hsat _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx))))
  refine ⟨restrictData I0 keep htop, assign, ?_, ?_⟩
  · show satisfies (restrictData I keep htop) (o ++ extra)
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · refine restrict_axiomHolds I keep htop P hPkeep a (facts.axioms a ha) (fun q hq hP hb => ?_)
        (fun r s hrs y hk => hmono r s (mem_dataPropertyClosure_of_edge ha hrs) y hk)
        (hsat a (List.mem_append_left _ (List.mem_append_left _ ha)))
      have ht : q.1 ≠ topDataProperty := fun he => by
        have := facts.top; rw [← he, hP] at this; cases this
      exact hseedK q (List.mem_append_left _ (axiomDataValues_seed ha hq ht hb))
    · obtain ⟨h1, h2, h3⟩ := hext a ha
      exact restrict_axiomHolds I keep htop P hPkeep a h1
        (fun q hq hP _ => by rw [h2 q hq] at hP; cases hP)
        (fun r s hrs y _ => hPkeep s (h3 _ hrs) y)
        (hsat a (List.mem_append_right _ ha))
  · show ∀ r ∈ rules.map rollupLocalDataVars,
      satisfiesDLSafeRule realBuiltinSem namedInds (restrictData I keep htop) r
    intro r hr
    rcases hsplit r hr with ⟨pr, hpr, rfl⟩ | ⟨pr, hpr, rfl⟩
    · exact hconc pr hpr
    · intro σI σD hbound hbody a ha
      have hI := hstatic _ (List.mem_map_of_mem hpr) σI σD hbound
        (fun b hb => restrict_atom_down I keep htop P hPkeep (facts.body _ hr b hb) σI σD
          (hbody b hb)) a ha
      refine restrict_atom_up I keep htop P hPkeep (facts.head _ hr a ha) σI σD
        (fun p x y hax => ?_) hI
      subst hax
      obtain ⟨l, rfl, hpl⟩ := head_dataProperty_lit (hmems pr hpr).2 ha
      exact hseedK (p, l) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hpr, hpl⟩))

end Ext

section Witness

theorem satWithRules_sub {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {N : List IRI}
    {o o' : Ontology} {R : List SWRLRule} (h : SatisfiableWithRules dm bSem N o R)
    (hs : ∀ a ∈ o', a ∈ o) : SatisfiableWithRules dm bSem N o' R :=
  let ⟨i, assign, h1, h2⟩ := h
  ⟨i, assign, fun a ha => h1 a (hs a ha), h2⟩

theorem cegarLoop_witness {baseOnt : Ontology} {namedInds : List IRI} {lazyRules : List SWRLRule}
    {gate : Ontology → Bool} :
    ∀ (n : Nat) (active : List Axiom) {r : Option Bool} {w : FastWitness},
      cegarLoop baseOnt namedInds lazyRules gate n active = some (r, some w) →
      ∃ act, gate act = true ∧ w.ontology = baseOnt ++ act ∧ w.lazyRules = lazyRules ∧
        w.namedInds = namedInds
  | 0, _, _, _, h => by simp [cegarLoop] at h
  | n + 1, active, r, w, h => by
    unfold cegarLoop at h
    dsimp only at h
    split at h
    · cases h
    rename_i hg
    split at h
    · split at h
      · cases h
      split at h
      · split at h
        · split at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨active, by simpa using hg, rfl, rfl, rfl⟩
            · split at h
              · cases h
              · exact cegarLoop_witness n _ h
            · cases h
          · simp at h
        · split at h <;> simp at h
      · split at h <;> simp at h
    · cases h

/-- **The consistency model answers for the ontology**: when the fast check finds the ontology
    consistent with a model, the model's ontology extended by axioms that leave the concrete
    grounding's source properties alone is consistent exactly as the input extended by them, under
    the official semantics. -/
theorem fastWitness_sound {o : Ontology} {namedInds : List IRI} {rules : List SWRLRule}
    {w : FastWitness} (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (h : decideWithSWRLFastWitness? o namedInds rules = .ok (some true, some w)) :
    w.namedInds = namedInds ∧ ∀ extra : List Axiom,
      fastModelOk true (concreteSourceProps o rules) extra = true →
      SatisfiableWithRules datatypeMap stdBuiltinSem w.namedInds (w.ontology ++ extra) w.lazyRules →
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds (extra ++ o) rules := by
  unfold decideWithSWRLFastWitness? at h
  split at h
  · simp [pure, Except.pure] at h
  · simp only [bind, Except.bind, pure, Except.pure, ho, hr, hx, Bool.and_self, Bool.not_true,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · split at h
      · cases h
      · rename_i out hground
        split at h
        · cases h
        · rename_i sl hs
          obtain ⟨staticAxs, lazy⟩ := sl
          dsimp only at h
          split at h
          · simp at h
          · cases hcg : (if ((o ++ staticAxs).realFree && rulesRealSafeBuiltins lazy) = true then
                cegarLoop (o ++ staticAxs) namedInds lazy (fun active => active.realFree) 32 []
              else none) with
            | some res =>
              rw [hcg] at h
              simp only [Except.ok.injEq] at h
              subst h
              split at hcg
              · rename_i hc
                simp only [Bool.and_eq_true] at hc
                obtain ⟨act, hact, hwo, hwl, hwn⟩ := cegarLoop_witness 32 [] hcg
                refine ⟨hwn, fun extra hok hsat => ?_⟩
                simp only [fastModelOk, Bool.not_true, Bool.false_or, List.all_eq_true,
                  Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
                have hrf : (w.ontology ++ extra).realFree = true := by
                  rw [hwo]
                  refine realFree_append (realFree_append hc.1 hact) ?_
                  simp only [Ontology.realFree, List.all_eq_true]
                  exact fun a ha => (hok a ha).1.1.1
                rw [hwn, hwl] at hsat
                have hreal := (satisfiableWithRules_real_iff_builtins namedInds hrf hc.2).mp hsat
                -- back through the static pass
                obtain ⟨i, assign, hsi0, hri⟩ := hreal
                have hsi : satisfies (i.withAnonymous assign) (o ++ staticAxs ++ act ++ extra) := by
                  rw [hwo] at hsi0; exact hsi0
                have hsp := (staticPass_iff realBuiltinSem (namedInds := namedInds)
                  (i.withAnonymous assign) hs).mp ⟨fun a ha => hsi a
                    (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_right _ ha))), hri⟩
                unfold StaticHolds at hsp
                have hsat1 : SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds
                    (o ++ out.map Prod.fst ++ extra)
                    ((((rules.map fun r => (r, rollupLocalDataVars r)).partition
                      (fun x => needsConcreteGrounding x.snd)).snd).map Prod.snd) := by
                  refine ⟨i, assign, fun a ha => ?_, hsp.2⟩
                  rcases List.mem_append.mp ha with ha | ha
                  · rcases List.mem_append.mp ha with ha | ha
                    · exact hsi a (List.mem_append_left _
                        (List.mem_append_left _ (List.mem_append_left _ ha)))
                    · exact hsp.1.1 a ha
                  · exact hsi a (List.mem_append_right _ ha)
                have hsat2 := concreteGrounding_complete_ext hx rfl hground
                  (fun a ha => ⟨(hok a ha).1.1.2, fun q hq => by simpa using (hok a ha).1.2 q hq,
                    fun e he => by simpa using (hok a ha).2 e he⟩) hsat1
                obtain ⟨j, assign', hsj, hrj⟩ := hsat2
                refine ⟨j, assign', fun a ha => ?_, fun r hr' => ?_⟩
                · rcases List.mem_append.mp ha with ha | ha
                  · exact hsj a (List.mem_append_right _ ha)
                  · exact hsj a (List.mem_append_left _ ha)
                · exact (rollupLocalDataVars_real_holds_iff namedInds _ r).mp
                    (hrj _ (List.mem_map_of_mem hr'))
              · cases hcg
            | none =>
              rw [hcg] at h
              dsimp only at h
              split at h
              · simp at h
              · simp [throw, throwThe, MonadExceptOf.throw] at h

end Witness

/-! ### The converse of the witness assertion -/

section Converse

open Sabrina.OWL2.SROIQD.Termination.ExactQuery

theorem realBuiltinSem_extendObjProp (i : Interpretation realDatatypeMap) (s : IRI)
    (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) (b : IRI) (xs : List i.Data) :
    realBuiltinSem (extendObjProp i s hsTop hsBot extra) b xs ↔ realBuiltinSem i b xs :=
  realBuiltinSem_objects_irrel i _ _ _ b xs

/-- **The converse of `satWithRules_existsWitness_of_witnessAssertion`** for a fresh role: when
    some object is in `e` in a model of `o` with the rules, interpreting `r` as an edge from `a`
    to that object gives a model of the witness assertion. -/
theorem satWithRules_witnessAssertion_of_existsWitness {dm : DatatypeMap}
    (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {names : List IRI} {o : Ontology} {rules : List SWRLRule} {r a : IRI} {e : ClassExpr}
    (hfresh : witnessRoleFresh r o rules e = true)
    (h : SatisfiableWithRules dm bSem names (existsWitnessAxiom e :: o) rules) :
    SatisfiableWithRules dm bSem names (witnessAssertion r a e :: o) rules := by
  simp only [witnessRoleFresh, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.any_eq_false] at hfresh
  obtain ⟨⟨⟨⟨hT, hB⟩, ho⟩, hr⟩, he⟩ := hfresh
  obtain ⟨i, assign, hs, hrules⟩ := h
  let j := i.withAnonymous assign
  have hw := hs _ (List.mem_cons_self ..)
  simp only [existsWitnessAxiom, axiomHolds, classHolds, objectHolds] at hw
  obtain ⟨y, -, hy⟩ := hw (j.individuals (.named a)) (j.thingExt _)
  let j' := extendObjProp j r hT hB fun x z => x = j.individuals (.named a) ∧ z = y
  have hax : ∀ ax ∈ o, axiomHolds j' ax := fun ax hm =>
    (axiomHolds_extendObjProp_of_not_mentions j hT hB _
      (Bool.eq_false_iff.mpr (ho ax hm))).mpr (hs ax (List.mem_cons_of_mem _ hm))
  refine ⟨j', fun d l => j'.individuals (.anonymous d l), ?_, ?_⟩
  all_goals rw [Interpretation.withAnonymous_self']
  · intro ax hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [witnessAssertion, axiomHolds, classHolds, objectHolds]
      refine ⟨y, ?_, (classHolds_extendObjProp_of_not_mentions j hT hB _ e he y).mpr hy⟩
      simp [j', extendObjProp]
    · exact hax ax hm
  · intro rl hm
    exact (satisfiesDLSafeRule_extendObjProp_of_not_mentions bSem hbSem j hT hB _
      (Bool.eq_false_iff.mpr (hr rl hm))).mpr (hrules rl hm)

/-- **Entailment from the witness assertion**: with a fresh witness role, a query whose negation
    is `existsWitnessAxiom e` is entailed when the witness assertion has no model. -/
theorem entailsWithRules_of_witnessAssertion_unsat {dm : DatatypeMap}
    (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {names : List IRI} {o : Ontology} {rules : List SWRLRule} {qAx : Axiom} {e : ClassExpr}
    {r a : IRI} (hneg : negateQueryAxiom qAx = some (existsWitnessAxiom e))
    (hfresh : witnessRoleFresh r o rules e = true)
    (h : ¬ SatisfiableWithRules dm bSem names (witnessAssertion r a e :: o) rules) :
    EntailsWithRules dm bSem names o rules [qAx] :=
  Classical.byContradiction fun hn =>
    h (satWithRules_witnessAssertion_of_existsWitness bSem hbSem hfresh
      ((counterexample_satWithRules_iff bSem names o rules hneg).mpr hn))

end Converse

section Decide

open Sabrina.OWL2.SROIQD.Termination.ExactQuery

theorem satisfiesDLSafeRule_names_congr {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {N1 N2 : List IRI} (hN : ∀ x, x ∈ N1 ↔ x ∈ N2) (i : Interpretation dm) (r : SWRLRule) :
    satisfiesDLSafeRule bSem N1 i r ↔ satisfiesDLSafeRule bSem N2 i r := by
  unfold satisfiesDLSafeRule
  simp only [hN]

theorem satWithRules_names_congr {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {N1 N2 : List IRI} (hN : ∀ x, x ∈ N1 ↔ x ∈ N2) (o : Ontology) (R : List SWRLRule) :
    SatisfiableWithRules dm bSem N1 o R ↔ SatisfiableWithRules dm bSem N2 o R := by
  unfold SatisfiableWithRules modelsWithRules
  simp only [satisfiesDLSafeRule_names_congr bSem hN]

theorem mem_collect_extra {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {extra : List Axiom}
    (hx : ∀ a ∈ extra, ∀ x ∈ axiomNamedInds a, x ∈ collectNamedIndividuals o rules decls) (x : IRI) :
    x ∈ collectNamedIndividuals (extra ++ o) rules decls ↔
      x ∈ collectNamedIndividuals o rules decls := by
  constructor
  · intro h
    simp only [collectNamedIndividuals, List.mem_eraseDups, List.flatMap_append,
      List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp h
      exact hx a ha x hxa
    all_goals
      simp only [collectNamedIndividuals, List.mem_eraseDups, List.mem_append]
      first | exact .inl (.inl h) | exact .inl (.inr h) | exact .inr h
  · intro h
    simp only [collectNamedIndividuals, List.mem_eraseDups, List.mem_append] at h
    simp only [collectNamedIndividuals, List.mem_eraseDups, List.flatMap_append, List.mem_append]
    rcases h with (h | h) | h
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

/-- One consistency check by the fast check decides `extra ++ o` with the rules under the
    official semantics, over the query's named individuals. -/
theorem fastDecide_sound {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {extra : List Axiom} {b : Bool} (hr : rulesRealSafeBuiltins rules = true)
    (h : fastDecide o rules decls (collectNamedIndividuals o rules decls) true extra = some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules decls) (extra ++ o) rules := by
  unfold fastDecide at h
  split at h
  · cases h
  rename_i hok
  simp only [fastDecideOk, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.not_eq_false,
    Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
  obtain ⟨⟨hrf, hx⟩, hinds⟩ := hok
  dsimp only at h
  split at h
  · rename_i r hd
    subst h
    exact (decideWithSWRLFast_sound hrf hr hx hd).trans
      (satWithRules_names_congr realBuiltinSem (mem_collect_extra hinds) _ _)
  · cases h

/-- One consistency check by the consistency model or the fast check. -/
theorem fastSat_sound {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {w? : Option FastWitness} {extra : List Axiom} {b : Bool}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (hW : ∀ w, w? = some w → decideWithSWRLFastWitness? o (collectNamedIndividuals o rules decls)
      rules = .ok (some true, some w))
    (h : fastSat o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) w? extra = some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules decls) (extra ++ o) rules := by
  unfold fastSat at h
  change (if fastByModel true (concreteSourceProps o rules) w? extra = true then some true
    else fastDecide o rules decls (collectNamedIndividuals o rules decls) true extra) = some b at h
  by_cases hbm : fastByModel true (concreteSourceProps o rules) w? extra = true
  · simp only [hbm, ↓reduceIte] at h
    cases h
    simp only [true_iff]
    simp only [fastByModel, Bool.and_eq_true] at hbm
    obtain ⟨hgate, hany⟩ := hbm
    cases hw : w? with
    | none => rw [hw] at hany; cases hany
    | some w =>
      rw [hw] at hany
      simp only [Option.any_some, Bool.or_eq_true] at hany
      obtain ⟨hn, hsound⟩ := fastWitness_sound ho hr hx (hW w hw)
      refine hsound extra hgate ?_
      rcases hany with hs | hp
      · exact FastWitness.satisfies_sound w hs
      · split at hp
        · exact FastWitness.satisfiesPatched_sound w hp
        · cases hp
  · simp only [hbm, Bool.false_eq_true, ↓reduceIte] at h
    exact fastDecide_sound hr h

end Decide

section Main

open Sabrina.OWL2.SROIQD.Termination.ExactQuery

/-- What a verdict on query `qAx` states, under the official semantics with named individuals
    `N`: the ontology is inconsistent; consistent and entails the query; consistent and
    inconsistent with the query; or consistent with the query and not entailing it. -/
def FastVerdictSpec (N : List IRI) (o : Ontology) (rules : List SWRLRule) (qAx : Axiom) :
    InclusionVerdict → Prop
  | .inconsistent => ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules
  | .entailed => SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx]
  | .refuted => SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
      ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N (qAx :: o) rules
  | .independent => SatisfiableWithRules realDatatypeMap realBuiltinSem N (qAx :: o) rules ∧
      ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx]

theorem fastQueryVerdict_sound {N : List IRI} {o : Ontology} {rules : List SWRLRule}
    {qAx : Axiom} {sat : List Axiom → Option Bool} {v : InclusionVerdict}
    (hsat : ∀ b, sat [qAx] = some b →
      (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N ([qAx] ++ o) rules))
    (hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules)
    (hne : ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [qAx] ∨
      ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N ([qAx] ++ o) rules)
    (h : fastQueryVerdict sat qAx = some v) : FastVerdictSpec N o rules qAx v := by
  unfold fastQueryVerdict at h
  cases hs : sat [qAx] with
  | none => rw [hs] at h; cases h
  | some b =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hb := hsat b hs
    cases b with
    | true =>
      subst h
      have hq := hb.mp rfl
      exact ⟨hq, hne.resolve_right (fun hn => hn hq)⟩
    | false =>
      subst h
      exact ⟨hcons, fun hq => absurd (hb.mpr hq) (by simp)⟩

/-- **The fast entailment check is exact under the official semantics** on a consistent
    ontology, given models produced by the fast consistency check. -/
theorem fastEntailsConsistent_sound {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {w? : Option FastWitness} {qAx negAx : Axiom} {v : InclusionVerdict}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (hW : ∀ w, w? = some w → decideWithSWRLFastWitness? o (collectNamedIndividuals o rules decls)
      rules = .ok (some true, some w))
    (hneg : negateQueryAxiom qAx = some negAx)
    (hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules decls) o rules)
    (h : fastEntailsConsistent o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) w? qAx negAx = some v) :
    FastVerdictSpec (collectNamedIndividuals o rules decls) o rules qAx v := by
  have hsat := fun extra b (hb : fastSat o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) w? extra = some b) => fastSat_sound ho hr hx hW hb
  have hcex := counterexample_satWithRules_iff realBuiltinSem
    (collectNamedIndividuals o rules decls) o rules hneg
  have general : ∀ {v}, (match fastSat o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) w? [negAx] with
      | some false => some InclusionVerdict.entailed
      | some true => fastQueryVerdict (fastSat o rules decls (collectNamedIndividuals o rules decls)
          true (concreteSourceProps o rules) w?) qAx
      | none => none) = some v →
      FastVerdictSpec (collectNamedIndividuals o rules decls) o rules qAx v := by
    intro v hv
    cases hn : fastSat o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) w? [negAx] with
    | none => rw [hn] at hv; cases hv
    | some b =>
      rw [hn] at hv
      have hb := hsat [negAx] b hn
      cases b with
      | false =>
        cases hv
        refine ⟨hcons, Classical.byContradiction fun hent => ?_⟩
        exact absurd (hb.mpr (hcex.mpr hent)) (by simp)
      | true =>
        exact fastQueryVerdict_sound (fun b hb' => hsat [qAx] b hb') hcons
          (.inl (hcex.mp (hb.mp rfl))) hv
  unfold fastEntailsConsistent at h
  dsimp only at h
  split at h
  · rename_i t u e
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      split at h
      · cases h
      · rename_i a ha
        split at h
        · rename_i hd
          have hwa := (fastDecide_sound hr hd).mp rfl
          exact fastQueryVerdict_sound (fun b hb' => hsat [qAx] b hb') hcons
            (.inl (not_entailsWithRules_of_witnessAssertion realBuiltinSem _ o rules hneg _ a hwa)) h
        · rename_i hd
          split at h
          · rename_i hfresh
            cases h
            have hnw : ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem
                (collectNamedIndividuals o rules decls)
                (witnessAssertion queryWitnessRole a e :: o) rules := fun hs =>
              absurd ((fastDecide_sound hr hd).mpr hs) (by simp)
            exact ⟨hcons, entailsWithRules_of_witnessAssertion_unsat realBuiltinSem
              realBuiltinSem_extendObjProp hneg hfresh hnw⟩
          · cases h
        · cases h
    · exact general h
  · exact general h

/-- **Entailment queries through the fast SWRL check are exact under the official semantics**
    on certified inputs (`real_semantics_certified`: a real-free ontology, real-safe DL-safe
    rules, `swrl_grounding_exact`). Every verdict states what `FastVerdictSpec` says, over the
    declared individuals and the query's. A caller passing `knownConsistent` must know the
    ontology consistent, and a model passed in must come from the fast consistency check on the
    same ontology and rules. -/
theorem entailsFast_sound {o : Ontology} {rules : List SWRLRule} {declInds : List IRI}
    {qAx : Axiom} {knownConsistent : Bool} {witness? : Option FastWitness} {v : InclusionVerdict}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (hk : knownConsistent = true → SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) o rules)
    (hw : ∀ w, witness? = some w →
      decideWithSWRLFastWitness? o w.namedInds rules = .ok (some true, some w))
    {lowerBound : Axiom → Bool}
    (hlb : lowerBound qAx = true → EntailsWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) o rules [qAx])
    (h : entailsFast? o rules declInds qAx knownConsistent witness? lowerBound = some v) :
    FastVerdictSpec (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx))
      o rules qAx v := by
  unfold entailsFast? at h
  split at h
  · cases h
  rename_i negAx hneg
  dsimp only at h
  split at h
  · cases h
  have hc : fastCert o rules = true := by simp [fastCert, ho, hr]
  simp only [hc, ↓reduceIte] at h
  split at h
  · rename_i w? hstart
    simp only [Option.some.injEq] at h
    subst h
    split at hstart
    · cases hstart
    · exact fun hs => absurd ((decideWithSWRLFastWitness_sound ho hr hx hstart).mpr hs) (by simp)
  · rename_i w? hstart
    split at h
    · rename_i hlbq
      cases h
      have hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem
          (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) o rules := by
        split at hstart
        · rename_i hkc; exact hk hkc
        · exact (decideWithSWRLFastWitness_sound ho hr hx hstart).mp rfl
      exact ⟨hcons, hlb hlbq⟩
    split at hstart
    · rename_i hkc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hstart
      obtain ⟨-, rfl⟩ := hstart
      refine fastEntailsConsistent_sound ho hr hx (fun w hw' => ?_) hneg (hk hkc) h
      cases hwt : witness? with
      | none => rw [hwt] at hw'; cases hw'
      | some w0 =>
        rw [hwt] at hw'
        simp only [Option.filter] at hw'
        split at hw'
        · rename_i heq
          cases hw'
          rw [← beq_iff_eq.mp heq]
          exact hw _ hwt
        · cases hw'
    · refine fastEntailsConsistent_sound ho hr hx (fun w hw' => ?_) hneg
        ((decideWithSWRLFastWitness_sound ho hr hx hstart).mp rfl) h
      subst hw'
      exact hstart
  · cases h

/-- **Data-aware CEGAR entailment is sound and complete for the official OWL 2 + SWRL semantics**
    on any real-free ontology, real-free query, and real-safe rules — **without** requiring
    `concreteGroundingExact`. -/
theorem entailsFastDataCegar_sound {o : Ontology} {rules : List SWRLRule} {declInds : List IRI}
    {qAx : Axiom} {v : InclusionVerdict}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true) (hq : qAx.realFree = true)
    (h : entailsFastDataCegar? o rules declInds qAx = some v) :
    FastVerdictSpec (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx))
      o rules qAx v := by
  unfold entailsFastDataCegar? at h
  cases hneg : Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => simp [hneg] at h
  | some negAx =>
    simp only [hneg, ho, hq, Bool.true_and] at h
    split at h
    · cases h
    rename_i hnegNotFalse
    have hnegRF : negAx.realFree = true := by simpa using hnegNotFalse
    have hnegOntRF : Ontology.realFree (negAx :: o) = true := by
      simp only [Ontology.realFree, List.all_cons, Bool.and_eq_true]; exact ⟨hnegRF, ho⟩
    have hqOntRF : Ontology.realFree (qAx :: o) = true := by
      simp only [Ontology.realFree, List.all_cons, Bool.and_eq_true]; exact ⟨hq, ho⟩
    generalize collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx) = names at h ⊢
    have hcex := counterexample_satWithRules_iff realBuiltinSem names o rules hneg
    cases h0 : decideWithSWRLDataCegar? o names rules with
    | error _ => simp [h0] at h
    | ok r0 =>
      rcases r0 with ⟨b0, w0⟩
      cases b0 with
      | none => simp [h0] at h
      | some c0 =>
        cases c0 with
        | false =>
          simp only [h0, Option.some.injEq] at h
          subst h
          exact fun hs => absurd ((decideWithSWRLDataCegar_sound ho hr h0).mpr hs) (by simp)
        | true =>
          simp only [h0] at h
          have hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem names o rules :=
            (decideWithSWRLDataCegar_sound ho hr h0).mp rfl
          cases h1 : decideWithSWRLDataCegar? (negAx :: o) names rules with
          | error _ => simp [h1] at h
          | ok r1 =>
            rcases r1 with ⟨b1, w1⟩
            cases b1 with
            | none => simp [h1] at h
            | some c1 =>
              cases c1 with
              | false =>
                simp only [h1, Option.some.injEq] at h
                subst h
                refine ⟨hcons, Classical.byContradiction fun hne => ?_⟩
                exact absurd ((decideWithSWRLDataCegar_sound hnegOntRF hr h1).mpr (hcex.mpr hne)) (by simp)
              | true =>
                simp only [h1] at h
                have hne : ¬ EntailsWithRules realDatatypeMap realBuiltinSem names o rules [qAx] :=
                  hcex.mp ((decideWithSWRLDataCegar_sound hnegOntRF hr h1).mp rfl)
                cases h2 : decideWithSWRLDataCegar? (qAx :: o) names rules with
                | error _ => simp [h2] at h
                | ok r2 =>
                  rcases r2 with ⟨b2, w2⟩
                  cases b2 with
                  | none => simp [h2] at h
                  | some c2 =>
                    cases c2 with
                    | false =>
                      simp only [h2, Option.some.injEq] at h
                      subst h
                      exact ⟨hcons, fun hs =>
                        absurd ((decideWithSWRLDataCegar_sound hqOntRF hr h2).mpr hs) (by simp)⟩
                    | true =>
                      simp only [h2, Option.some.injEq] at h
                      subst h
                      exact ⟨(decideWithSWRLDataCegar_sound hqOntRF hr h2).mp rfl, hne⟩

end Main

end Sabrina.OWL2.SWRL
