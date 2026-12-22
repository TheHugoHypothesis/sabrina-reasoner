import Sabrina.Services.Rules.SWRLReduction.OpenSearch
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
def fastDecideWithWitness (o : Ontology) (rules : List SWRLRule) (_decls names : List IRI)
    (cert : Bool) (extra : List Axiom) : Option Bool × Option FastWitness :=
  if !fastDecideOk cert o rules names extra then (none, none) else
  let o' := extra ++ o
  match decideWithSWRLFastWitness? o' names rules with
  | .ok (r, w?) =>
    let wKeep? := if concreteSourceProps o' rules == concreteSourceProps o rules then w? else none
    (r, wKeep?)
  | .error _ => (none, none)

def fastDecide (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (extra : List Axiom) : Option Bool :=
  (fastDecideWithWitness o rules decls names cert extra).1

/-- One consistency check of `extra ++ o`, first against a pool of earlier consistency models `ws`:
    when any model satisfies `extra` (`FastWitness.satisfies`), or, for one assertion, the model
    with that fact flipped does (`satisfiesPatched`), `extra` is consistent without a search. -/
def fastByModel (cert : Bool) (P : List IRI) (ws : List FastWitness) (extra : List Axiom) :
    Bool :=
  fastModelOk cert P extra && ws.any fun w =>
    w.satisfies extra || match extra with | [ax] => w.satisfiesPatched ax | _ => false

/-- A model is kept only with the consistent answer it proves. -/
def keepModel : Option Bool × Option FastWitness → Option Bool × Option FastWitness
  | (some true, w?) => (some true, w?)
  | (r, _) => (r, none)

theorem keepModel_fst (x : Option Bool × Option FastWitness) : (keepModel x).1 = x.1 := by
  rcases x with ⟨_ | _ | _, _⟩ <;> rfl

theorem keepModel_some {x : Option Bool × Option FastWitness} {w : FastWitness}
    (h : (keepModel x).2 = some w) : x = (some true, some w) := by
  rcases x with ⟨_ | _ | _, w'⟩
  · cases h
  · cases h
  · simp only [keepModel] at h; rw [h]

def fastSatWithWitness (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (P : List IRI) (ws : List FastWitness) (extra : List Axiom) : Option Bool × Option FastWitness :=
  let byModel := Observability.timed "query.model_check"
    (fun _ => fastByModel cert P ws extra) (fun r => [("satisfied", .bool r)])
  if byModel then (some true, none) else keepModel (fastDecideWithWitness o rules decls names cert extra)

def fastSat (o : Ontology) (rules : List SWRLRule) (decls names : List IRI) (cert : Bool)
    (P : List IRI) (ws : List FastWitness) (extra : List Axiom) : Option Bool :=
  (fastSatWithWitness o rules decls names cert P ws extra).1

/-- The query after the negation is decided: refuted or independent by the query's consistency,
    also returning any new model discovered. -/
def fastQueryVerdictWithWitness (sat : List Axiom → Option Bool × Option FastWitness) (qAx : Axiom) :
    Option InclusionVerdict × List FastWitness :=
  let (r, w?) := sat [qAx]
  (r.map fun b => if b then .independent else .refuted, w?.toList)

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
def fastEntailsConsistentPool (o : Ontology) (rules : List SWRLRule) (decls names : List IRI)
    (cert : Bool) (P : List IRI) (ws : List FastWitness) (qAx negAx : Axiom) :
    Option InclusionVerdict × List FastWitness :=
  let satW := fastSatWithWitness o rules decls names cert P ws
  -- A thunk: the negated query is not needed on the witness branch.
  let general := fun (_ : Unit) =>
    let (rNeg, wNeg?) := satW [negAx]
    let ws1 := wNeg?.toList ++ ws
    match rNeg with
    | some false => (some .entailed, wNeg?.toList)
    | some true =>
      let (v?, wQ) := fastQueryVerdictWithWitness (fastSatWithWitness o rules decls names cert P ws1) qAx
      (v?, wNeg?.toList ++ wQ)
    | none => (none, wNeg?.toList)
  match negAx with
  | .subClassOf (.named t) (.objectSome (.named u) e) =>
    if t == thing && u == topObjectProperty then
      if fastByModel cert P ws [negAx] then
        fastQueryVerdictWithWitness satW qAx
      else
        match names.head? with
        | none => (none, [])
        | some a =>
          let wAx := witnessAssertion queryWitnessRole a e
          let rules' := dropInertHeadObjPropRules (wAx :: o) rules
          match fastDecide o rules' decls names cert [wAx] with
          | some true => fastQueryVerdictWithWitness satW qAx
          | some false =>
            -- With a fresh role the witness assertion is equisatisfiable with the negation
            -- (`entailsWithRules_of_witnessAssertion_unsat`).
            (if witnessRoleFresh queryWitnessRole o rules e then some .entailed else none, [])
          | none => (none, [])
    else general ()
  | _ => general ()

def fastEntailsConsistent (o : Ontology) (rules : List SWRLRule) (decls names : List IRI)
    (cert : Bool) (P : List IRI) (ws : List FastWitness) (qAx negAx : Axiom) :
    Option InclusionVerdict :=
  (fastEntailsConsistentPool o rules decls names cert P ws qAx negAx).1

/-- Pool-aware fast entailment: checks a pool of earlier verified `FastWitness`es and returns
    any newly discovered witnesses (for `o` extended by `negAx` or `qAx`) so a session can
    retain and reuse them on subsequent queries. -/
def entailsFastPool? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI) (qAx : Axiom)
    (knownConsistent : Bool := false) (witnesses : List FastWitness := [])
    (lowerBound : Axiom → Bool := fun _ => false) :
    Option InclusionVerdict × List FastWitness :=
  match Sabrina.OWL2.SROIQD.Termination.ExactQuery.negateQueryAxiom qAx with
  | none => (none, [])
  | some negAx =>
    let decls := declInds ++ axiomNamedInds qAx
    let names := collectNamedIndividuals o rules decls
    if names.length ≤ 1 then (none, []) else
    let cert := fastCert o rules
    let P := if cert then concreteSourceProps o rules else []
    let start : Except String (Option Bool × List FastWitness) :=
      if knownConsistent then .ok (some true, witnesses.filter (·.namedInds == names))
      else (decideWithSWRLFastWitness? o names rules).map fun (r, w?) => (r, w?.toList)
    match start with
    | .ok (some false, _) => (some .inconsistent, [])
    | .ok (some true, ws) =>
      if lowerBound qAx then (some .entailed, if knownConsistent then [] else ws)
      else
        let (v?, newWs) := fastEntailsConsistentPool o rules decls names cert P ws qAx negAx
        (v?, (if knownConsistent then [] else ws) ++ newWs)
    | _ => (none, [])

def entailsFast? (o : Ontology) (rules : List SWRLRule) (declInds : List IRI) (qAx : Axiom)
    (knownConsistent : Bool := false) (witness? : Option FastWitness := none)
    (lowerBound : Axiom → Bool := fun _ => false) : Option InclusionVerdict :=
  (entailsFastPool? o rules declInds qAx knownConsistent witness?.toList lowerBound).1

/-- Exact rule-aware entailment via pure data-aware CEGAR (`decideOpenRules?`),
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
    match decideOpenRules? o names rules with
    | .ok (some false, _) => some .inconsistent
    | .ok (some true, _) =>
      match decideOpenRules? (negAx :: o) names rules with
      | .ok (some false, _) => some .entailed
      | .ok (some true, _) =>
        match decideOpenRules? (qAx :: o) names rules with
        | .ok (some false, _) => some .refuted
        | .ok (some true, _) => some .independent
        | _ => none
      | _ => none
    | _ => none

/-! ## Proofs -/

section Ext

/-- **Concrete grounding stays complete with extra axioms**, as a model: a model `I` of the
    grounded ontology, `extra` and the other rules, with its data edges restricted on the source
    properties only, is a model of the ontology, `extra` and the rolled-up rules. -/
theorem concreteGrounding_complete_model {o : Ontology} {namedInds : List IRI}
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
    (I : Interpretation realDatatypeMap)
    (hsat : satisfies I (o ++ out.map Prod.fst ++ extra))
    (hstatic : ∀ r ∈ static.map Prod.snd, satisfiesDLSafeRule realBuiltinSem namedInds I r) :
    ∃ (keep : IRI → I.Data → Prop) (htop : ∀ y, keep topDataProperty y),
      (∀ p, (concreteSourceProps o rules).contains p = false → ∀ y, keep p y) ∧
      satisfies (restrictData I keep htop) (o ++ extra) ∧
      ∀ r ∈ rules.map rollupLocalDataVars,
        satisfiesDLSafeRule realBuiltinSem namedInds (restrictData I keep htop) r := by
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
  refine ⟨keep, htop, hPkeep, ?_, ?_⟩
  · intro a ha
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
  · intro r hr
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
  obtain ⟨I0, assign, hsat, hstatic⟩ := hsat0
  obtain ⟨keep, htop, -, hs, hr⟩ :=
    concreteGrounding_complete_model hexact hpart h hext (I0.withAnonymous assign) hsat hstatic
  exact ⟨restrictData I0 keep htop, assign, hs, hr⟩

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

/-- Semantic invariant of a cached `FastWitness` in a session witness pool for `(o, rules)` over
    named individuals `names`: any extension `extra` accepted by `fastModelOk` that is satisfiable
    with `w.ontology` and `w.lazyRules` under `datatypeMap` is satisfiable with `extra ++ o` and
    `rules` under the official real semantics. -/
def WitnessValid (o : Ontology) (rules : List SWRLRule) (names : List IRI) (w : FastWitness) : Prop :=
  w.namedInds = names ∧ ∀ extra : List Axiom,
    fastModelOk true (concreteSourceProps o rules) extra = true →
    SatisfiableWithRules datatypeMap stdBuiltinSem w.namedInds (w.ontology ++ extra) w.lazyRules →
    SatisfiableWithRules realDatatypeMap realBuiltinSem names (extra ++ o) rules

theorem witnessValid_of_fastWitness {o : Ontology} {names : List IRI} {rules : List SWRLRule}
    {w : FastWitness} (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (h : decideWithSWRLFastWitness? o names rules = .ok (some true, some w)) :
    WitnessValid o rules names w :=
  fastWitness_sound ho hr hx h

/-- One consistency check by the fast check decides `extra ++ o` with the rules under the
    official semantics, over the query's named individuals, and any returned model is a valid
    witness for `o`. -/
theorem fastDecideWithWitness_sound {o : Ontology} {rules : List SWRLRule} {decls names : List IRI}
    {extra : List Axiom} {b : Bool} {w? : Option FastWitness}
    (hr : rulesRealSafeBuiltins rules = true)
    (h : fastDecideWithWitness o rules decls names true extra = (some b, w?)) :
    (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem names (extra ++ o) rules) ∧
    (∀ w, w? = some w → b = true → WitnessValid o rules names w) := by
  unfold fastDecideWithWitness at h
  split at h
  · cases h
  rename_i hok
  simp only [fastDecideOk, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.not_eq_false,
    Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hok
  obtain ⟨⟨hrf, hx⟩, _⟩ := hok
  dsimp only at h
  split at h
  · rename_i r ow hd
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, hwEq⟩ := h
    refine ⟨decideWithSWRLFastWitness_sound hrf hr hx hd, fun w hw hb => ?_⟩
    subst hb
    split at hwEq
    · rename_i hcsp
      rw [← hwEq] at hw
      subst hw
      obtain ⟨hn, hws⟩ := fastWitness_sound hrf hr hx hd
      refine ⟨hn, fun ext2 hgate hsat => ?_⟩
      rw [← beq_iff_eq.mp hcsp] at hgate
      exact satWithRules_sub (hws ext2 hgate hsat) (fun a ha => by
        simp only [List.mem_append] at ha ⊢
        rcases ha with ha | ha
        · exact .inl ha
        · exact .inr (.inr ha))
    · rw [← hwEq] at hw; cases hw
  · cases h

theorem fastDecide_sound {o : Ontology} {rules : List SWRLRule} {decls names : List IRI}
    {extra : List Axiom} {b : Bool} (hr : rulesRealSafeBuiltins rules = true)
    (h : fastDecide o rules decls names true extra = some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem names (extra ++ o) rules := by
  unfold fastDecide at h
  cases hdw : fastDecideWithWitness o rules decls names true extra with
  | mk r w? =>
    rw [hdw] at h
    dsimp only at h
    subst h
    exact (fastDecideWithWitness_sound hr hdw).1

/-- One consistency check by a pool of valid witnesses or the fast check. -/
theorem fastSatWithWitness_sound {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {ws : List FastWitness} {extra : List Axiom} {b : Bool} {w? : Option FastWitness}
    (hr : rulesRealSafeBuiltins rules = true)
    (hW : ∀ w ∈ ws, WitnessValid o rules (collectNamedIndividuals o rules decls) w)
    (h : fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws extra = (some b, w?)) :
    (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules decls) (extra ++ o) rules) ∧
    (∀ w, w? = some w → b = true →
      WitnessValid o rules (collectNamedIndividuals o rules decls) w) := by
  unfold fastSatWithWitness at h
  change (if fastByModel true (concreteSourceProps o rules) ws extra = true then (some true, none)
    else keepModel (fastDecideWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      extra)) = (some b, w?) at h
  by_cases hbm : fastByModel true (concreteSourceProps o rules) ws extra = true
  · simp only [hbm, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun _ hw => by cases hw⟩
    simp only [fastByModel, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true] at hbm
    obtain ⟨hgate, w, hmem, hany⟩ := hbm
    obtain ⟨_, hsound⟩ := hW w hmem
    refine hsound extra hgate ?_
    rcases hany with hs | hp
    · exact FastWitness.satisfies_sound w hs
    · split at hp
      · exact FastWitness.satisfiesPatched_sound w hp
      · cases hp
  · simp only [hbm, Bool.false_eq_true, ↓reduceIte] at h
    have h1 : (fastDecideWithWitness o rules decls (collectNamedIndividuals o rules decls) true
        extra).1 = some b := by rw [← keepModel_fst, h]
    refine ⟨(fastDecideWithWitness_sound hr (Prod.ext h1 rfl)).1, fun w hw hb => ?_⟩
    have hk := keepModel_some (x := fastDecideWithWitness o rules decls
      (collectNamedIndividuals o rules decls) true extra) (w := w) (by rw [h]; exact hw)
    exact (fastDecideWithWitness_sound hr hk).2 w rfl rfl

/-- A model returned by one check is a valid witness. -/
theorem fastSatWithWitness_model {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {ws : List FastWitness} {extra : List Axiom} {w : FastWitness}
    (hr : rulesRealSafeBuiltins rules = true)
    (h : (fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws extra).2 = some w) :
    WitnessValid o rules (collectNamedIndividuals o rules decls) w := by
  unfold fastSatWithWitness at h
  change (if fastByModel true (concreteSourceProps o rules) ws extra = true then (some true, none)
    else keepModel (fastDecideWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      extra)).2 = some w at h
  split at h
  · cases h
  · exact (fastDecideWithWitness_sound hr (keepModel_some h)).2 w rfl rfl

/-- One consistency check by the consistency model pool or the fast check. -/
theorem fastSat_sound {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {ws : List FastWitness} {extra : List Axiom} {b : Bool}
    (hr : rulesRealSafeBuiltins rules = true)
    (hW : ∀ w ∈ ws, WitnessValid o rules (collectNamedIndividuals o rules decls) w)
    (h : fastSat o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws extra = some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules decls) (extra ++ o) rules := by
  unfold fastSat at h
  cases hsw : fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws extra with
  | mk r w? =>
    rw [hsw] at h
    dsimp only at h
    subst h
    exact (fastSatWithWitness_sound hr hW hsw).1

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
    ontology, given a pool of valid witnesses. -/
theorem fastEntailsConsistent_sound {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {ws : List FastWitness} {qAx negAx : Axiom} {v : InclusionVerdict}
    (hr : rulesRealSafeBuiltins rules = true)
    (hW : ∀ w ∈ ws, WitnessValid o rules (collectNamedIndividuals o rules decls) w)
    (hneg : negateQueryAxiom qAx = some negAx)
    (hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules decls) o rules)
    (h : fastEntailsConsistent o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws qAx negAx = some v) :
    FastVerdictSpec (collectNamedIndividuals o rules decls) o rules qAx v := by
  have hsat := fun extra b (hb : fastSat o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws extra = some b) => fastSat_sound hr hW hb
  have hcex := counterexample_satWithRules_iff realBuiltinSem
    (collectNamedIndividuals o rules decls) o rules hneg
  have general : ∀ {v},
      (let (rNeg, wNeg?) := fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
        (concreteSourceProps o rules) ws [negAx]
       let ws1 := wNeg?.toList ++ ws
       match rNeg with
       | some false => (some InclusionVerdict.entailed, wNeg?.toList)
       | some true =>
         let (v?, wQ) := fastQueryVerdictWithWitness
           (fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
             (concreteSourceProps o rules) ws1) qAx
         (v?, wNeg?.toList ++ wQ)
       | none => (none, wNeg?.toList)).1 = some v →
      FastVerdictSpec (collectNamedIndividuals o rules decls) o rules qAx v := by
    intro v hv
    cases hn : fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws [negAx] with
    | mk rNeg wNeg? =>
      rw [hn] at hv
      dsimp only at hv
      cases rNeg with
      | none => cases hv
      | some b =>
        obtain ⟨hb, hwNeg⟩ := fastSatWithWitness_sound hr hW hn
        cases b with
        | false =>
          cases hv
          refine ⟨hcons, Classical.byContradiction fun hent => ?_⟩
          exact absurd (hb.mpr (hcex.mpr hent)) (by simp)
        | true =>
          have hW1 : ∀ w ∈ wNeg?.toList ++ ws,
              WitnessValid o rules (collectNamedIndividuals o rules decls) w := by
            intro w hm
            simp only [List.mem_append, Option.mem_toList] at hm
            rcases hm with hm | hm
            · exact hwNeg w hm rfl
            · exact hW w hm
          unfold fastQueryVerdictWithWitness at hv
          dsimp only at hv
          exact fastQueryVerdict_sound
            (fun b hb' => fastSat_sound hr hW1 hb') hcons
            (.inl (hcex.mp (hb.mp rfl))) hv
  unfold fastEntailsConsistent fastEntailsConsistentPool at h
  dsimp only at h
  split at h
  · rename_i t u e
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      split at h
      · rename_i hbm
        let nAx := Axiom.subClassOf (.named thing) (.objectSome (.named topObjectProperty) e)
        have hsatNeg : SatisfiableWithRules realDatatypeMap realBuiltinSem
            (collectNamedIndividuals o rules decls) ([nAx] ++ o) rules := by
          have hs := hsat [nAx] true (by
            unfold fastSat fastSatWithWitness
            change (if fastByModel true (concreteSourceProps o rules) ws [nAx] = true
              then (some true, none) else _).1 = some true
            simp [nAx, hbm])
          exact hs.mp rfl
        unfold fastQueryVerdictWithWitness at h
        dsimp only at h
        exact fastQueryVerdict_sound (fun b hb' => hsat [qAx] b hb') hcons
          (.inl (hcex.mp hsatNeg)) h
      · split at h
        · cases h
        · rename_i a ha
          have hr' : rulesRealSafeBuiltins
              (dropInertHeadObjPropRules (witnessAssertion queryWitnessRole a e :: o) rules) = true := by
            simp only [rulesRealSafeBuiltins, List.all_eq_true] at hr ⊢
            intro r hrm
            exact hr r (List.mem_filter.mp hrm).1
          have hdropIff := dropInertHeadObjPropRules_sat_iff realBuiltinSem realBuiltinSem_extendObjProp
            (namedInds := collectNamedIndividuals o rules decls)
            (o := witnessAssertion queryWitnessRole a e :: o) (rules := rules)
          split at h
          · rename_i hd
            have hwa := hdropIff.mpr ((fastDecide_sound hr' hd).mp rfl)
            unfold fastQueryVerdictWithWitness at h
            dsimp only at h
            exact fastQueryVerdict_sound (fun b hb' => hsat [qAx] b hb') hcons
              (.inl (not_entailsWithRules_of_witnessAssertion realBuiltinSem _ o rules hneg _ a hwa)) h
          · rename_i hd
            dsimp only at h
            split at h
            · rename_i hfresh
              cases h
              have hnw : ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem
                  (collectNamedIndividuals o rules decls)
                  (witnessAssertion queryWitnessRole a e :: o) rules := fun hs =>
                absurd ((fastDecide_sound hr' hd).mpr (hdropIff.mp hs)) (by simp)
              exact ⟨hcons, entailsWithRules_of_witnessAssertion_unsat realBuiltinSem
                realBuiltinSem_extendObjProp hneg hfresh hnw⟩
            · cases h
          · cases h
    · exact general h
  · exact general h

/-- **Pool-aware fast SWRL entailment is exact under the official semantics** on certified inputs,
    given any pool of valid witnesses for `(o, rules)`. -/
theorem entailsFastPool_sound {o : Ontology} {rules : List SWRLRule} {declInds : List IRI}
    {qAx : Axiom} {knownConsistent : Bool} {witnesses : List FastWitness} {v : InclusionVerdict}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true)
    (hk : knownConsistent = true → SatisfiableWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) o rules)
    (hw : ∀ w ∈ witnesses,
      WitnessValid o rules w.namedInds w)
    {lowerBound : Axiom → Bool}
    (hlb : lowerBound qAx = true → EntailsWithRules realDatatypeMap realBuiltinSem
      (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) o rules [qAx])
    (h : (entailsFastPool? o rules declInds qAx knownConsistent witnesses lowerBound).1 = some v) :
    FastVerdictSpec (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx))
      o rules qAx v := by
  unfold entailsFastPool? at h
  split at h
  · cases h
  rename_i negAx hneg
  dsimp only at h
  split at h
  · cases h
  have hc : fastCert o rules = true := by simp [fastCert, ho, hr]
  simp only [hc, ↓reduceIte] at h
  split at h
  · rename_i ws hstart
    simp only [Option.some.injEq] at h
    subst h
    split at hstart
    · cases hstart
    · cases hd : decideWithSWRLFastWitness? o (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) rules with
      | error _ => rw [hd] at hstart; cases hstart
      | ok res =>
        rw [hd] at hstart
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hstart
        obtain ⟨hres, _⟩ := hstart
        cases res with
        | mk ob ow =>
          dsimp only at hres; subst hres
          exact fun hs => absurd ((decideWithSWRLFastWitness_sound ho hr hx hd).mpr hs) (by simp)
  · rename_i ws hstart
    split at h
    · rename_i hlbq
      cases h
      have hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem
          (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) o rules := by
        split at hstart
        · rename_i hkc; exact hk hkc
        · cases hd : decideWithSWRLFastWitness? o (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) rules with
          | error _ => rw [hd] at hstart; cases hstart
          | ok res =>
            rw [hd] at hstart
            simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hstart
            obtain ⟨hres, _⟩ := hstart
            cases res with
            | mk ob ow =>
              dsimp only at hres; subst hres
              exact (decideWithSWRLFastWitness_sound ho hr hx hd).mp rfl
      exact ⟨hcons, hlb hlbq⟩
    dsimp only at h
    split at hstart
    · rename_i hkc
      simp only [Except.ok.injEq, Prod.mk.injEq] at hstart
      obtain ⟨-, rfl⟩ := hstart
      refine fastEntailsConsistent_sound hr (fun w hw' => ?_) hneg (hk hkc) h
      obtain ⟨hmem, heq⟩ := List.mem_filter.mp hw'
      rw [← beq_iff_eq.mp heq]
      exact hw w hmem
    · cases hd : decideWithSWRLFastWitness? o (collectNamedIndividuals o rules (declInds ++ axiomNamedInds qAx)) rules with
      | error _ => rw [hd] at hstart; cases hstart
      | ok res =>
        rw [hd] at hstart
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hstart
        obtain ⟨hres, rfl⟩ := hstart
        cases res with
        | mk ob ow =>
          dsimp only at hres; subst hres
          refine fastEntailsConsistent_sound hr (fun w hw' => ?_) hneg
            ((decideWithSWRLFastWitness_sound ho hr hx hd).mp rfl) h
          simp only [Option.mem_toList] at hw'
          subst hw'
          exact witnessValid_of_fastWitness ho hr hx hd
  · cases h

/-- Every model the pool check returns is a valid witness for `o` with its rules. -/
theorem fastEntailsConsistentPool_models {o : Ontology} {rules : List SWRLRule} {decls : List IRI}
    {ws : List FastWitness} {qAx negAx : Axiom} (hr : rulesRealSafeBuiltins rules = true) :
    ∀ w ∈ (fastEntailsConsistentPool o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws qAx negAx).2,
      WitnessValid o rules (collectNamedIndividuals o rules decls) w := by
  have hq : ∀ ws', ∀ w ∈ (fastQueryVerdictWithWitness (fastSatWithWitness o rules decls
      (collectNamedIndividuals o rules decls) true (concreteSourceProps o rules) ws') qAx).2,
      WitnessValid o rules (collectNamedIndividuals o rules decls) w := by
    intro ws' w hw
    unfold fastQueryVerdictWithWitness at hw
    exact fastSatWithWitness_model hr (Option.mem_toList.mp hw)
  have hn : ∀ w ∈ (fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
      (concreteSourceProps o rules) ws [negAx]).2.toList,
      WitnessValid o rules (collectNamedIndividuals o rules decls) w := fun w hw =>
    fastSatWithWitness_model hr (Option.mem_toList.mp hw)
  have general : ∀ w ∈
      (let (rNeg, wNeg?) := fastSatWithWitness o rules decls
        (collectNamedIndividuals o rules decls) true (concreteSourceProps o rules) ws [negAx]
       let ws1 := wNeg?.toList ++ ws
       match rNeg with
       | some false => (some InclusionVerdict.entailed, wNeg?.toList)
       | some true =>
         let (v?, wQ) := fastQueryVerdictWithWitness
           (fastSatWithWitness o rules decls (collectNamedIndividuals o rules decls) true
             (concreteSourceProps o rules) ws1) qAx
         (v?, wNeg?.toList ++ wQ)
       | none => (none, wNeg?.toList)).2,
      WitnessValid o rules (collectNamedIndividuals o rules decls) w := by
    intro w hw
    dsimp only at hw
    split at hw
    · exact hn w hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact hn w hw
      · exact hq _ w hw
    · exact hn w hw
  intro w hw
  unfold fastEntailsConsistentPool at hw
  dsimp only at hw
  split at hw
  · split at hw
    · split at hw
      · exact hq _ w hw
      · split at hw
        · cases hw
        · split at hw
          · exact hq _ w hw
          · cases hw
          · cases hw
    · exact general w hw
  · exact general w hw

/-- The models `entailsFastPool?` returns are valid witnesses, so a session may keep them. -/
theorem entailsFastPool_models {o : Ontology} {rules : List SWRLRule} {declInds : List IRI}
    {qAx : Axiom} {knownConsistent : Bool} {witnesses : List FastWitness}
    (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hx : concreteGroundingExact o rules = true) {lowerBound : Axiom → Bool} :
    ∀ w ∈ (entailsFastPool? o rules declInds qAx knownConsistent witnesses lowerBound).2,
      WitnessValid o rules w.namedInds w := by
  have key : ∀ {N w}, WitnessValid o rules N w → WitnessValid o rules w.namedInds w :=
    fun h => by have := h.1; subst this; exact h
  intro w hw
  unfold entailsFastPool? at hw
  split at hw
  · cases hw
  dsimp only at hw
  split at hw
  · cases hw
  have hc : fastCert o rules = true := by simp [fastCert, ho, hr]
  simp only [hc, ↓reduceIte] at hw
  split at hw
  · cases hw
  · rename_i ws hstart
    have hws : ∀ w ∈ (if knownConsistent = true then [] else ws), WitnessValid o rules w.namedInds w := by
      intro w' hw'
      split at hw'
      · cases hw'
      · rename_i hk
        simp only [hk, Bool.false_eq_true, ↓reduceIte] at hstart
        cases hd : decideWithSWRLFastWitness? o (collectNamedIndividuals o rules
            (declInds ++ axiomNamedInds qAx)) rules with
        | error _ => rw [hd] at hstart; cases hstart
        | ok res =>
          rw [hd] at hstart
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hstart
          obtain ⟨hres, rfl⟩ := hstart
          obtain ⟨ob, ow⟩ := res
          dsimp only at hres hw'; subst hres
          have := Option.mem_toList.mp hw'
          subst this
          exact key (witnessValid_of_fastWitness ho hr hx hd)
    split at hw
    · exact hws w hw
    · rcases List.mem_append.mp hw with hw | hw
      · exact hws w hw
      · exact key (fastEntailsConsistentPool_models hr w hw)
  · cases hw

/-- **Entailment queries through the fast SWRL check are exact under the official semantics**
    on certified inputs (`real_semantics_certified`: a real-free ontology, real-safe DL-safe
    rules, `swrl_grounding_exact`). -/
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
      o rules qAx v :=
  entailsFastPool_sound ho hr hx hk
    (fun w hw' => witnessValid_of_fastWitness ho hr hx (hw w (Option.mem_toList.mp hw')))
    hlb h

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
    cases h0 : decideOpenRules? o names rules with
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
          exact fun hs => absurd ((decideOpenRules_sound ho hr h0).mpr hs) (by simp)
        | true =>
          simp only [h0] at h
          have hcons : SatisfiableWithRules realDatatypeMap realBuiltinSem names o rules :=
            (decideOpenRules_sound ho hr h0).mp rfl
          cases h1 : decideOpenRules? (negAx :: o) names rules with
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
                exact absurd ((decideOpenRules_sound hnegOntRF hr h1).mpr (hcex.mpr hne)) (by simp)
              | true =>
                simp only [h1] at h
                have hne : ¬ EntailsWithRules realDatatypeMap realBuiltinSem names o rules [qAx] :=
                  hcex.mp ((decideOpenRules_sound hnegOntRF hr h1).mp rfl)
                cases h2 : decideOpenRules? (qAx :: o) names rules with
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
                        absurd ((decideOpenRules_sound hqOntRF hr h2).mpr hs) (by simp)⟩
                    | true =>
                      simp only [h2, Option.some.injEq] at h
                      subst h
                      exact ⟨(decideOpenRules_sound hqOntRF hr h2).mp rfl, hne⟩

end Main

end Sabrina.OWL2.SWRL
