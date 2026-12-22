import Sabrina.Semantics.Rules.RealTransfer
import Sabrina.Semantics.OWL2.RealTransferFull

/-! # Rules without data variables under the official semantics

A rule is *data-ground* (`SWRLRule.dataGround`) when it has no data variable and no built-in.
Its variables range over named individuals, so it holds in an interpretation exactly when an
implication between finitely many axioms does (`satisfiesDLSafeRule_iff_groundAxiom`): every atom
under a choice of names is an assertion, a (dis)equality or a data range membership. The model
equivalences of `Sabrina.Semantics.OWL2.RealTransferFull` preserve every finite set of axioms, so
with data-ground rules `datatypeMap` and `realDatatypeMap` agree for **every** ontology and query,
including `owl:real`, `owl:topDataProperty` and datatype definitions, and for any built-in
semantics (`satisfiableWithRules_real_iff_ground`, `entailsWithRules_real_iff_ground`).

`realRulesOk o rules` is the runtime condition for the rule bridge: data-ground rules, or a
real-free ontology with real-safe rules. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.RealTransferFull

/-- No data variable and no built-in. -/
def SWRLAtom.dataGround : SWRLAtom → Bool
  | .classAtom .. | .objectPropertyAtom .. | .sameIndividualAtom ..
  | .differentIndividualsAtom .. => true
  | .dataRangeAtom _ a | .dataPropertyAtom _ _ a => a.isLit
  | .builtinAtom _ _ => false

def SWRLRule.dataGround (r : SWRLRule) : Bool :=
  r.body.all SWRLAtom.dataGround && r.head.all SWRLAtom.dataGround

def rulesDataGround (rules : List SWRLRule) : Bool := rules.all SWRLRule.dataGround

/-! ## Atoms as axioms -/

/-- The individual of an argument when each variable `v` is the name `ν v`. -/
def IArg.nameOf (ν : IRI → IRI) : IArg → Individual
  | .var v => .named (ν v)
  | .ind a => a

/-- The individuals an argument can be when variables range over `N`. -/
def IArg.choices (N : List IRI) : IArg → List Individual
  | .var _ => N.map .named
  | .ind a => [a]

theorem IArg.nameOf_mem {N : List IRI} {ν : IRI → IRI} {a : IArg} (h : ∀ v ∈ a.vars, ν v ∈ N) :
    a.nameOf ν ∈ a.choices N := by
  cases a with
  | var v => exact List.mem_map_of_mem (h v (List.mem_singleton_self v))
  | ind a => exact List.mem_singleton_self a

/-- The literal `l` belongs to `d`, as an axiom: every object has `l` as an `owl:topDataProperty`
    value in `d`. -/
def literalInRange (l : Literal) (d : DataRange) : Axiom :=
  .subClassOf (.named thing) (.dataSome topDataProperty (.intersection (.oneOf [l]) d))

theorem axiomHolds_literalInRange {dm : DatatypeMap} (i : Interpretation dm) (l : Literal)
    (d : DataRange) : axiomHolds i (literalInRange l d) ↔ dataHolds i (i.literalValue l) d := by
  simp only [literalInRange, axiomHolds, classHolds, dataHolds, List.mem_singleton]
  constructor
  · intro h
    obtain ⟨x⟩ := i.objectNonempty
    obtain ⟨y, -, ⟨l', rfl, rfl⟩, hy⟩ := h x (i.thingExt x)
    exact hy
  · exact fun h x _ => ⟨_, i.topDataExt x _, ⟨l, rfl, rfl⟩, h⟩

/-- A data-ground atom under the names `ν`, as an axiom. -/
def SWRLAtom.groundAxiom (ν : IRI → IRI) : SWRLAtom → Axiom
  | .classAtom c a => .classAssertion c (a.nameOf ν)
  | .dataRangeAtom d (.lit l) => literalInRange l d
  | .objectPropertyAtom r a b => .objectAssertion r (a.nameOf ν) (b.nameOf ν)
  | .dataPropertyAtom p a (.lit l) => .dataAssertion p (a.nameOf ν) l
  | .sameIndividualAtom a b => .sameIndividuals [a.nameOf ν, b.nameOf ν]
  | .differentIndividualsAtom a b => .differentIndividuals [a.nameOf ν, b.nameOf ν]
  | _ => .sameIndividuals []

/-- Every axiom an atom can be under names from `N`. -/
def SWRLAtom.groundAxioms (N : List IRI) : SWRLAtom → List Axiom
  | .classAtom c a => (a.choices N).map (.classAssertion c)
  | .dataRangeAtom d (.lit l) => [literalInRange l d]
  | .objectPropertyAtom r a b =>
    (a.choices N).flatMap fun x => (b.choices N).map (.objectAssertion r x)
  | .dataPropertyAtom p a (.lit l) => (a.choices N).map fun x => .dataAssertion p x l
  | .sameIndividualAtom a b =>
    (a.choices N).flatMap fun x => (b.choices N).map fun y => .sameIndividuals [x, y]
  | .differentIndividualsAtom a b =>
    (a.choices N).flatMap fun x => (b.choices N).map fun y => .differentIndividuals [x, y]
  | _ => [.sameIndividuals []]

theorem SWRLAtom.groundAxiom_mem {N : List IRI} {ν : IRI → IRI} {a : SWRLAtom}
    (h : ∀ v ∈ a.iVars, ν v ∈ N) : a.groundAxiom ν ∈ a.groundAxioms N := by
  have two : ∀ {x y : IArg} {f : Individual → Individual → Axiom},
      (∀ v ∈ (x.vars ++ y.vars).eraseDups, ν v ∈ N) →
      f (x.nameOf ν) (y.nameOf ν) ∈
        (x.choices N).flatMap fun a => (y.choices N).map (f a) := by
    intro x y f h
    exact List.mem_flatMap.mpr ⟨_, IArg.nameOf_mem fun v hv => h v
        (List.mem_eraseDups.mpr (List.mem_append_left _ hv)),
      List.mem_map_of_mem (IArg.nameOf_mem fun v hv => h v
        (List.mem_eraseDups.mpr (List.mem_append_right _ hv)))⟩
  cases a with
  | classAtom c a => exact List.mem_map_of_mem (IArg.nameOf_mem h)
  | dataRangeAtom d a => cases a <;> exact List.mem_singleton_self _
  | objectPropertyAtom r a b => exact two (f := .objectAssertion r) h
  | dataPropertyAtom p a b =>
    cases b with
    | var _ => exact List.mem_singleton_self _
    | lit l =>
      exact List.mem_map_of_mem (f := fun x => Axiom.dataAssertion p x l) (IArg.nameOf_mem h)
  | sameIndividualAtom a b => exact two (f := fun x y => .sameIndividuals [x, y]) h
  | differentIndividualsAtom a b => exact two (f := fun x y => .differentIndividuals [x, y]) h
  | builtinAtom _ _ => exact List.mem_singleton_self _

theorem evalIArg_nameOf {dm : DatatypeMap} (i : Interpretation dm) {ν : IRI → IRI}
    {σI : IRI → i.Object} {a : IArg}
    (h : ∀ v ∈ a.vars, σI v = i.individuals (.named (ν v))) :
    evalIArg i σI a = i.individuals (a.nameOf ν) := by
  cases a with
  | var v => exact h v (List.mem_singleton_self v)
  | ind _ => rfl

theorem atomHolds_iff_groundAxiom {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) {ν : IRI → IRI} {σI : IRI → i.Object} (σD : IRI → i.Data)
    {a : SWRLAtom} (ha : a.dataGround = true)
    (h : ∀ v ∈ a.iVars, σI v = i.individuals (.named (ν v))) :
    atomHolds bSem i σI σD a ↔ axiomHolds i (a.groundAxiom ν) := by
  have left : ∀ {x y : IArg}, (∀ v ∈ (x.vars ++ y.vars).eraseDups,
      σI v = i.individuals (.named (ν v))) →
      evalIArg i σI x = i.individuals (x.nameOf ν) ∧
        evalIArg i σI y = i.individuals (y.nameOf ν) := fun h =>
    ⟨evalIArg_nameOf i fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_left _ hv)),
      evalIArg_nameOf i fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_right _ hv))⟩
  cases a with
  | classAtom c a => simp only [atomHolds, evalIArg_nameOf i h]; exact Iff.rfl
  | dataRangeAtom d a =>
    cases a with
    | var _ => cases ha
    | lit l => exact (axiomHolds_literalInRange i l d).symm
  | objectPropertyAtom r a b =>
    simp only [atomHolds, (left h).1, (left h).2]; exact Iff.rfl
  | dataPropertyAtom p a b =>
    cases b with
    | var _ => cases ha
    | lit l => simp only [atomHolds, evalIArg_nameOf i h]; exact Iff.rfl
  | sameIndividualAtom a b =>
    simp only [atomHolds, (left h).1, (left h).2, SWRLAtom.groundAxiom, axiomHolds,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro he x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact he | exact he.symm
    · exact fun he => he _ (.inl rfl) _ (.inr rfl)
  | differentIndividualsAtom a b =>
    simp [atomHolds, (left h).1, (left h).2, SWRLAtom.groundAxiom, axiomHolds]
  | builtinAtom _ _ => cases ha

/-- **A data-ground rule is a condition on axioms**: for every choice of names, the head axioms
    hold when the body axioms do. -/
theorem satisfiesDLSafeRule_iff_groundAxiom {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (N : List IRI) (i : Interpretation dm) {r : SWRLRule} (hr : r.dataGround = true) :
    satisfiesDLSafeRule bSem N i r ↔
      ∀ ν : IRI → IRI, (∀ v ∈ r.iVars, ν v ∈ N) →
        (∀ a ∈ r.body, axiomHolds i (a.groundAxiom ν)) →
          ∀ a ∈ r.head, axiomHolds i (a.groundAxiom ν) := by
  simp only [SWRLRule.dataGround, Bool.and_eq_true, List.all_eq_true] at hr
  have hbv : ∀ a ∈ r.body, ∀ v ∈ a.iVars, v ∈ r.iVars := fun a ha v hv => by
    simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, List.mem_eraseDups,
      List.mem_append, List.mem_flatMap]
    exact .inl ⟨a, ha, hv⟩
  have hhv : ∀ a ∈ r.head, ∀ v ∈ a.iVars, v ∈ r.iVars := fun a ha v hv => by
    simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, List.mem_eraseDups,
      List.mem_append, List.mem_flatMap]
    exact .inr ⟨a, ha, hv⟩
  constructor
  · intro h ν hν hb a ha
    obtain ⟨y⟩ := i.dataNonempty
    have hσ : ∀ v, (fun v => i.individuals (.named (ν v))) v = i.individuals (.named (ν v)) :=
      fun _ => rfl
    refine (atomHolds_iff_groundAxiom bSem i (fun _ => y) (hr.2 a ha) fun v _ => hσ v).mp
      (h _ (fun _ => y) (fun v hv => ⟨ν v, hν v hv, rfl⟩) (fun b hbm => ?_) a ha)
    exact (atomHolds_iff_groundAxiom bSem i _ (hr.1 b hbm) fun v _ => hσ v).mpr (hb b hbm)
  · intro h σI σD hv hb a ha
    classical
    let ν : IRI → IRI := fun v =>
      if hm : ∃ a ∈ N, σI v = i.individuals (.named a) then hm.choose else v
    have hν : ∀ v ∈ r.iVars, ν v ∈ N ∧ σI v = i.individuals (.named (ν v)) := by
      intro v hvm
      have hm := hv v hvm
      simp only [ν, dite_eq_left hm]
      exact hm.choose_spec
    refine (atomHolds_iff_groundAxiom bSem i σD (hr.2 a ha) fun v hvm =>
      (hν v (hhv a ha v hvm)).2).mpr (h ν (fun v hvm => (hν v hvm).1) (fun b hbm => ?_) a ha)
    exact (atomHolds_iff_groundAxiom bSem i σD (hr.1 b hbm) fun v hvm =>
      (hν v (hbv b hbm v hvm)).2).mp (hb b hbm)

/-- The axioms a rule set reads under names from `N`. -/
def rulesGroundAxioms (N : List IRI) (rules : List SWRLRule) : List Axiom :=
  rules.flatMap fun r => (r.body ++ r.head).flatMap (SWRLAtom.groundAxioms N)

/-- Data-ground rules hold in the same way in two interpretations that agree on
    `rulesGroundAxioms`. -/
theorem rules_congr_of_axioms {d₁ d₂ : DatatypeMap} (b₁ : BuiltinSemantics d₁)
    (b₂ : BuiltinSemantics d₂) {N : List IRI} {rules : List SWRLRule}
    (hr : rulesDataGround rules = true) {i : Interpretation d₁} {j : Interpretation d₂}
    (h : ∀ ax ∈ rulesGroundAxioms N rules, axiomHolds i ax ↔ axiomHolds j ax) :
    (∀ r ∈ rules, satisfiesDLSafeRule b₁ N i r) ↔ ∀ r ∈ rules, satisfiesDLSafeRule b₂ N j r := by
  refine forall_congr' fun r => forall_congr' fun hrm => ?_
  have hg := List.all_eq_true.mp hr r hrm
  rw [satisfiesDLSafeRule_iff_groundAxiom b₁ N i hg, satisfiesDLSafeRule_iff_groundAxiom b₂ N j hg]
  refine forall_congr' fun ν => forall_congr' fun hν => ?_
  have key : ∀ a ∈ r.body ++ r.head,
      (axiomHolds i (a.groundAxiom ν) ↔ axiomHolds j (a.groundAxiom ν)) := by
    intro a ha
    refine h _ (List.mem_flatMap.mpr ⟨r, hrm, List.mem_flatMap.mpr ⟨a, ha, ?_⟩⟩)
    refine SWRLAtom.groundAxiom_mem fun v hv => hν v ?_
    simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, List.mem_eraseDups,
      List.mem_append, List.mem_flatMap]
    exact (List.mem_append.mp ha).imp (fun ha => ⟨a, ha, hv⟩) fun ha => ⟨a, ha, hv⟩
  exact imp_congr
    (forall_congr' fun a => imp_congr_right fun ha => key a (List.mem_append_left _ ha))
    (forall_congr' fun a => imp_congr_right fun ha => key a (List.mem_append_right _ ha))

/-! ## The bridges -/

theorem modelsWithRules_of_holds {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {N : List IRI}
    {i : Interpretation dm} {o : Ontology} {rules : List SWRLRule} (ho : satisfies i o)
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule bSem N i r) : modelsWithRules bSem N i o rules := by
  refine ⟨fun d k => i.individuals (.anonymous d k), ?_⟩
  rw [RealTransferFull.withAnonymous_self]
  exact ⟨ho, hr⟩

section Bridges

variable (bI : BuiltinSemantics datatypeMap) (bR : BuiltinSemantics realDatatypeMap)
  (N : List IRI) {o : Ontology} {rules : List SWRLRule}

/-- **Data-ground rules under the official semantics**, for every ontology: consistency under
    `datatypeMap` is consistency under `realDatatypeMap`, for any built-in semantics. -/
theorem satisfiableWithRules_real_iff_ground (hr : rulesDataGround rules = true) :
    SatisfiableWithRules datatypeMap bI N o rules ↔
      SatisfiableWithRules realDatatypeMap bR N o rules := by
  constructor
  · rintro ⟨i, assign, hs, hrules⟩
    obtain ⟨j, eObj, heq⟩ := exists_real_model_equiv (o ++ rulesGroundAxioms N rules) i
    exact ⟨j, fun d k => eObj ▸ assign d k,
      fun ax hax => (heq assign ax (List.mem_append_left _ hax)).mpr (hs ax hax),
      (rules_congr_of_axioms bR bI hr fun ax hax =>
        heq assign ax (List.mem_append_right _ hax)).mpr hrules⟩
  · rintro ⟨i, assign, hs, hrules⟩
    obtain ⟨j, _, _, hsat, _⟩ :=
      exists_rat_model_equiv (o ++ rulesGroundAxioms N rules) (i.withAnonymous assign)
    exact ⟨j, modelsWithRules_of_holds
      (fun ax hax => (hsat ax (List.mem_append_left _ hax)).mpr (hs ax hax))
      ((rules_congr_of_axioms bI bR hr fun ax hax =>
        hsat ax (List.mem_append_right _ hax)).mpr hrules)⟩

/-- The same for entailment of any query. -/
theorem entailsWithRules_real_iff_ground (q : Ontology) (hr : rulesDataGround rules = true) :
    EntailsWithRules datatypeMap bI N o rules q ↔
      EntailsWithRules realDatatypeMap bR N o rules q := by
  constructor
  · rintro h i ⟨assign₀, hs₀, hrules⟩
    obtain ⟨j, incl, _, hsat, hMain⟩ :=
      exists_rat_model_equiv (o ++ q ++ rulesGroundAxioms N rules) (i.withAnonymous assign₀)
    obtain ⟨assignJ, hsJ⟩ := h j (modelsWithRules_of_holds
      (fun ax hax => (hsat ax (List.mem_append_left _ (List.mem_append_left _ hax))).mpr
        (hs₀ ax hax))
      ((rules_congr_of_axioms bI bR hr fun ax hax =>
        hsat ax (List.mem_append_right _ hax)).mpr hrules))
    exact ⟨fun d k => incl (assignJ d k), fun ax hax =>
      (hMain assignJ ax (List.mem_append_left _ (List.mem_append_right _ hax))).mp (hsJ ax hax)⟩
  · rintro h i ⟨assign₀, hs₀, hrules⟩
    obtain ⟨j, eObj, heq⟩ := exists_real_model_equiv (o ++ q ++ rulesGroundAxioms N rules) i
    obtain ⟨assignJ, hsJ⟩ := h j ⟨fun d k => eObj ▸ assign₀ d k,
      fun ax hax => (heq assign₀ ax (List.mem_append_left _ (List.mem_append_left _ hax))).mpr
        (hs₀ ax hax),
      (rules_congr_of_axioms bR bI hr fun ax hax =>
        heq assign₀ ax (List.mem_append_right _ hax)).mpr hrules⟩
    refine ⟨fun d k => eObj ▸ assignJ d k, fun ax hax => ?_⟩
    have hcast : ∀ {α β : Type} (h : β = α) (f : String → String → β),
        (fun d k => h ▸ (h ▸ f d k)) = f := by
      intro α β h f; subst h; rfl
    exact (heq (fun d k => eObj ▸ assignJ d k) ax
      (List.mem_append_left _ (List.mem_append_right _ hax))).mp
      (by rw [hcast eObj assignJ]; exact hsJ ax hax)

end Bridges

/-- **The runtime condition for the rule bridge**: data-ground rules (any ontology), or a
    real-free ontology with real-safe rules. -/
def realRulesOk (o : Ontology) (rules : List SWRLRule) : Bool :=
  rulesDataGround rules || (o.realFree && rulesRealSafeBuiltins rules)

theorem realRulesOk_of_realFree {o : Ontology} {rules : List SWRLRule} (ho : o.realFree = true)
    (hr : rulesRealSafeBuiltins rules = true) : realRulesOk o rules = true := by
  simp [realRulesOk, ho, hr]

/-- `satisfiableWithRules_real_iff_builtins` and `satisfiableWithRules_real_iff_ground`. -/
theorem satisfiableWithRules_real_iff_ok (N : List IRI) {o : Ontology} {rules : List SWRLRule}
    (h : realRulesOk o rules = true) :
    SatisfiableWithRules datatypeMap stdBuiltinSem N o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  simp only [realRulesOk, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.elim (satisfiableWithRules_real_iff_ground _ _ N)
    fun h => satisfiableWithRules_real_iff_builtins N h.1 h.2

end Sabrina.OWL2.SWRL
