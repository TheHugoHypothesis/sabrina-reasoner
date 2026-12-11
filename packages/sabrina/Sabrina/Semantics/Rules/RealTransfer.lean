import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.OWL2.RealTransfer

/-! # DL-safe rules under the official semantics

A rule is *real-safe* (`SWRLRule.realSafe`) when it has no built-in atom, its class and data
range atoms are real-free (`Sabrina.OWL2.Axiom.realFree`), no data property atom uses
`owl:topDataProperty`, and every data variable is bound by a body data property atom
`p(x, ?v)` (data-safe). In a model built by the simulation of `Sabrina.OWL2.RealTransfer`, every
data property value comes from the other model, so a bound data variable only takes values the
simulation matches. With a real-free ontology and real-safe rules, `datatypeMap` and
`realDatatypeMap` have the same satisfiable rule bases and the same entailments, for any
built-in semantics on either side. Real-free rules (no data variable at all,
`SWRLRule.realFree`) are real-safe. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

def DArg.isLit : DArg → Bool
  | .lit _ => true
  | .var _ => false

def SWRLAtom.realFree : SWRLAtom → Bool
  | .classAtom c _ => c.realFree
  | .dataRangeAtom d a => d.realFree && a.isLit
  | .objectPropertyAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. => true
  | .dataPropertyAtom p _ b => p != topDataProperty && b.isLit
  | .builtinAtom _ _ => false

def SWRLRule.realFree (r : SWRLRule) : Bool :=
  r.body.all SWRLAtom.realFree && r.head.all SWRLAtom.realFree

/-- The runtime condition on a rule base. -/
def rulesRealFree (rules : List SWRLRule) : Bool := rules.all SWRLRule.realFree

/-- An atom the simulation preserves once its data variables are matched: no built-in, real-free
    class and data range, and a data property other than `owl:topDataProperty`. Data variables
    are allowed. -/
def SWRLAtom.realSafe : SWRLAtom → Bool
  | .classAtom c _ => c.realFree
  | .dataRangeAtom d _ => d.realFree
  | .objectPropertyAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. => true
  | .dataPropertyAtom p _ _ => p != topDataProperty
  | .builtinAtom _ _ => false

/-- `v` is bound by a body atom `p(x, ?v)` with `p ≠ owl:topDataProperty`. -/
def SWRLRule.bindsData (r : SWRLRule) (v : IRI) : Bool :=
  r.body.any fun
    | .dataPropertyAtom p _ (.var w) => p != topDataProperty && w == v
    | _ => false

/-- A *real-safe* rule: real-safe atoms, and every data variable bound by a body data property
    atom (data-safe). Every real-free rule is real-safe (`SWRLRule.realSafe_of_realFree`). -/
def SWRLRule.realSafe (r : SWRLRule) : Bool :=
  (r.body.all SWRLAtom.realSafe && r.head.all SWRLAtom.realSafe) &&
    (r.body ++ r.head).all fun a => a.dVars.all r.bindsData

/-- The runtime condition on a rule base. -/
def rulesRealSafe (rules : List SWRLRule) : Bool := rules.all SWRLRule.realSafe

theorem SWRLAtom.realSafe_of_realFree {a : SWRLAtom} (h : a.realFree = true) :
    a.realSafe = true ∧ a.dVars = [] := by
  cases a with
  | classAtom c x => exact ⟨h, rfl⟩
  | dataRangeAtom d x =>
    simp only [SWRLAtom.realFree, Bool.and_eq_true] at h
    cases x with
    | var _ => simp [DArg.isLit] at h
    | lit _ => exact ⟨h.1, rfl⟩
  | objectPropertyAtom => exact ⟨rfl, rfl⟩
  | sameIndividualAtom => exact ⟨rfl, rfl⟩
  | differentIndividualsAtom => exact ⟨rfl, rfl⟩
  | dataPropertyAtom p x y =>
    simp only [SWRLAtom.realFree, Bool.and_eq_true] at h
    cases y with
    | var _ => simp [DArg.isLit] at h
    | lit _ => exact ⟨h.1, rfl⟩
  | builtinAtom _ _ => simp [SWRLAtom.realFree] at h

theorem SWRLRule.realSafe_of_realFree {r : SWRLRule} (h : r.realFree = true) : r.realSafe = true := by
  simp only [SWRLRule.realFree, Bool.and_eq_true, List.all_eq_true] at h
  simp only [SWRLRule.realSafe, Bool.and_eq_true, List.all_eq_true, List.mem_append]
  refine ⟨⟨fun a ha => (SWRLAtom.realSafe_of_realFree (h.1 a ha)).1,
    fun a ha => (SWRLAtom.realSafe_of_realFree (h.2 a ha)).1⟩, fun a ha v hv => ?_⟩
  rcases ha with ha | ha
  · rw [(SWRLAtom.realSafe_of_realFree (h.1 a ha)).2] at hv; cases hv
  · rw [(SWRLAtom.realSafe_of_realFree (h.2 a ha)).2] at hv; cases hv

theorem rulesRealSafe_of_realFree {rules : List SWRLRule} (h : rulesRealFree rules = true) :
    rulesRealSafe rules = true :=
  List.all_eq_true.mpr fun r hr => SWRLRule.realSafe_of_realFree (List.all_eq_true.mp h r hr)

section Sim

variable {d₁ d₂ : DatatypeMap} {i : Interpretation d₁} {j : Interpretation d₂}

theorem evalIArg_sim (S : DataSim i j) (σI : IRI → i.Object) (a : IArg) :
    evalIArg j (fun v => S.fo (σI v)) a = S.fo (evalIArg i σI a) := by
  cases a <;> simp [evalIArg, S.inds]

theorem evalDArg_sim (S : DataSim i j) {σDj : IRI → j.Data} {σDi : IRI → i.Data} (a : DArg)
    (hag : ∀ v ∈ a.vars, σDj v = S.fd (σDi v)) :
    evalDArg j σDj a = S.fd (evalDArg i σDi a) := by
  cases a with
  | var v => exact hag v (by simp [DArg.vars])
  | lit l => exact S.lit l

theorem atomHolds_sim (S : DataSim i j) (bJ : BuiltinSemantics d₂) (bI : BuiltinSemantics d₁)
    (σI : IRI → i.Object) {σDj : IRI → j.Data} {σDi : IRI → i.Data} (a : SWRLAtom)
    (ha : a.realSafe = true) (hag : ∀ v ∈ a.dVars, σDj v = S.fd (σDi v)) :
    atomHolds bJ j (fun v => S.fo (σI v)) σDj a ↔ atomHolds bI i σI σDi a := by
  cases a with
  | classAtom c x =>
    simp only [atomHolds, evalIArg_sim]; exact S.classHolds_iff c ha _
  | dataRangeAtom d x =>
    simp only [atomHolds]; rw [evalDArg_sim S x hag]
    exact S.dataHolds_iff d ha _
  | objectPropertyAtom r x y =>
    simp only [atomHolds, evalIArg_sim]; exact S.objectHolds_iff r _ _
  | dataPropertyAtom p x y =>
    simp only [SWRLAtom.realSafe, bne_iff_ne, ne_eq] at ha
    simp only [atomHolds, evalIArg_sim]; rw [evalDArg_sim S y hag]
    exact S.dp_fd ha _ _
  | sameIndividualAtom x y =>
    simp only [atomHolds, evalIArg_sim]; exact S.fo_eq_iff
  | differentIndividualsAtom x y =>
    simp only [atomHolds, evalIArg_sim]; exact not_congr S.fo_eq_iff
  | builtinAtom _ _ => simp [SWRLAtom.realSafe] at ha

/-- A bound data variable takes, in `j`, a value of the image of `S.fd`. -/
private theorem bound_in_image (S : DataSim i j) (bJ : BuiltinSemantics d₂) {r : SWRLRule}
    {σI : IRI → i.Object} {σDj : IRI → j.Data}
    (hb : ∀ a ∈ r.body, atomHolds bJ j (fun v => S.fo (σI v)) σDj a) {v : IRI}
    (hv : r.bindsData v = true) : ∃ y, S.fd y = σDj v := by
  obtain ⟨a, ham, ha⟩ := List.any_eq_true.mp hv
  match a, ha with
  | .dataPropertyAtom p x (.var w), ha =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ha
    obtain ⟨hp, rfl⟩ := ha
    have h := hb _ ham
    simp only [atomHolds, evalIArg_sim, evalDArg] at h
    obtain ⟨y, hy, _⟩ := (S.dprops p hp _ _).mp h
    exact ⟨y, hy⟩

theorem satisfiesDLSafeRule_sim (S : DataSim i j) (bJ : BuiltinSemantics d₂)
    (bI : BuiltinSemantics d₁) (namedInds : List IRI) (r : SWRLRule) (hr : r.realSafe = true) :
    satisfiesDLSafeRule bJ namedInds j r ↔ satisfiesDLSafeRule bI namedInds i r := by
  simp only [SWRLRule.realSafe, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨hbody, hhead⟩, hsafe⟩ := hr
  have hsafe' : ∀ a ∈ r.body ++ r.head, ∀ v ∈ a.dVars, r.bindsData v = true :=
    hsafe
  constructor
  · intro hj σI σD hv hb a ha
    have hag : ∀ (a : SWRLAtom) v, v ∈ a.dVars → S.fd (σD v) = S.fd (σD v) := fun _ _ _ => rfl
    have hv' : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, S.fo (σI v) = j.individuals (.named a) := by
      intro v hvm
      obtain ⟨a, ham, he⟩ := hv v hvm
      exact ⟨a, ham, by rw [he, S.inds]⟩
    have hb' : ∀ a ∈ r.body, atomHolds bJ j (fun v => S.fo (σI v)) (fun v => S.fd (σD v)) a :=
      fun a ha => (atomHolds_sim S bJ bI σI a (hbody a ha) (hag a)).mpr (hb a ha)
    exact (atomHolds_sim S bJ bI σI a (hhead a ha) (hag a)).mp (hj _ _ hv' hb' a ha)
  · intro hi σI σDj hv hb a ha
    obtain ⟨σI', rfl⟩ : ∃ σI' : IRI → i.Object, (fun v => S.fo (σI' v)) = σI :=
      ⟨fun v => S.go (σI v), funext fun v => S.fo_go _⟩
    obtain ⟨y0⟩ := i.dataNonempty
    classical
    let σDi : IRI → i.Data := fun v => if h : ∃ y, S.fd y = σDj v then h.choose else y0
    have hag : ∀ a ∈ r.body ++ r.head, ∀ v ∈ a.dVars, σDj v = S.fd (σDi v) := by
      intro a ham v hv
      have hex := bound_in_image S bJ hb (hsafe' a ham v hv)
      show σDj v = S.fd (if h : ∃ y, S.fd y = σDj v then h.choose else y0)
      rw [dite_eq_left hex]
      exact hex.choose_spec.symm
    have hv' : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, σI' v = i.individuals (.named a) := by
      intro v hvm
      obtain ⟨a, ham, he⟩ := hv v hvm
      rw [S.inds] at he
      exact ⟨a, ham, S.fo_inj he⟩
    have hb' : ∀ a ∈ r.body, atomHolds bI i σI' σDi a := fun a ham =>
      (atomHolds_sim S bJ bI σI' a (hbody a ham) (hag a (List.mem_append_left _ ham))).mp
        (hb a ham)
    exact (atomHolds_sim S bJ bI σI' a (hhead a ha) (hag a (List.mem_append_right _ ha))).mpr
      (hi _ _ hv' hb' a ha)

theorem modelsWithRules_sim (S : DataSim i j) (bJ : BuiltinSemantics d₂)
    (bI : BuiltinSemantics d₁) (namedInds : List IRI) {o : Ontology} {rules : List SWRLRule}
    (ho : o.realFree = true) (hr : rulesRealSafe rules = true) :
    modelsWithRules bJ namedInds j o rules ↔ modelsWithRules bI namedInds i o rules := by
  have hr' : ∀ r ∈ rules, r.realSafe = true := List.all_eq_true.mp hr
  constructor
  · rintro ⟨assignJ, hs, hrules⟩
    let assign : String → String → i.Object := fun d k => S.go (assignJ d k)
    have hfun : (fun d k => S.fo (assign d k)) = assignJ := by
      funext d k; exact S.fo_go _
    have S' := S.withAnonymous assign
    rw [hfun] at S'
    exact ⟨assign, (S'.satisfies_iff ho).mp hs,
      fun r hrm => (satisfiesDLSafeRule_sim S' bJ bI namedInds r (hr' r hrm)).mp (hrules r hrm)⟩
  · rintro ⟨assign, hs, hrules⟩
    let S' := S.withAnonymous assign
    exact ⟨_, (S'.satisfies_iff ho).mpr hs,
      fun r hrm => (satisfiesDLSafeRule_sim S' bJ bI namedInds r (hr' r hrm)).mpr (hrules r hrm)⟩

end Sim

/-- With a real-free ontology and real-safe rules, a `datatypeMap` consistency verdict is the
    verdict under the official OWL 2 datatype map, for any built-in semantics. -/
theorem satisfiableWithRules_real_iff (bI : BuiltinSemantics datatypeMap)
    (bR : BuiltinSemantics realDatatypeMap) (namedInds : List IRI) {o : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealSafe rules = true) :
    SatisfiableWithRules datatypeMap bI namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap bR namedInds o rules :=
  ⟨fun ⟨i, hi⟩ => ⟨i.toReal, (modelsWithRules_sim i.toRealSim bR bI namedInds ho hr).mpr hi⟩,
   fun ⟨j, hj⟩ => ⟨j.ofReal, (modelsWithRules_sim j.ofRealSim bI bR namedInds ho hr).mpr hj⟩⟩

/-- The same for entailment of a real-free query. -/
theorem entailsWithRules_real_iff (bI : BuiltinSemantics datatypeMap)
    (bR : BuiltinSemantics realDatatypeMap) (namedInds : List IRI) {o q : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealSafe rules = true)
    (hq : q.realFree = true) :
    EntailsWithRules datatypeMap bI namedInds o rules q ↔
      EntailsWithRules realDatatypeMap bR namedInds o rules q := by
  constructor
  · intro h j hj
    have hi := (modelsWithRules_sim j.ofRealSim bI bR namedInds ho hr).mpr hj
    exact (j.ofRealSim.models_iff hq).mp (h _ hi)
  · intro h i hi
    have hj := (modelsWithRules_sim i.toRealSim bR bI namedInds ho hr).mpr hi
    exact (i.toRealSim.models_iff hq).mp (h _ hj)

end Sabrina.OWL2.SWRL
