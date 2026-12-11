import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.OWL2.RealTransfer

/-! # DL-safe rules under the official semantics

A rule is *real-free* when it has no built-in atom, no data variable, and its class, data
range and data property atoms are real-free (`Sabrina.OWL2.Axiom.realFree`). Such a rule does
not read the built-in semantics or the data domain beyond literal values, so the simulation of
`Sabrina.OWL2.RealTransfer` preserves it. With a real-free ontology and real-free rules,
`datatypeMap` and `realDatatypeMap` have the same satisfiable rule bases and the same
entailments, for any built-in semantics on either side. -/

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

section Sim

variable {d₁ d₂ : DatatypeMap} {i : Interpretation d₁} {j : Interpretation d₂}

theorem evalIArg_sim (S : DataSim i j) (σI : IRI → i.Object) (a : IArg) :
    evalIArg j (fun v => S.fo (σI v)) a = S.fo (evalIArg i σI a) := by
  cases a <;> simp [evalIArg, S.inds]

theorem evalDArg_sim (S : DataSim i j) {a : DArg} (ha : a.isLit = true)
    (σDj : IRI → j.Data) (σDi : IRI → i.Data) :
    evalDArg j σDj a = S.fd (evalDArg i σDi a) := by
  cases a with
  | var _ => simp [DArg.isLit] at ha
  | lit l => exact S.lit l

theorem atomHolds_sim (S : DataSim i j) (bJ : BuiltinSemantics d₂) (bI : BuiltinSemantics d₁)
    (σI : IRI → i.Object) (σDj : IRI → j.Data) (σDi : IRI → i.Data) (a : SWRLAtom)
    (ha : a.realFree = true) :
    atomHolds bJ j (fun v => S.fo (σI v)) σDj a ↔ atomHolds bI i σI σDi a := by
  cases a with
  | classAtom c x =>
    simp only [atomHolds, evalIArg_sim]; exact S.classHolds_iff c ha _
  | dataRangeAtom d x =>
    simp only [SWRLAtom.realFree, Bool.and_eq_true] at ha
    simp only [atomHolds]; rw [evalDArg_sim S ha.2 σDj σDi]
    exact S.dataHolds_iff d ha.1 _
  | objectPropertyAtom r x y =>
    simp only [atomHolds, evalIArg_sim]; exact S.objectHolds_iff r _ _
  | dataPropertyAtom p x y =>
    simp only [SWRLAtom.realFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    simp only [atomHolds, evalIArg_sim]; rw [evalDArg_sim S ha.2 σDj σDi]
    exact S.dp_fd ha.1 _ _
  | sameIndividualAtom x y =>
    simp only [atomHolds, evalIArg_sim]; exact S.fo_eq_iff
  | differentIndividualsAtom x y =>
    simp only [atomHolds, evalIArg_sim]; exact not_congr S.fo_eq_iff
  | builtinAtom _ _ => simp [SWRLAtom.realFree] at ha

theorem satisfiesDLSafeRule_sim (S : DataSim i j) (bJ : BuiltinSemantics d₂)
    (bI : BuiltinSemantics d₁) (namedInds : List IRI) (r : SWRLRule) (hr : r.realFree = true) :
    satisfiesDLSafeRule bJ namedInds j r ↔ satisfiesDLSafeRule bI namedInds i r := by
  simp only [SWRLRule.realFree, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨hbody, hhead⟩ := hr
  constructor
  · intro hj σI σD hv hb a ha
    have hv' : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, S.fo (σI v) = j.individuals (.named a) := by
      intro v hvm
      obtain ⟨a, ham, he⟩ := hv v hvm
      exact ⟨a, ham, by rw [he, S.inds]⟩
    have hb' : ∀ a ∈ r.body, atomHolds bJ j (fun v => S.fo (σI v)) (fun v => S.fd (σD v)) a :=
      fun a ha => (atomHolds_sim S bJ bI σI _ σD a (hbody a ha)).mpr (hb a ha)
    exact (atomHolds_sim S bJ bI σI _ σD a (hhead a ha)).mp (hj _ _ hv' hb' a ha)
  · intro hi σI σD hv hb a ha
    obtain ⟨σI', rfl⟩ : ∃ σI' : IRI → i.Object, (fun v => S.fo (σI' v)) = σI :=
      ⟨fun v => S.go (σI v), funext fun v => S.fo_go _⟩
    obtain ⟨y0⟩ := i.dataNonempty
    have hv' : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, σI' v = i.individuals (.named a) := by
      intro v hvm
      obtain ⟨a, ham, he⟩ := hv v hvm
      rw [S.inds] at he
      exact ⟨a, ham, S.fo_inj he⟩
    have hb' : ∀ a ∈ r.body, atomHolds bI i σI' (fun _ => y0) a :=
      fun a ha => (atomHolds_sim S bJ bI σI' σD _ a (hbody a ha)).mp (hb a ha)
    exact (atomHolds_sim S bJ bI σI' σD _ a (hhead a ha)).mpr (hi _ _ hv' hb' a ha)

theorem modelsWithRules_sim (S : DataSim i j) (bJ : BuiltinSemantics d₂)
    (bI : BuiltinSemantics d₁) (namedInds : List IRI) {o : Ontology} {rules : List SWRLRule}
    (ho : o.realFree = true) (hr : rulesRealFree rules = true) :
    modelsWithRules bJ namedInds j o rules ↔ modelsWithRules bI namedInds i o rules := by
  have hr' : ∀ r ∈ rules, r.realFree = true := List.all_eq_true.mp hr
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

/-- With a real-free ontology and real-free rules, a `datatypeMap` consistency verdict is the
    verdict under the official OWL 2 datatype map, for any built-in semantics. -/
theorem satisfiableWithRules_real_iff (bI : BuiltinSemantics datatypeMap)
    (bR : BuiltinSemantics realDatatypeMap) (namedInds : List IRI) {o : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealFree rules = true) :
    SatisfiableWithRules datatypeMap bI namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap bR namedInds o rules :=
  ⟨fun ⟨i, hi⟩ => ⟨i.toReal, (modelsWithRules_sim i.toRealSim bR bI namedInds ho hr).mpr hi⟩,
   fun ⟨j, hj⟩ => ⟨j.ofReal, (modelsWithRules_sim j.ofRealSim bI bR namedInds ho hr).mpr hj⟩⟩

/-- The same for entailment of a real-free query. -/
theorem entailsWithRules_real_iff (bI : BuiltinSemantics datatypeMap)
    (bR : BuiltinSemantics realDatatypeMap) (namedInds : List IRI) {o q : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealFree rules = true)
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
