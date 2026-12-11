import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Semantics.OWL2.RealTransfer

/-! # DL-safe rules under the official semantics

The official semantics of a rule base is `realDatatypeMap` with the built-ins `realBuiltinSem`.
A rule is *real-safe* (`SWRLRule.realSafeWith`) when its class and data range atoms are
real-free (`Sabrina.OWL2.Axiom.realFree`), no data property atom uses `owl:topDataProperty`,
built-ins occur only in the body, and every data variable is bound: by a body data property
atom `p(x, ?v)`, or as the first argument of a functional built-in or of `swrlb:equal` whose
other arguments are bound (`SWRLRule.boundData`).

In a model built by the simulations of `Sabrina.OWL2.RealTransfer`, every data property value
comes from the other model, and so does every output of a functional built-in on such values
(`realBuiltinSem_output`, `stdBuiltinSem_output`); built-ins agree on them
(`realBuiltinSem_pull`, `stdBuiltinSem_pull`). Hence:

* with built-ins, `datatypeMap` with `stdBuiltinSem` and `realDatatypeMap` with
  `realBuiltinSem` have the same satisfiable rule bases and entailments
  (`satisfiableWithRules_real_iff_builtins`, `entailsWithRules_real_iff_builtins`);
* without built-ins, this holds for any built-in semantics on either side
  (`satisfiableWithRules_real_iff`, `entailsWithRules_real_iff`). -/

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

def rulesRealFree (rules : List SWRLRule) : Bool := rules.all SWRLRule.realFree

/-- Built-ins whose first argument is a function of the others. -/
def bindsOutput (b : IRI) : Bool := isFunctionalBuiltin b || b == swrlb "equal"

/-- An atom the simulations preserve once its data variables are matched; built-ins only when
    `builtins` is set. -/
def SWRLAtom.realSafeWith (builtins : Bool) : SWRLAtom → Bool
  | .classAtom c _ => c.realFree
  | .dataRangeAtom d _ => d.realFree
  | .objectPropertyAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. => true
  | .dataPropertyAtom p _ _ => p != topDataProperty
  | .builtinAtom _ _ => builtins

abbrev SWRLAtom.realSafe (a : SWRLAtom) : Bool := a.realSafeWith false

def DArg.boundIn (B : List IRI) : DArg → Bool
  | .var v => B.contains v
  | .lit _ => true

/-- The data variables one body atom binds once the variables `B` are bound. -/
def SWRLAtom.bindsWith (builtins : Bool) (B : List IRI) : SWRLAtom → List IRI
  | .dataPropertyAtom p _ (.var w) => if p != topDataProperty then [w] else []
  | .builtinAtom b (.var w :: args) =>
    if builtins && bindsOutput b && args.all (DArg.boundIn B) then [w] else []
  | _ => []

def SWRLRule.boundStep (builtins : Bool) (r : SWRLRule) (B : List IRI) : List IRI :=
  B ++ r.body.flatMap (SWRLAtom.bindsWith builtins B)

/-- The bound data variables of `r`, in at most one round per body atom. -/
def SWRLRule.boundData (builtins : Bool) (r : SWRLRule) : List IRI :=
  Nat.repeat (r.boundStep builtins) (r.body.length + 1) []

/-- A *real-safe* rule. Every real-free rule is real-safe (`SWRLRule.realSafe_of_realFree`). -/
def SWRLRule.realSafeWith (builtins : Bool) (r : SWRLRule) : Bool :=
  (r.body.all (SWRLAtom.realSafeWith builtins) && r.head.all SWRLAtom.realSafe) &&
    (r.body ++ r.head).all fun a => a.dVars.all (r.boundData builtins).contains

/-- Real-safe without built-ins. -/
def SWRLRule.realSafe (r : SWRLRule) : Bool := r.realSafeWith false

def rulesRealSafe (rules : List SWRLRule) : Bool := rules.all SWRLRule.realSafe

/-- The runtime condition on a rule base: real-safe, built-ins allowed. -/
def rulesRealSafeBuiltins (rules : List SWRLRule) : Bool := rules.all (SWRLRule.realSafeWith true)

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
  simp only [SWRLRule.realSafe, SWRLRule.realSafeWith, Bool.and_eq_true, List.all_eq_true,
    List.mem_append]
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
    simp only [SWRLAtom.realSafe, SWRLAtom.realSafeWith, bne_iff_ne, ne_eq] at ha
    simp only [atomHolds, evalIArg_sim]; rw [evalDArg_sim S y hag]
    exact S.dp_fd ha _ _
  | sameIndividualAtom x y =>
    simp only [atomHolds, evalIArg_sim]; exact S.fo_eq_iff
  | differentIndividualsAtom x y =>
    simp only [atomHolds, evalIArg_sim]; exact not_congr S.fo_eq_iff
  | builtinAtom _ _ => simp [SWRLAtom.realSafe, SWRLAtom.realSafeWith] at ha

/-- The built-in side conditions for carrying rules from `i` to `j`: a built-in holding in `j`
    on data of `i` holds in `i`, and a binding built-in outputs data of `i`. -/
def BuiltinTransfer (S : DataSim i j) (bJ : BuiltinSemantics d₂) (bI : BuiltinSemantics d₁) :
    Prop :=
  (∀ b (xs : List i.Data), bJ j b (xs.map S.fd) → bI i b xs) ∧
  (∀ b, bindsOutput b = true → ∀ z (xs : List i.Data), bJ j b (z :: xs.map S.fd) →
    ∃ y, S.fd y = z)

private theorem exists_map_fd (S : DataSim i j) :
    ∀ {l : List j.Data}, (∀ x ∈ l, ∃ y, S.fd y = x) → ∃ ys : List i.Data, l = ys.map S.fd
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, rfl⟩ := exists_map_fd S fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, rfl⟩

private theorem boundStep_image (S : DataSim i j) (bJ : BuiltinSemantics d₂) {builtins : Bool}
    (hout : builtins = true → ∀ b, bindsOutput b = true → ∀ z (xs : List i.Data),
      bJ j b (z :: xs.map S.fd) → ∃ y, S.fd y = z)
    {r : SWRLRule} {σI : IRI → i.Object} {σDj : IRI → j.Data}
    (hb : ∀ a ∈ r.body, atomHolds bJ j (fun v => S.fo (σI v)) σDj a) {B : List IRI}
    (hB : ∀ v ∈ B, ∃ y, S.fd y = σDj v) :
    ∀ v ∈ r.boundStep builtins B, ∃ y, S.fd y = σDj v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hB v hv
  obtain ⟨a, ham, hva⟩ := List.mem_flatMap.mp hv
  have hh := hb a ham
  cases a
  case dataPropertyAtom p x y =>
    cases y with
    | lit _ => simp [SWRLAtom.bindsWith] at hva
    | var w =>
      simp only [SWRLAtom.bindsWith] at hva
      split at hva
      · rename_i hp
        obtain rfl := List.mem_singleton.mp hva
        simp only [atomHolds, evalIArg_sim, evalDArg] at hh
        obtain ⟨y, hy, _⟩ := (S.dprops p (by simpa using hp) _ _).mp hh
        exact ⟨y, hy⟩
      · cases hva
  case builtinAtom b args =>
    cases args with
    | nil => simp [SWRLAtom.bindsWith] at hva
    | cons a0 args =>
      cases a0 with
      | lit _ => simp [SWRLAtom.bindsWith] at hva
      | var w =>
        simp only [SWRLAtom.bindsWith] at hva
        split at hva
        · rename_i hc
          obtain rfl := List.mem_singleton.mp hva
          simp only [Bool.and_eq_true, List.all_eq_true] at hc
          obtain ⟨⟨hbi, hbo⟩, hargs⟩ := hc
          have himg : ∀ x ∈ args.map (evalDArg j σDj), ∃ y, S.fd y = x := by
            intro x hx
            obtain ⟨arg, harg, rfl⟩ := List.mem_map.mp hx
            cases arg with
            | var u =>
              have hu := hargs _ harg
              simp only [DArg.boundIn, List.contains_iff_mem] at hu
              exact hB u hu
            | lit l => exact ⟨i.literalValue l, (S.lit l).symm⟩
          obtain ⟨ys, hys⟩ := exists_map_fd S himg
          simp only [atomHolds, List.map_cons, evalDArg] at hh
          rw [hys] at hh
          exact hout hbi b hbo _ ys hh
        · cases hva
  all_goals simp [SWRLAtom.bindsWith] at hva

private theorem boundData_image (S : DataSim i j) (bJ : BuiltinSemantics d₂) {builtins : Bool}
    (hout : builtins = true → ∀ b, bindsOutput b = true → ∀ z (xs : List i.Data),
      bJ j b (z :: xs.map S.fd) → ∃ y, S.fd y = z)
    {r : SWRLRule} {σI : IRI → i.Object} {σDj : IRI → j.Data}
    (hb : ∀ a ∈ r.body, atomHolds bJ j (fun v => S.fo (σI v)) σDj a) :
    ∀ v ∈ r.boundData builtins, ∃ y, S.fd y = σDj v := by
  unfold SWRLRule.boundData
  generalize r.body.length + 1 = n
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => exact boundStep_image S bJ hout hb ih

/-- **Rules carry over from `i` to `j`.** -/
theorem satisfiesDLSafeRule_transfer (S : DataSim i j) (bJ : BuiltinSemantics d₂)
    (bI : BuiltinSemantics d₁) {builtins : Bool} (hB : builtins = true → BuiltinTransfer S bJ bI)
    (namedInds : List IRI) (r : SWRLRule) (hr : r.realSafeWith builtins = true) :
    satisfiesDLSafeRule bI namedInds i r → satisfiesDLSafeRule bJ namedInds j r := by
  simp only [SWRLRule.realSafeWith, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨hbody, hhead⟩, hsafe⟩ := hr
  intro hi σI σDj hv hb a ha
  obtain ⟨σI', rfl⟩ : ∃ σI' : IRI → i.Object, (fun v => S.fo (σI' v)) = σI :=
    ⟨fun v => S.go (σI v), funext fun v => S.fo_go _⟩
  obtain ⟨y0⟩ := i.dataNonempty
  classical
  have himg := boundData_image S bJ (fun h => (hB h).2) hb
  let σDi : IRI → i.Data := fun v => if h : ∃ y, S.fd y = σDj v then h.choose else y0
  have hag : ∀ a ∈ r.body ++ r.head, ∀ v ∈ a.dVars, σDj v = S.fd (σDi v) := by
    intro a ham v hv
    have hex := himg v (List.contains_iff_mem.mp (hsafe a ham v hv))
    show σDj v = S.fd (if h : ∃ y, S.fd y = σDj v then h.choose else y0)
    rw [dite_eq_left hex]
    exact hex.choose_spec.symm
  have hv' : ∀ v ∈ r.iVars, ∃ a ∈ namedInds, σI' v = i.individuals (.named a) := by
    intro v hvm
    obtain ⟨a, ham, he⟩ := hv v hvm
    rw [S.inds] at he
    exact ⟨a, ham, S.fo_inj he⟩
  have hb' : ∀ a ∈ r.body, atomHolds bI i σI' σDi a := by
    intro a ham
    have hag' := hag a (List.mem_append_left _ ham)
    cases a
    case builtinAtom b args =>
      have hbi : builtins = true := by simpa [SWRLAtom.realSafeWith] using hbody _ ham
      have hh := hb _ ham
      simp only [atomHolds] at hh ⊢
      have hargs : args.map (evalDArg j σDj) = (args.map (evalDArg i σDi)).map S.fd := by
        rw [List.map_map]
        apply List.map_congr_left
        intro arg harg
        exact evalDArg_sim S arg fun v hv => hag' v (by
          simp only [SWRLAtom.dVars, List.mem_eraseDups, List.mem_flatMap]
          exact ⟨arg, harg, hv⟩)
      rw [hargs] at hh
      exact (hB hbi).1 b _ hh
    all_goals
      exact (atomHolds_sim S bJ bI σI' _ (by simpa [SWRLAtom.realSafeWith] using hbody _ ham)
        hag').mp (hb _ ham)
  exact (atomHolds_sim S bJ bI σI' a (hhead a ha) (hag a (List.mem_append_right _ ha))).mpr
    (hi _ _ hv' hb' a ha)

theorem modelsWithRules_transfer (S : DataSim i j) (bJ : BuiltinSemantics d₂)
    (bI : BuiltinSemantics d₁) (namedInds : List IRI) {o : Ontology} {rules : List SWRLRule}
    {builtins : Bool}
    (hB : builtins = true → ∀ assign, BuiltinTransfer (S.withAnonymous assign) bJ bI)
    (ho : o.realFree = true) (hr : rules.all (SWRLRule.realSafeWith builtins) = true) :
    modelsWithRules bI namedInds i o rules → modelsWithRules bJ namedInds j o rules := by
  rintro ⟨assign, hs, hrules⟩
  let S' := S.withAnonymous assign
  exact ⟨_, (S'.satisfies_iff ho).mpr hs, fun r hrm =>
    satisfiesDLSafeRule_transfer S' bJ bI (fun h => hB h assign) namedInds r
      (List.all_eq_true.mp hr r hrm) (hrules r hrm)⟩

end Sim

/-! ## The bridges -/

private theorem noBuiltins {d₁ d₂ : DatatypeMap} {i : Interpretation d₁} {j : Interpretation d₂}
    (S : DataSim i j) (bJ : BuiltinSemantics d₂) (bI : BuiltinSemantics d₁) :
    false = true → ∀ assign, BuiltinTransfer (S.withAnonymous assign) bJ bI :=
  fun h => absurd h (by decide)

/-- With a real-free ontology and real-safe rules without built-ins, a `datatypeMap`
    consistency verdict is the verdict under the official OWL 2 datatype map, for any built-in
    semantics. -/
theorem satisfiableWithRules_real_iff (bI : BuiltinSemantics datatypeMap)
    (bR : BuiltinSemantics realDatatypeMap) (namedInds : List IRI) {o : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealSafe rules = true) :
    SatisfiableWithRules datatypeMap bI namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap bR namedInds o rules :=
  ⟨fun ⟨i, hi⟩ => ⟨i.toReal,
      modelsWithRules_transfer i.toRealSim bR bI namedInds (noBuiltins _ _ _) ho hr hi⟩,
   fun ⟨j, hj⟩ => ⟨j.ofReal,
      modelsWithRules_transfer j.ofRealSim bI bR namedInds (noBuiltins _ _ _) ho hr hj⟩⟩

/-- The same for entailment of a real-free query. -/
theorem entailsWithRules_real_iff (bI : BuiltinSemantics datatypeMap)
    (bR : BuiltinSemantics realDatatypeMap) (namedInds : List IRI) {o q : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealSafe rules = true)
    (hq : q.realFree = true) :
    EntailsWithRules datatypeMap bI namedInds o rules q ↔
      EntailsWithRules realDatatypeMap bR namedInds o rules q := by
  constructor
  · intro h j hj
    have hi := modelsWithRules_transfer j.ofRealSim bI bR namedInds (noBuiltins _ _ _) ho hr hj
    exact (j.ofRealSim.models_iff hq).mp (h _ hi)
  · intro h i hi
    have hj := modelsWithRules_transfer i.toRealSim bR bI namedInds (noBuiltins _ _ _) ho hr hi
    exact (i.toRealSim.models_iff hq).mp (h _ hj)

private theorem bindsOutput_cases {b : IRI} (h : bindsOutput b = true) :
    isFunctionalBuiltin b = true ∨ b = swrlb "equal" := by
  simp only [bindsOutput, Bool.or_eq_true, beq_iff_eq] at h
  exact h

private theorem toReal_builtins (i : Interpretation datatypeMap) (assign) :
    BuiltinTransfer (i.toRealSim.withAnonymous assign) realBuiltinSem stdBuiltinSem := by
  have hinj : ∀ x y : i.Data, (Sum.inl x : i.Data ⊕ IrrationalCut) = Sum.inl y → x = y :=
    fun _ _ h => Sum.inl.inj h
  have hcut : ∀ (c : IrrationalCut) (y : i.Data),
      (i.toReal.withAnonymous fun d k => i.toRealSim.fo (assign d k)).embedValue (.inr c) ≠
        Sum.inl y := fun c y h =>
    nomatch (show (Sum.inr c : i.Data ⊕ IrrationalCut) = Sum.inl y from h)
  exact ⟨fun b xs h => realBuiltinSem_pull (i := i.withAnonymous assign)
      (j := i.toReal.withAnonymous fun d k => i.toRealSim.fo (assign d k)) Sum.inl hinj
      (fun _ => rfl) hcut b xs h,
    fun b hb z xs h => realBuiltinSem_output (i := i.withAnonymous assign)
      (j := i.toReal.withAnonymous fun d k => i.toRealSim.fo (assign d k)) Sum.inl hinj
      (fun _ => rfl) hcut (bindsOutput_cases hb) z xs h⟩

private theorem ofReal_builtins (j : Interpretation realDatatypeMap) (assign) :
    BuiltinTransfer (j.ofRealSim.withAnonymous assign) stdBuiltinSem realBuiltinSem := by
  have hinj : ∀ x y : j.Data, (Sum.inl x : j.Data ⊕ Value) = Sum.inl y → x = y :=
    fun _ _ h => Sum.inl.inj h
  have hemb : ∀ v : Value, v.proper →
      (j.ofReal.withAnonymous fun d k => j.ofRealSim.fo (assign d k)).embedValue v =
        Sum.inl ((j.withAnonymous assign).embedValue (.inl v)) :=
    fun _ hv => j.ofReal_embedValue_of_proper hv
  have hbad : ∀ (v : Value) (y : j.Data), ¬ v.proper →
      (j.ofReal.withAnonymous fun d k => j.ofRealSim.fo (assign d k)).embedValue v ≠ Sum.inl y :=
    fun _ _ hv h => by
      have h' : j.ofReal.embedValue _ = _ := h
      rw [j.ofReal_embedValue_of_not_proper hv] at h'
      nomatch h'
  exact ⟨fun b xs h => stdBuiltinSem_pull (j := j.withAnonymous assign)
      (k := j.ofReal.withAnonymous fun d k => j.ofRealSim.fo (assign d k)) Sum.inl hinj
      Value.proper (fun _ h => h) hemb hbad b xs h,
    fun b hb z xs h => stdBuiltinSem_output (j := j.withAnonymous assign)
      (k := j.ofReal.withAnonymous fun d k => j.ofRealSim.fo (assign d k)) Sum.inl hinj
      Value.proper (fun _ h => h) hemb (bindsOutput_cases hb) z xs h⟩

/-- **Rules with built-ins under the official semantics.** With a real-free ontology and
    real-safe rules (built-ins allowed), consistency under `datatypeMap` with the standard
    built-ins is consistency under `realDatatypeMap` with `realBuiltinSem`. -/
theorem satisfiableWithRules_real_iff_builtins (namedInds : List IRI) {o : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true) :
    SatisfiableWithRules datatypeMap stdBuiltinSem namedInds o rules ↔
      SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules :=
  ⟨fun ⟨i, hi⟩ => ⟨i.toReal, modelsWithRules_transfer i.toRealSim realBuiltinSem stdBuiltinSem
      namedInds (fun _ => toReal_builtins i) ho hr hi⟩,
   fun ⟨j, hj⟩ => ⟨j.ofReal, modelsWithRules_transfer j.ofRealSim stdBuiltinSem realBuiltinSem
      namedInds (fun _ => ofReal_builtins j) ho hr hj⟩⟩

/-- The same for entailment of a real-free query. -/
theorem entailsWithRules_real_iff_builtins (namedInds : List IRI) {o q : Ontology}
    {rules : List SWRLRule} (ho : o.realFree = true) (hr : rulesRealSafeBuiltins rules = true)
    (hq : q.realFree = true) :
    EntailsWithRules datatypeMap stdBuiltinSem namedInds o rules q ↔
      EntailsWithRules realDatatypeMap realBuiltinSem namedInds o rules q := by
  constructor
  · intro h j hj
    have hi := modelsWithRules_transfer j.ofRealSim stdBuiltinSem realBuiltinSem namedInds
      (fun _ => ofReal_builtins j) ho hr hj
    exact (j.ofRealSim.models_iff hq).mp (h _ hi)
  · intro h i hi
    have hj := modelsWithRules_transfer i.toRealSim realBuiltinSem stdBuiltinSem namedInds
      (fun _ => toReal_builtins i) ho hr hi
    exact (i.toRealSim.models_iff hq).mp (h _ hj)

end Sabrina.OWL2.SWRL
