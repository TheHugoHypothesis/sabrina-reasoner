import Sabrina.Services.Explain.FreeDatatypes
import Proofs.Services.Rules.SWRLReduction.RuledForm
import Proofs.Services.Explain.FreeDataDecision

/-! Proofs about `Sabrina.Services.Explain.FreeDatatypes`. -/

set_option autoImplicit false

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.RealTransferFull (axDatatypes ceDatatypes drDatatypes axiomsLiterals axiomsEndpoints)

theorem filter_mem_parts {α : Type} (p : α → Bool) : ∀ l : List α, l.filter p ∈ parts l
  | [] => List.mem_singleton_self _
  | a :: l => by
    have ih := filter_mem_parts p l
    cases h : p a with
    | true =>
      rw [List.filter_cons_of_pos h]
      exact List.mem_append_right _ (List.mem_map_of_mem ih)
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])]
      exact List.mem_append_left _ ih

theorem caseRange_holds {dm : DatatypeMap} (i : Interpretation dm) (L S : List Literal)
    (rest : DataRange) (y : i.Data) :
    dataHolds i y (caseRange L S rest) ↔
      (∃ l ∈ S, y = i.literalValue l) ∨ dataHolds i y rest ∧ ¬ ∃ l ∈ L, y = i.literalValue l := by
  unfold caseRange
  cases L <;> cases S <;> simp [dataHolds, eq_comm]

section Spec

variable {N : List IRI} {rules : List SWRLRule}

theorem sat_of_addDef {o : Ontology} {t : IRI} {d : DataRange} (h : SatR N rules (addDef o t d)) :
    SatR N rules o := by
  obtain ⟨i, assign, hs, hr⟩ := h
  exact ⟨i, assign, fun ax hax => hs ax (List.mem_append_left _ hax), hr⟩

/-- **A model puts some of the literals `L` in the datatype `t`**, and a fresh datatype can name what
    `t` contains besides. -/
theorem exists_case {o : Ontology} {t t' : IRI} (L : List Literal)
    (hf : freshFor t' t o rules = true) (h : SatR N rules o) :
    ∃ S ∈ parts L, SatR N rules (addDef o t (caseRange L S (.datatype t'))) := by
  classical
  simp only [freshFor, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true]
    at hf
  obtain ⟨⟨⟨⟨hne, hnl⟩, hns⟩, hax⟩, hrl⟩ := hf
  obtain ⟨i0, assign, hs, hr⟩ := h
  let i := i0.withAnonymous assign
  have hs : satisfies i o := hs
  let defs : DatatypeDefs := [(t', .datatype t)]
  have hlook : ∀ d, d ≠ t' → defs.lookup d = none := by
    intro d hd; simp [defs, List.lookup, beq_false_of_ne hd]
  have hlit := hlook literalDatatype (fun h => hnl h.symm)
  have hbi : ∀ d, realDatatypeMap.builtin d → defs.lookup d = none := by
    intro d hd
    refine hlook d fun he => ?_
    subst he
    rw [show supportedDatatype d = true from hd] at hns
    cases hns
  let j := withExpandedDefs i defs hlit hbi
  have hjt : ∀ y, j.datatypes t y ↔ i.datatypes t y := by
    intro y
    show (match defs.lookup t with | some b => _ | none => _) ↔ _
    rw [hlook t (Ne.symm hne)]
  have hjt' : ∀ y, j.datatypes t' y ↔ i.datatypes t y := by
    intro y
    show (match defs.lookup t' with | some b => _ | none => _) ↔ _
    rw [show defs.lookup t' = some (.datatype t) by simp [defs, List.lookup]]
    show dataHolds i y (expandRange defs defs.length (.datatype t)) ↔ _
    rw [expandRange_none defs _ (hlook t (Ne.symm hne))]
    exact Iff.rfl
  let S := L.filter fun l => decide (i.datatypes t (i.literalValue l))
  refine ⟨S, filter_mem_parts _ L, j, modelsWithRules_of_holds (fun ax ha => ?_) fun r hrm => ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · have hk := hax ax ha
      have hi := hs ax ha
      split at hk
      · rename_i d b _
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
        obtain ⟨hd, hb⟩ := hk
        unfold unfoldDataRange at hb
        split at hb
        · cases hb
        rename_i hno
        have hb := Option.some.inj hb
        intro y
        have h1 : j.datatypes d y ↔ i.datatypes d y := by
          show (match defs.lookup d with | some b => _ | none => _) ↔ _
          rw [hlook d hd]
        have h2 := withExpandedDefs_dataHolds i hlit hbi b y (Bool.not_eq_true _ ▸ hno)
        rw [hb] at h2
        exact h1.trans ((hi y).trans h2.symm)
      · exact (unfoldAxiom_bwd_iff i hlit hbi (beq_iff_eq.mp hk)).mpr hi
    · rw [List.mem_singleton.mp ha]
      intro y
      rw [caseRange_holds, hjt]
      show _ ↔ _ ∨ j.datatypes t' y ∧ _
      rw [hjt']
      constructor
      · intro hy
        by_cases hl : ∃ l ∈ L, y = i.literalValue l
        · obtain ⟨l, hl, rfl⟩ := hl
          exact .inl ⟨l, List.mem_filter.mpr ⟨hl, by simpa using hy⟩, rfl⟩
        · exact .inr ⟨hy, hl⟩
      · rintro (⟨l, hl, he⟩ | ⟨hy, -⟩)
        · have := (List.mem_filter.mp hl).2
          rw [show y = i.literalValue l from he]
          simpa using this
        · exact hy
  · exact unfoldRule_bwd realBuiltinSem i hlit hbi
      (fun b xs => realBuiltinSem_datatypes_irrel i _ _ _ b xs) (beq_iff_eq.mp (hrl r hrm)) (hr r hrm)

end Spec

section Weak

variable {dm : DatatypeMap} (i : Interpretation dm) (us : List IRI)

theorem weakRange_spec : ∀ (d : DataRange) (y : i.Data),
    (dataHolds i y d → dataHolds i y (weakRange us true d)) ∧
      (dataHolds i y (weakRange us false d) → dataHolds i y d) := by
  have hall : ∀ y, dataHolds i y allValues := i.literalDatatypeExt
  intro d
  induction d with
  | datatype t =>
    intro y
    simp only [weakRange]
    split
    · exact ⟨fun _ => hall y, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
    · exact ⟨id, id⟩
  | restriction t fs =>
    intro y
    simp only [weakRange]
    split
    · exact ⟨fun _ => hall y, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
    · exact ⟨id, id⟩
  | complement d ih => exact fun y => ⟨fun h hw => h ((ih y).2 hw), fun h hd => h ((ih y).1 hd)⟩
  | intersection a b iha ihb =>
    exact fun y => ⟨fun h => ⟨(iha y).1 h.1, (ihb y).1 h.2⟩, fun h => ⟨(iha y).2 h.1, (ihb y).2 h.2⟩⟩
  | union a b iha ihb =>
    exact fun y => ⟨Or.imp (iha y).1 (ihb y).1, Or.imp (iha y).2 (ihb y).2⟩
  | oneOf ls => exact fun _ => ⟨id, id⟩

theorem atLeast_mono {α : Type} {n : Nat} {p q : α → Prop} (h : ∀ x, p x → q x) :
    AtLeast n p → AtLeast n q :=
  fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun x hx => h x (hp x hx)⟩

theorem weakClass_spec : ∀ (c : ClassExpr) (x : i.Object),
    (classHolds i x c → classHolds i x (weakClass us true c)) ∧
      (classHolds i x (weakClass us false c) → classHolds i x c) := by
  intro c
  induction c with
  | complement c ih => exact fun x => ⟨fun h hw => h ((ih x).2 hw), fun h hc => h ((ih x).1 hc)⟩
  | intersection a b iha ihb =>
    exact fun x => ⟨fun h => ⟨(iha x).1 h.1, (ihb x).1 h.2⟩, fun h => ⟨(iha x).2 h.1, (ihb x).2 h.2⟩⟩
  | union a b iha ihb =>
    exact fun x => ⟨Or.imp (iha x).1 (ihb x).1, Or.imp (iha x).2 (ihb x).2⟩
  | objectSome r c ih =>
    exact fun x => ⟨fun ⟨y, h, hc⟩ => ⟨y, h, (ih y).1 hc⟩, fun ⟨y, h, hc⟩ => ⟨y, h, (ih y).2 hc⟩⟩
  | objectAll r c ih =>
    exact fun x => ⟨fun h y hr => (ih y).1 (h y hr), fun h y hr => (ih y).2 (h y hr)⟩
  | objectMin n r c ih =>
    exact fun x => ⟨atLeast_mono fun y h => ⟨h.1, (ih y).1 h.2⟩,
      atLeast_mono fun y h => ⟨h.1, (ih y).2 h.2⟩⟩
  | objectMax n r c ih =>
    exact fun x => ⟨mt (atLeast_mono fun y h => ⟨h.1, (ih y).2 h.2⟩),
      mt (atLeast_mono fun y h => ⟨h.1, (ih y).1 h.2⟩)⟩
  | objectExact n r c ih =>
    exact fun x =>
      ⟨fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (ih y).1 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (ih y).2 h.2⟩) h.2⟩,
       fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (ih y).2 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (ih y).1 h.2⟩) h.2⟩⟩
  | dataSome p d =>
    exact fun x => ⟨fun ⟨y, h, hd⟩ => ⟨y, h, (weakRange_spec i us d y).1 hd⟩,
      fun ⟨y, h, hd⟩ => ⟨y, h, (weakRange_spec i us d y).2 hd⟩⟩
  | dataAll p d =>
    exact fun x => ⟨fun h y hr => (weakRange_spec i us d y).1 (h y hr),
      fun h y hr => (weakRange_spec i us d y).2 (h y hr)⟩
  | dataMin n p d =>
    exact fun x => ⟨atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩,
      atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩⟩
  | dataMax n p d =>
    exact fun x => ⟨mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩),
      mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩)⟩
  | dataExact n p d =>
    exact fun x =>
      ⟨fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩) h.2⟩,
       fun h => ⟨atLeast_mono (fun y h => ⟨h.1, (weakRange_spec i us d y).2 h.2⟩) h.1,
        mt (atLeast_mono fun y h => ⟨h.1, (weakRange_spec i us d y).1 h.2⟩) h.2⟩⟩
  | _ => exact fun _ => ⟨id, id⟩

theorem weakAxiom_holds {ax : Axiom} (h : axiomHolds i ax) :
    ∀ a ∈ weakAxiom us ax, axiomHolds i a := by
  have up := fun c x => (weakClass_spec i us c x).1
  have low := fun c x => (weakClass_spec i us c x).2
  have disj : ∀ {cs : List ClassExpr},
      cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) →
      axiomHolds i (.disjointClasses (cs.map (weakClass us false))) := fun h =>
    List.pairwise_map.mpr (h.imp fun {a b} hab x hx => hab x ⟨low a x hx.1, low b x hx.2⟩)
  intro a ha
  unfold weakAxiom at ha
  split at ha
  · rw [List.mem_singleton.mp ha]; exact h
  cases ax with
  | subClassOf c d =>
    rw [List.mem_singleton.mp ha]
    exact fun x hx => up d x (h x (low c x hx))
  | equivalentClasses cs =>
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    exact fun x hx => up d x ((h c hc d hd x).mp (low c x hx))
  | disjointClasses cs => rw [List.mem_singleton.mp ha]; exact disj h
  | disjointUnion u cs =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact disj h.2
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      exact fun x hx => (h.1 x).mpr ⟨c, hc, low c x hx⟩
  | objectPropertyDomain r c =>
    rw [List.mem_singleton.mp ha]; exact fun x y hr => up c x (h x y hr)
  | objectPropertyRange r c =>
    rw [List.mem_singleton.mp ha]; exact fun x y hr => up c y (h x y hr)
  | dataPropertyDomain p c =>
    rw [List.mem_singleton.mp ha]; exact fun x y hr => up c x (h x y hr)
  | dataPropertyRange p d =>
    rw [List.mem_singleton.mp ha]
    exact fun x y hr => (weakRange_spec i us d y).1 (h x y hr)
  | hasKey c rs ds =>
    rw [List.mem_singleton.mp ha]
    exact fun x y hx hy => h x y (low c x hx) (low c y hy)
  | classAssertion c a => rw [List.mem_singleton.mp ha]; exact up c _ h
  | _ => cases ha

end Weak

theorem rangeAsClass_iff {dm : DatatypeMap} (i : Interpretation dm) (us : List IRI) (ax : Axiom) :
    axiomHolds i (rangeAsClass us ax) ↔ axiomHolds i ax := by
  cases ax with
  | dataPropertyRange p d =>
    simp only [rangeAsClass]
    split
    case isFalse => exact Iff.rfl
    exact ⟨fun h x y hxy => h x (i.thingExt x) y hxy, fun h x _ y hxy => h x y hxy⟩
  | _ => exact Iff.rfl

theorem functionalAxioms_hold {dm : DatatypeMap} {i : Interpretation dm} {o : Ontology}
    (h : satisfies i o) : satisfies i (functionalAxioms o) := by
  intro ax hax
  obtain ⟨a, ha, hax⟩ := List.mem_flatMap.mp hax
  have hs := h a ha
  split at hax
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hax
    rintro x ⟨y, hxy, hy⟩ z hxz
    rw [hs x z y hxz hxy]
    exact hy
  · cases hax

theorem sat_tableauForm {N : List IRI} {rules : List SWRLRule} {o : Ontology} :
    SatR N rules (tableauForm o) ↔ SatR N rules o := by
  refine exists_congr fun i => exists_congr fun assign => and_congr ⟨fun h ax hax => ?_, fun h ax hax => ?_⟩ Iff.rfl
  · exact (rangeAsClass_iff _ _ ax).mp (h _ (List.mem_append_left _ (List.mem_map_of_mem hax)))
  · rcases List.mem_append.mp hax with hax | hax
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hax
      exact (rangeAsClass_iff _ _ a).mpr (h a ha)
    · exact functionalAxioms_hold h ax hax

theorem sat_weakForm {N : List IRI} {rules : List SWRLRule} {o w : Ontology}
    (h : weakForm rules o = some w) (hs : SatR N rules o) : SatR N rules w := by
  obtain ⟨⟨o', rules'⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i hr
    cases h
    rw [beq_iff_eq.mp hr] at hu
    obtain ⟨i, assign, ho, hrl⟩ := (unfoldRuled_sat_iff hu).mp hs
    refine ⟨i, assign, fun ax hax => ?_, hrl⟩
    obtain ⟨a, ha, hax⟩ := List.mem_flatMap.mp hax
    exact weakAxiom_holds _ _ (ho a ha) ax hax
  · cases h

theorem weakRefutes_sound {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {o : Ontology}
    (h : weakRefutes solve rules o = true) : false = true ↔ SatR N rules o := by
  unfold weakRefutes at h
  split at h
  · rename_i w hw
    exact ⟨fun h => (by cases h), fun hs =>
      (hsolve _ _ (beq_iff_eq.mp h)).mpr (sat_weakForm hw hs)⟩
  · cases h

theorem solveWeak_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) (o : Ontology) (b : Bool)
    (h : solveWeak solve rules o = some b) : b = true ↔ SatR N rules o := by
  unfold solveWeak at h
  split at h
  · rename_i hb; cases h; exact hsolve _ _ hb
  · split at h
    · rename_i hw; cases h; exact weakRefutes_sound hsolve hw
    · cases h

theorem solveForms_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) (o : Ontology) (b : Bool)
    (h : solveForms solve rules o = some b) : b = true ↔ SatR N rules o := by
  unfold solveForms at h
  split at h
  · rename_i hb; cases h; exact solveWeak_exact hsolve _ _ hb
  · exact (hsolve _ _ h).trans sat_tableauForm

theorem solveFree_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {L : List Literal}
    {half : DataRange} : ∀ (ts : List IRI) {o : Ontology} {b : Bool},
      solveFree solve rules L half ts o = some b → (b = true ↔ SatR N rules o)
  | [], _, _, h => hsolve _ _ h
  | t :: ts, o, b, h => by
    unfold solveFree at h
    split at h
    · rename_i hany
      cases h
      obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hany
      exact ⟨fun _ => sat_of_addDef ((solveFree_exact hsolve ts (beq_iff_eq.mp hd)).mp rfl),
        fun _ => rfl⟩
    · split at h
      · rename_i hall
        cases h
        obtain ⟨hf, hall⟩ := Bool.and_eq_true_iff.mp hall
        refine ⟨fun h => (by cases h), fun hs => ?_⟩
        obtain ⟨S, hS, hc⟩ := exists_case L hf hs
        have := beq_iff_eq.mp (List.all_eq_true.mp hall S hS)
        exact (solveFree_exact hsolve ts this).mpr hc
      · cases h

theorem sat_of_addDefs {rules : List SWRLRule} {N : List IRI} {d : IRI → DataRange} :
    ∀ (ts : List IRI) {o : Ontology}, SatR N rules (addDefs o ts d) → SatR N rules o
  | [], _, h => h
  | _ :: ts, _, h => sat_of_addDef (sat_of_addDefs ts h)

theorem freeCases_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {L : List Literal}
    {half : DataRange} {ts : List IRI} {o : Ontology} {b : Bool}
    (h : freeSolve.freeCases solve rules L half ts o = some b) : b = true ↔ SatR N rules o := by
  unfold freeSolve.freeCases at h
  split at h
  · split at h
    · rename_i hb
      cases h
      exact solveFree_exact (solveWeak_exact hsolve) _ hb
    · split at h
      · rename_i hb
        cases h
        exact (hsolve _ _ hb).trans sat_tableauForm
      · exact solveFree_exact (solveForms_exact hsolve) _ h
  · exact (hsolve _ _ h).trans sat_tableauForm

/-- **`freeSolve` is exact where the check it extends is.** -/
theorem freeSolve_exact {solve : Ontology → Option Bool} {rules : List SWRLRule} {N : List IRI}
    (hsolve : ∀ o b, solve o = some b → (b = true ↔ SatR N rules o)) {o : Ontology} {b : Bool}
    (h : freeSolve solve rules o = some b) : b = true ↔ SatR N rules o := by
  unfold freeSolve at h
  dsimp only at h
  split at h
  · exact hsolve _ _ h
  split at h
  · rename_i hw
    cases h
    exact weakRefutes_sound hsolve hw
  split at h
  · rename_i hany
    cases h
    obtain ⟨d, -, hd⟩ := List.any_eq_true.mp hany
    exact ⟨fun _ => sat_of_addDefs _ ((hsolve _ _ (beq_iff_eq.mp hd)).mp rfl), fun _ => rfl⟩
  · split at h
    · rename_i hb
      cases h
      exact hsolve _ _ hb
    · split at h
      · rename_i hrules
        split at h
        · rename_i hdec
          cases h
          rw [List.isEmpty_iff.mp hrules, SatR, SWRL.satisfiableWithRules_nil_iff]
          exact FreeDataDecision.decideWithFreeDatatypes_iff hdec
        · exact freeCases_exact hsolve h
      · exact freeCases_exact hsolve h

end Sabrina.OWL2.Justification
