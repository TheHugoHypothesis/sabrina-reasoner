import Sabrina.Semantics.Rules.DataRelabel
import Proofs.Semantics.Rules.SWRLBuiltins
import Proofs.Semantics.OWL2.RealTransfer

/-! Proofs about `Sabrina.Semantics.Rules.DataRelabel`. -/

namespace Sabrina.OWL2

open Sabrina.OWL2.SWRL

variable {d : DatatypeMap}

/-- `realBuiltinSem` does not read data properties. -/
theorem realBuiltinSem_relabel (j : Interpretation Datatypes.realDatatypeMap) (π : j.Data → j.Data)
    (b : IRI) (xs : List j.Data) :
    realBuiltinSem (j.relabelData π) b xs ↔ realBuiltinSem j b xs :=
  realBuiltinSem_dataProps_irrel j _ _ _ b xs

private theorem map_evalDArg_relabel {d : DatatypeMap} (i : Interpretation d)
    (π : i.Data → i.Data) (σ : IRI → i.Data) :
    ∀ (args : List DArg), (∀ t ∈ args.flatMap DArg.dataAtoms, DataInvariant i π t) →
      args.map (evalDArg i fun v => π (σ v)) = (args.map (evalDArg i σ)).map π
  | [], _ => rfl
  | a :: args, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨evalDArg_relabel i π a fun t ht => h t (List.mem_append_left _ ht),
      map_evalDArg_relabel i π σ args fun t ht => h t (List.mem_append_right _ ht)⟩

private theorem map_evalDArg_lits {d : DatatypeMap} (i : Interpretation d)
    (σ σ' : IRI → i.Data) :
    ∀ (args : List DArg), (args.all fun a => match a with | .lit _ => true | .var _ => false) →
      args.map (evalDArg i σ') = args.map (evalDArg i σ)
  | [], _ => rfl
  | .lit _ :: args, h => by
    simp only [List.all_cons, Bool.true_and] at h
    simp only [List.map_cons, map_evalDArg_lits i σ σ' args h]; rfl
  | .var _ :: _, h => by simp at h

private theorem realBuiltinSem_eq_map (i : Interpretation Datatypes.realDatatypeMap)
    (π : i.Data → i.Data) (hinj : ∀ {y z}, π y = π z → y = z) {b : IRI}
    (hb : b = swrlb "equal" ∨ b = swrlb "notEqual") (xs : List i.Data) :
    realBuiltinSem i b (xs.map π) ↔ realBuiltinSem i b xs := by
  have hne : (swrlb "notEqual" == swrlb "equal") = false := by decide
  rcases hb with rfl | rfl <;> rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;>
    simp [realBuiltinSem, hne] <;>
    first
    | exact ⟨hinj, fun h => h ▸ rfl⟩
    | exact not_congr ⟨hinj, fun h => h ▸ rfl⟩

/-- A relabel-safe built-in atom is kept by an involution that keeps its data ranges. -/
theorem builtinInvariant_of_safe (i : Interpretation Datatypes.realDatatypeMap)
    (π : i.Data → i.Data) (hπ : ∀ z, π (π z) = z) {b : IRI} {args : List DArg}
    (hs : builtinRelabelSafe b args = true)
    (hl : ∀ t ∈ args.flatMap DArg.dataAtoms, DataInvariant i π t)
    (hr : ∀ t ∈ (SWRLAtom.builtinAtom b args).builtinRanges, DataInvariant i π t) :
    BuiltinInvariant realBuiltinSem i π b args := by
  intro σ
  have hinj : ∀ {y z}, π y = π z → y = z := fun {y z} h => by rw [← hπ y, ← hπ z, h]
  simp only [builtinRelabelSafe, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · obtain ⟨⟨v, t⟩, he⟩ := Option.isSome_iff_exists.mp hs
    have ht := hr t (by simp [SWRLAtom.builtinRanges, he])
    have h1 := builtinToDataRange_real_iff i (fun _ => Classical.choice i.objectNonempty)
      (fun v => π (σ v)) he
    have h2 := builtinToDataRange_real_iff i (fun _ => Classical.choice i.objectNonempty) σ he
    exact h1.trans ((ht (σ v)).trans h2.symm)
  · rw [map_evalDArg_relabel i π σ args hl]; exact realBuiltinSem_eq_map i π hinj (.inl hs) _
  · rw [map_evalDArg_relabel i π σ args hl]; exact realBuiltinSem_eq_map i π hinj (.inr hs) _
  · rw [map_evalDArg_lits i σ _ args hs]

theorem swapData_invol {α : Type} (a b z : α) : swapData a b (swapData a b z) = z := by
  classical
  unfold swapData
  by_cases ha : z = a
  · subst ha; by_cases hb : b = z <;> simp [hb]
  · by_cases hb : z = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem swapData_left {α : Type} (a b : α) : swapData a b a = b := by
  classical simp [swapData]

theorem dataInvariant_swap {d : DatatypeMap} (i : Interpretation d) {a b : i.Data} {t : DataRange}
    (h : dataHolds i a t ↔ dataHolds i b t) : DataInvariant i (swapData a b) t := by
  classical
  intro z
  unfold swapData
  by_cases ha : z = a
  · subst ha; simp only [↓reduceIte]; exact h.symm
  · by_cases hb : z = b
    · subst hb; simp only [ha, ↓reduceIte]; exact h
    · simp only [ha, hb, ↓reduceIte]

/-- **Value swap.** In a model of `o` with relabel-safe rules, two data elements that agree on
    every data atom of `o` and the rules can trade places: the relabeled interpretation is again
    a model with the same anonymous individuals, and a property value `y` becomes the value `e`. -/
theorem modelsWithRules_swap (N : List IRI) {o : Ontology} {rules : List SWRLRule}
    (hsafe : ∀ r ∈ rules, r.relabelSafe = true)
    (i : Interpretation Datatypes.realDatatypeMap) (y e : i.Data)
    (hU : ∀ t ∈ relabelAtoms o rules, dataHolds i y t ↔ dataHolds i e t)
    (assign : String → String → i.Object)
    (hm : ModelsWithRulesAt realBuiltinSem N i assign o rules) :
    ModelsWithRulesAt realBuiltinSem N (i.relabelData (swapData y e)) assign o rules ∧
      ∀ p x, (i.relabelData (swapData y e)).dataProperties p x e ↔ i.dataProperties p x y := by
  have hinv : ∀ t ∈ relabelAtoms o rules, DataInvariant i (swapData y e) t :=
    fun t ht => dataInvariant_swap i (hU t ht)
  have hrA : ∀ r ∈ rules, ∀ t ∈ r.dataAtoms, DataInvariant i (swapData y e) t :=
    fun r hr t ht => hinv t (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨r, hr, List.mem_append_left _ ht⟩))
  refine ⟨modelsWithRulesAt_relabel realBuiltinSem i _ (swapData_invol y e) N
    (fun j π' b xs => realBuiltinSem_relabel j π' b xs)
    (fun t ht => hinv t (List.mem_append_left _ ht)) hrA assign ?_ hm, ?_⟩
  · intro r hr a ha b args he
    subst he
    have hs : builtinRelabelSafe b args = true := by
      have := List.all_eq_true.mp (hsafe r hr) _ ha
      simpa [SWRLAtom.relabelSafe] using this
    refine builtinInvariant_of_safe (i.withAnonymous assign) _ (swapData_invol y e) hs
      (fun t ht => ?_) (fun t ht => ?_)
    · exact (dataInvariant_withAnonymous i _ assign t).mpr
        (hrA r hr t (List.mem_flatMap.mpr ⟨_, ha, by simpa [SWRLAtom.dataAtoms] using ht⟩))
    · exact (dataInvariant_withAnonymous i _ assign t).mpr
        (hinv t (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨r, hr, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ha, ht⟩)⟩)))
  · intro p x
    show i.dataProperties p x (swapData y e e) ↔ _
    classical
    by_cases hye : e = y
    · subst hye; simp [swapData]
    · simp [swapData, hye]

end Sabrina.OWL2
