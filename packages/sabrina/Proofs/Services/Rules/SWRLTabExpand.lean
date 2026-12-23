import Sabrina.Services.Rules.SWRLTabExpand
import Proofs.Semantics.Rules.SWRLTab

/-! Proofs about `Sabrina.Services.Rules.SWRLTabExpand`. -/

namespace Sabrina.OWL2.SWRL.SWRLTab

open Sabrina.OWL2

/-! ### Correctness -/

theorem assignments_sound {cs : List IRI} :
    ∀ {vs : List IRI} {θl : List (IRI × IRI)}, θl ∈ assignments vs cs →
      ∀ v ∈ vs, toFun θl v ∈ cs
  | [], _, _, v, hv => by cases hv
  | w :: ws, θl, h, v, hv => by
    simp only [assignments, List.mem_flatMap, List.mem_map] at h
    obtain ⟨θ, hθ, c, hc, rfl⟩ := h
    by_cases hvw : v = w
    · subst hvw; simpa [toFun, List.lookup] using hc
    · have hv' : v ∈ ws := (List.mem_cons.mp hv).resolve_left hvw
      have hne : (v == w) = false := by simpa using hvw
      simpa [toFun, List.lookup, hne] using assignments_sound hθ v hv'

theorem assignments_complete {cs : List IRI} (θ : IRI → IRI) :
    ∀ {vs : List IRI}, (∀ v ∈ vs, θ v ∈ cs) →
      ∃ θl ∈ assignments vs cs, ∀ v ∈ vs, toFun θl v = θ v
  | [], _ => ⟨[], by simp [assignments], fun v hv => by cases hv⟩
  | w :: ws, h => by
    obtain ⟨θl, hθl, hag⟩ := assignments_complete θ (vs := ws)
      (fun v hv => h v (List.mem_cons_of_mem _ hv))
    refine ⟨(w, θ w) :: θl, ?_, ?_⟩
    · simp only [assignments, List.mem_flatMap, List.mem_map]
      exact ⟨θl, hθl, θ w, h w (List.mem_cons_self ..), rfl⟩
    · intro v hv
      by_cases hvw : v = w
      · subst hvw; simp [toFun, List.lookup]
      · have hne : (v == w) = false := by simpa using hvw
        simpa [toFun, List.lookup, hne] using hag v ((List.mem_cons.mp hv).resolve_left hvw)

theorem mem_classVars {r : SWRLRule} {a : SWRLAtom} {v : IRI}
    (ha : a ∈ r.body) (hv : v ∈ atomClassVars a) : v ∈ classVars r := by
  simp only [classVars, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨a, ha, hv⟩

theorem instAtom_congr {θ θ' : IRI → IRI} {a : SWRLAtom}
    (h : ∀ v ∈ atomClassVars a, θ v = θ' v) : instAtom θ a = instAtom θ' a := by
  cases a with
  | builtinAtom b args =>
    unfold instAtom
    by_cases hh : isHasClass b
    · simp only [hh, ↓reduceIte]
      split
      · rename_i e x
        have hx : x ∈ atomClassVars (.builtinAtom b [.var e, .var x]) := by
          by_cases hf : (isIsSubClassOf b || isIsOWLClass b) = true
          · simp [atomClassVars, hf, DArg.vars]
          · simp [atomClassVars, hf, hh]
        rw [h x hx]
      · rfl
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

theorem instantiate_congr {θ θ' : IRI → IRI} {r : SWRLRule}
    (h : ∀ v ∈ classVars r, θ v = θ' v) : instantiate θ r = instantiate θ' r := by
  simp only [instantiate]
  rw [filterMap_congr (fun a ha => instAtom_congr (fun v hv => h v (mem_classVars ha hv)))]

theorem filterHolds_congr {dm : DatatypeMap} {base : Ontology} {classes : List IRI}
    {θ θ' : IRI → IRI} {a : SWRLAtom}
    (h : ∀ v ∈ atomClassVars a, θ v = θ' v) :
    filterHolds dm base classes θ a ↔ filterHolds dm base classes θ' a := by
  cases a with
  | builtinAtom b args =>
    by_cases hs : isIsSubClassOf b
    · have hcv : atomClassVars (.builtinAtom b args) = args.flatMap DArg.vars := by
        simp [atomClassVars, hs]
      rw [hcv] at h
      simp only [filterHolds, hs, ↓reduceIte]
      split
      · rename_i x y
        rw [h x (by simp [DArg.vars]), h y (by simp [DArg.vars])]
      · exact Iff.rfl
    · by_cases ho : isIsOWLClass b
      · have hcv : atomClassVars (.builtinAtom b args) = args.flatMap DArg.vars := by
          simp [atomClassVars, ho]
        rw [hcv] at h
        simp only [filterHolds, hs, ho, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i x
          rw [h x (by simp [DArg.vars])]
        · exact Iff.rfl
      · simp only [filterHolds, hs, ho, Bool.false_eq_true, ↓reduceIte]
  | _ => exact Iff.rfl

theorem filterOK_iff {dm : DatatypeMap} {base : Ontology} {ctx : Context} {θ : IRI → IRI}
    {a : SWRLAtom} (hctx : ctx.Correct dm base)
    (hrange : ∀ v ∈ atomClassVars a, θ v ∈ ctx.classes) :
    filterOK ctx θ a = true ↔ filterHolds dm base ctx.classes θ a := by
  cases a with
  | builtinAtom b args =>
    by_cases hs : isIsSubClassOf b
    · have hcv : atomClassVars (.builtinAtom b args) = args.flatMap DArg.vars := by
        simp [atomClassVars, hs]
      rw [hcv] at hrange
      simp only [filterOK, filterHolds, hs, ↓reduceIte]
      split
      · rename_i x y
        exact hctx _ (hrange x (by simp [DArg.vars])) _ (hrange y (by simp [DArg.vars]))
      · simp
    · by_cases ho : isIsOWLClass b
      · simp only [filterOK, filterHolds, hs, ho, Bool.false_eq_true, ↓reduceIte]
        split
        · simp
        · simp
      · simp [filterOK, filterHolds, hs, ho]
  | _ => simp [filterOK, filterHolds]

/-- The expansion means exactly the stratified SWRLTab semantics of the rule. -/
theorem expandRule_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (namedInds : List IRI)
    {base : Ontology} {ctx : Context} (hctx : ctx.Correct dm base)
    (i : Interpretation dm) (r : SWRLRule) :
    (∀ r' ∈ expandRule ctx r, satisfiesDLSafeRule bSem namedInds i r') ↔
      satisfiesRule bSem namedInds base ctx.classes i r := by
  constructor
  · intro hall θ hrange hfil
    obtain ⟨θl, hθl, hag⟩ := assignments_complete θ hrange
    have hag' : ∀ v ∈ classVars r, toFun θl v = θ v := hag
    have hok : r.body.all (filterOK ctx (toFun θl)) = true := by
      rw [List.all_eq_true]
      intro a ha
      have hagA : ∀ v ∈ atomClassVars a, toFun θl v = θ v :=
        fun v hv => hag' v (mem_classVars ha hv)
      refine (filterOK_iff hctx (fun v hv => ?_)).mpr ((filterHolds_congr hagA).mpr (hfil a ha))
      exact assignments_sound hθl v (mem_classVars ha hv)
    have hmem : instantiate (toFun θl) r ∈ expandRule ctx r := by
      simp only [expandRule, List.mem_filterMap]
      exact ⟨θl, hθl, by simp [hok]⟩
    rw [← instantiate_congr hag']
    exact hall _ hmem
  · intro hsem r' hr'
    simp only [expandRule, List.mem_filterMap] at hr'
    obtain ⟨θl, hθl, hsome⟩ := hr'
    by_cases hok : r.body.all (filterOK ctx (toFun θl)) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      have hrange : ∀ v ∈ classVars r, toFun θl v ∈ ctx.classes :=
        fun v hv => assignments_sound hθl v hv
      refine hsem (toFun θl) hrange (fun a ha => ?_)
      exact (filterOK_iff hctx (fun v hv => hrange v (mem_classVars ha hv))).mp
        (List.all_eq_true.mp hok a ha)
    · simp [hok] at hsome

#print axioms expandRule_iff

end Sabrina.OWL2.SWRL.SWRLTab
