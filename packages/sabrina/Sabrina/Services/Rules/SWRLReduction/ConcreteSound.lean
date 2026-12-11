import Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR

/-!
# Concrete SWRL grounding: soundness

`groundConcreteRules` grounds rules with data variables and built-ins on candidate literals and
evaluates their built-ins with the concrete evaluator (`propagateBuiltinsAux`). Every axiom it
outputs holds in every model of the rules under the official semantics (`realDatatypeMap`,
`realBuiltinSem`), whatever the candidates: `groundConcreteRules_sound`.

The conditions on a rule (`ConcreteOK`) are the runtime ones of `concreteGroundingExact`: no
temporal built-in, no data range atom, and built-in literals that decode to OWL values.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ## 1. Literal values -/

/-- A literal the concrete evaluator reads as an OWL value. -/
def LitOwl (l : Literal) : Prop := ∃ v, decodeBuiltinLiteral? l = some (.owl v)

/-- Every literal of a binding is read as an OWL value. -/
def EnvOwl (env : List (IRI × Literal)) : Prop := ∀ p ∈ env, LitOwl p.2

/-- `env'` keeps every binding of `env`. -/
def EnvExt (env env' : List (IRI × Literal)) : Prop :=
  ∀ v l, env.lookup v = some l → env'.lookup v = some l

theorem EnvExt.refl (env : List (IRI × Literal)) : EnvExt env env := fun _ _ h => h

theorem EnvExt.trans {a b c : List (IRI × Literal)} (h1 : EnvExt a b) (h2 : EnvExt b c) :
    EnvExt a c := fun v l h => h2 v l (h1 v l h)

theorem EnvExt.cons {env : List (IRI × Literal)} {w : IRI} {l : Literal}
    (hw : env.lookup w = none) : EnvExt env ((w, l) :: env) := by
  intro v l' h
  by_cases hv : v = w
  · subst hv; rw [hw] at h; cases h
  · simp [List.lookup, beq_false_of_ne hv, h]

theorem mem_of_lookup {env : List (IRI × Literal)} {v : IRI} {l : Literal}
    (h : env.lookup v = some l) : (v, l) ∈ env := by
  induction env with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨w, l'⟩ := p
    by_cases hv : v = w
    · subst hv
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
    · simp only [List.lookup, beq_false_of_ne hv] at h
      exact List.mem_cons_of_mem _ (ih h)

section Values

variable {I : Interpretation realDatatypeMap}

theorem litOwl_value {l : Literal} {v : Value} (h : decodeBuiltinLiteral? l = some (.owl v)) :
    I.literalValue l = I.embedValue (.inl v) ∧ ∃ t, valueSpace t v := by
  have hd := decodeBuiltinLiteral_owl h
  exact ⟨I.lexicalAgreement l _ (realLexical_of_decode hd),
    ⟨l.datatype, (datatypeMap.lexical_typed l v hd).2⟩⟩

theorem applyEnvD_of_lookup {env : List (IRI × Literal)} {σD : IRI → I.Data} {v : IRI}
    {l : Literal} (h : env.lookup v = some l) : applyEnvD I env σD v = I.literalValue l := by
  simp [applyEnvD, h]

/-- A data argument the evaluator reads under `env` has that value under every extension. -/
theorem evalDArgWithEnv_owl {env : List (IRI × Literal)} {a : DArg} {bv : BuiltinValue}
    (he : EnvOwl env) (ha : ∀ l, a = .lit l → LitOwl l) (h : evalDArgWithEnv env a = some bv) :
    ∃ v, bv = .owl v ∧ (∃ t, valueSpace t v) ∧
      ∀ env', EnvExt env env' → ∀ σD : IRI → I.Data,
        evalDArg I (applyEnvD I env' σD) a = I.embedValue (.inl v) := by
  cases a with
  | lit l =>
    obtain ⟨v, hv⟩ := ha l rfl
    simp only [evalDArgWithEnv] at h
    rw [hv] at h; cases h
    obtain ⟨hlv, ht⟩ := litOwl_value (I := I) hv
    exact ⟨v, rfl, ht, fun _ _ _ => hlv⟩
  | var w =>
    simp only [evalDArgWithEnv, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, hd⟩ := h
    obtain ⟨v, hv⟩ := he _ (mem_of_lookup hl)
    rw [hv] at hd; cases hd
    obtain ⟨hlv, ht⟩ := litOwl_value (I := I) hv
    exact ⟨v, rfl, ht, fun env' hx σD => by
      simp only [evalDArg]; rw [applyEnvD_of_lookup (hx w l hl), hlv]⟩

theorem mapM_evalDArgWithEnv_owl {env : List (IRI × Literal)} {args : List DArg}
    {vals : List BuiltinValue} (he : EnvOwl env) (ha : ∀ l, DArg.lit l ∈ args → LitOwl l)
    (h : args.mapM (evalDArgWithEnv env) = some vals) :
    ∃ vs : List Value, vals = vs.map .owl ∧ (∀ v ∈ vs, ∃ t, valueSpace t v) ∧
      ∀ env', EnvExt env env' → ∀ σD : IRI → I.Data,
        args.map (evalDArg I (applyEnvD I env' σD)) = vs.map fun v => I.embedValue (.inl v) := by
  induction args generalizing vals with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨[], rfl, fun _ h => (by cases h), fun _ _ _ => rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨bv, hbv, vals', hvals', rfl⟩ := h
    obtain ⟨v, rfl, hvt, hv⟩ := evalDArgWithEnv_owl (I := I) he
      (fun l hl => ha l (hl ▸ List.mem_cons_self ..)) hbv
    obtain ⟨vs, rfl, hvst, hvs⟩ := ih (fun l hl => ha l (List.mem_cons_of_mem _ hl)) hvals'
    refine ⟨v :: vs, rfl, fun w hw => ?_, fun env' hx σD => ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hvt
      · exact hvst w hw
    · simp only [List.map_cons, hv env' hx σD, hvs env' hx σD]

end Values

/-! ## 2. One propagation step -/

/-- The atoms propagation evaluates: built-ins that are not temporal and whose literals are read
    as OWL values. Data range atoms are excluded. -/
def AtomOK : SWRLAtom → Prop
  | .builtinAtom b args => isTemporalBuiltin b = false ∧ ∀ l, DArg.lit l ∈ args → LitOwl l
  | .dataRangeAtom _ _ => False
  | _ => True

theorem atomOK_of_concreteOK {a : SWRLAtom} (h : a.concreteOK = true) : AtomOK a := by
  cases a with
  | builtinAtom b args =>
    simp only [SWRLAtom.concreteOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine ⟨h.1, fun l hl => ?_⟩
    have := h.2 _ hl
    dsimp only at this
    split at this
    · rename_i v hv; exact ⟨v, hv⟩
    · cases this
  | dataRangeAtom => simp [SWRLAtom.concreteOK] at h
  | classAtom => trivial
  | objectPropertyAtom => trivial
  | dataPropertyAtom => trivial
  | sameIndividualAtom => trivial
  | differentIndividualsAtom => trivial

section Step

variable {I : Interpretation realDatatypeMap}

/-- A dropped atom holds once its binding is fixed. -/
theorem propAtom_drop_sound {env : List (IRI × Literal)} {a : SWRLAtom}
    {bnd? : Option (IRI × Literal)} (hok : AtomOK a) (he : EnvOwl env)
    (h : propAtom env a = .ok (.drop bnd?)) :
    match bnd? with
    | none => ∀ env', EnvExt env env' → ∀ (σI : IRI → I.Object) (σD : IRI → I.Data),
        atomHolds realBuiltinSem I σI (applyEnvD I env' σD) a
    | some (w, l) => env.lookup w = none ∧ LitOwl l ∧
        ∀ env', EnvExt ((w, l) :: env) env' → ∀ (σI : IRI → I.Object) (σD : IRI → I.Data),
          atomHolds realBuiltinSem I σI (applyEnvD I env' σD) a := by
  cases a with
  | builtinAtom b args =>
    obtain ⟨htemp, hlits⟩ := hok
    simp only [propAtom] at h
    split at h
    · cases h
    split at h
    · rename_i vals hvals
      split at h
      · cases h
      split at h
      · rename_i hrel
        cases h
        obtain ⟨vs, rfl, hvt, hvs⟩ := mapM_evalDArgWithEnv_owl (I := I) he hlits hvals
        rw [evalConcreteBuiltinRel_owl htemp] at hrel
        intro env' hx σI σD
        simp only [atomHolds, hvs env' hx σD]
        exact (realBuiltinSem_values_iff I b vs hvt).mpr hrel
      · cases h
    · rename_i hnone
      split at h
      · rename_i outVar inArgs _
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
          obtain ⟨hfun, hlk⟩ := hcond
          split at h
          · rename_i inVals hin
            split at h
            · rename_i outVal hout
              split at h
              · rename_i outLit hlit
                split at h
                · rename_i hdec
                  cases h
                  have hdec' : decodeBuiltinLiteral? outLit = some outVal := by
                    simpa using hdec
                  obtain ⟨ins, rfl, hint, hins⟩ := mapM_evalDArgWithEnv_owl (I := I) he
                    (fun l hl => hlits l (List.mem_cons_of_mem _ hl)) hin
                  rw [evalConcreteBuiltinOutput_owl htemp] at hout
                  obtain ⟨out, hout', rfl⟩ := Option.map_eq_some_iff.mp hout
                  have hfun' : isFunctionalBuiltin b = true := by
                    simp only [isConcreteFunctionalBuiltin, Bool.or_eq_true, htemp] at hfun
                    simpa using hfun
                  obtain ⟨hlv, -⟩ := litOwl_value (I := I) hdec'
                  refine ⟨hlk, ⟨out, hdec'⟩, fun env' hx σI σD => ?_⟩
                  have hx' : EnvExt env env' := (EnvExt.cons hlk).trans hx
                  simp only [atomHolds, List.map_cons, evalDArg, hins env' hx' σD]
                  rw [applyEnvD_of_lookup (hx outVar outLit (by simp [List.lookup])), hlv]
                  have hout_t := (evalBuiltinOutput_typed hout').2
                  have := (realBuiltinSem_values_iff I b (out :: ins) (fun v hv => by
                    rcases List.mem_cons.mp hv with rfl | hv
                    · exact hout_t
                    · exact hint v hv)).mpr
                    (evalBuiltinRel_of_output (isPredicateBuiltin_of_functional hfun') hout')
                  simpa using this
                · cases h
              · cases h
            · split at h <;> cases h
          · cases h
        · cases h
      · cases h
  | dataRangeAtom => exact absurd hok id
  | classAtom => simp [propAtom] at h
  | objectPropertyAtom => simp [propAtom] at h
  | dataPropertyAtom => simp [propAtom] at h
  | sameIndividualAtom => simp [propAtom] at h
  | differentIndividualsAtom => simp [propAtom] at h

end Step

/-! ## 3. Propagation -/

section Propagation

variable {I : Interpretation realDatatypeMap}

/-- The atom holds under every extension of `env`. -/
def HoldsFrom (I : Interpretation realDatatypeMap) (env : List (IRI × Literal)) (a : SWRLAtom) :
    Prop :=
  ∀ env'', EnvExt env env'' → ∀ (σI : IRI → I.Object) (σD : IRI → I.Data),
    atomHolds realBuiltinSem I σI (applyEnvD I env'' σD) a

theorem HoldsFrom.mono {env env' : List (IRI × Literal)} {a : SWRLAtom}
    (h : HoldsFrom I env a) (hx : EnvExt env env') : HoldsFrom I env' a :=
  fun env'' hx' => h env'' (hx.trans hx')

theorem propPass_sound {body : List SWRLAtom} :
    ∀ {env : List (IRI × Literal)} {ch : Bool} {kept : List SWRLAtom}
      {env' : List (IRI × Literal)} {ch' : Bool} {kept' : List SWRLAtom},
    (∀ a ∈ body, AtomOK a) → EnvOwl env →
    propPass env ch kept body = .ok (some (env', ch', kept')) →
    EnvExt env env' ∧ EnvOwl env' ∧ (∀ a ∈ kept', a ∈ kept ∨ a ∈ body) ∧
      (∀ a ∈ kept, a ∈ kept') ∧ (ch = true → ch' = true) ∧
      ∀ a ∈ body, a ∈ kept' ∨ HoldsFrom I env' a := by
  induction body with
  | nil =>
    intro env ch kept env' ch' kept' _ he h
    simp only [propPass, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨EnvExt.refl _, he, fun a ha => .inl ha, fun _ h => h, id, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro env ch kept env' ch' kept' hok he h
    have hokr : ∀ b ∈ rest, AtomOK b := fun b hb => hok b (List.mem_cons_of_mem _ hb)
    simp only [propPass, bind, Except.bind] at h
    cases hpa : propAtom env a with
    | error e => rw [hpa] at h; cases h
    | ok out =>
      rw [hpa] at h
      cases out with
      | refuted => cases h
      | keep =>
        obtain ⟨hx, he', hk, hsub, hch, hrest⟩ := ih hokr he h
        refine ⟨hx, he', fun b hb => ?_, fun b hb => hsub b (List.mem_cons_of_mem _ hb), hch,
          fun b hb => ?_⟩
        · rcases hk b hb with hb | hb
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact .inr (List.mem_cons_self ..)
            · exact .inl hb
          · exact .inr (List.mem_cons_of_mem _ hb)
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact .inl (hsub _ (List.mem_cons_self ..))
          · exact hrest b hb
      | drop bnd? =>
        have hd := propAtom_drop_sound (I := I) (hok a (List.mem_cons_self ..)) he hpa
        cases bnd? with
        | none =>
          obtain ⟨hx, he', hk, hsub, -, hrest⟩ := ih hokr he h
          refine ⟨hx, he', fun b hb => ?_, hsub, fun _ => ?_, fun b hb => ?_⟩
          · rcases hk b hb with hb | hb
            · exact .inl hb
            · exact .inr (List.mem_cons_of_mem _ hb)
          · exact (ih hokr he h).2.2.2.2.1 rfl
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact .inr ((show HoldsFrom I env b from hd).mono hx)
            · exact hrest b hb
        | some wl =>
          obtain ⟨w, l⟩ := wl
          obtain ⟨hlk, hl, hhold⟩ := hd
          have he1 : EnvOwl ((w, l) :: env) := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hl
            · exact he p hp
          obtain ⟨hx, he', hk, hsub, hch, hrest⟩ := ih hokr he1 h
          refine ⟨(EnvExt.cons hlk).trans hx, he', fun b hb => ?_, hsub, fun _ => hch rfl,
            fun b hb => ?_⟩
          · rcases hk b hb with hb | hb
            · exact .inl hb
            · exact .inr (List.mem_cons_of_mem _ hb)
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact .inr ((show HoldsFrom I ((w, l) :: env) b from hhold).mono hx)
            · exact hrest b hb

/-- Propagation keeps a sub-body; every dropped atom holds once the final binding is fixed. -/
theorem propagateBuiltinsAux_sound :
    ∀ (fuel : Nat) {envD : List (IRI × Literal)} {body : List SWRLAtom}
      {env : List (IRI × Literal)} {rem : List SWRLAtom},
    (∀ a ∈ body, AtomOK a) → EnvOwl envD →
    propagateBuiltinsAux fuel envD body = .ok (some (env, rem)) →
    EnvExt envD env ∧ EnvOwl env ∧ (∀ a ∈ rem, a ∈ body) ∧
      ∀ a ∈ body, a ∈ rem ∨ HoldsFrom I env a
  | 0, envD, body, env, rem, _, he, h => by
    simp only [propagateBuiltinsAux, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨EnvExt.refl _, he, fun _ h => h, fun a ha => .inl ha⟩
  | fuel + 1, envD, body, env, rem, hok, he, h => by
    simp only [propagateBuiltinsAux, bind, Except.bind] at h
    cases hp : propPass envD false [] body with
    | error e => rw [hp] at h; cases h
    | ok r =>
      rw [hp] at h
      cases r with
      | none => cases h
      | some r =>
        obtain ⟨env1, changed, kept⟩ := r
        obtain ⟨hx1, he1, hk1, -, -, hrest1⟩ := propPass_sound (I := I) hok he hp
        have hk1' : ∀ a ∈ kept.reverse, a ∈ body := fun a ha => by
          rcases hk1 a (List.mem_reverse.mp ha) with h | h
          · cases h
          · exact h
        dsimp only at h
        split at h
        · obtain ⟨hx2, he2, hk2, hrest2⟩ :=
            propagateBuiltinsAux_sound fuel (fun a ha => hok a (hk1' a ha)) he1 h
          refine ⟨hx1.trans hx2, he2, fun a ha => hk1' a (hk2 a ha), fun a ha => ?_⟩
          rcases hrest1 a ha with ha' | ha'
          · exact hrest2 a (List.mem_reverse.mpr ha')
          · exact .inr (ha'.mono hx2)
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hx1, he1, hk1', fun a ha => (hrest1 a ha).imp List.mem_reverse.mpr id⟩

end Propagation

/-! ## 4. Structure of propagation -/

/-- Propagation never drops or evaluates the atom. -/
def IsKept (a : SWRLAtom) : Prop := ∀ env, propAtom env a = .ok .keep

theorem isKept_dataProperty (p : IRI) (x : IArg) (y : DArg) :
    IsKept (.dataPropertyAtom p x y) := fun _ => rfl

theorem propAtom_bind_fresh {env : List (IRI × Literal)} {a : SWRLAtom} {w : IRI} {l : Literal}
    (h : propAtom env a = .ok (.drop (some (w, l)))) : env.lookup w = none := by
  cases a with
  | builtinAtom b args =>
    simp only [propAtom] at h
    split at h
    · cases h
    split at h
    · split at h
      · cases h
      split at h <;> cases h
    · split at h
      · split at h
        · rename_i hcond
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
          split at h
          · split at h
            · split at h
              · split at h
                · cases h; exact hcond.2
                · cases h
              · cases h
            · split at h <;> cases h
          · cases h
        · cases h
      · cases h
  | dataRangeAtom d arg =>
    simp only [propAtom] at h
    split at h
    · split at h <;> cases h
    · cases h
  | classAtom => simp [propAtom] at h
  | objectPropertyAtom => simp [propAtom] at h
  | dataPropertyAtom => simp [propAtom] at h
  | sameIndividualAtom => simp [propAtom] at h
  | differentIndividualsAtom => simp [propAtom] at h

theorem propPass_struct {body : List SWRLAtom} :
    ∀ {env : List (IRI × Literal)} {ch : Bool} {kept : List SWRLAtom}
      {env' : List (IRI × Literal)} {ch' : Bool} {kept' : List SWRLAtom},
    propPass env ch kept body = .ok (some (env', ch', kept')) →
    EnvExt env env' ∧ (∀ a ∈ kept, a ∈ kept') ∧ ∀ a ∈ body, IsKept a → a ∈ kept' := by
  induction body with
  | nil =>
    intro env ch kept env' ch' kept' h
    simp only [propPass, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨EnvExt.refl _, fun _ h => h, fun _ h => nomatch h⟩
  | cons a rest ih =>
    intro env ch kept env' ch' kept' h
    simp only [propPass, bind, Except.bind] at h
    cases hpa : propAtom env a with
    | error e => rw [hpa] at h; cases h
    | ok out =>
      rw [hpa] at h
      cases out with
      | refuted => cases h
      | keep =>
        obtain ⟨hx, hsub, hk⟩ := ih h
        refine ⟨hx, fun b hb => hsub b (List.mem_cons_of_mem _ hb), fun b hb hkb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hsub _ (List.mem_cons_self ..)
        · exact hk b hb hkb
      | drop bnd? =>
        have hnk : ¬ IsKept a := fun hk => by rw [hk env] at hpa; cases hpa
        cases bnd? with
        | none =>
          obtain ⟨hx, hsub, hk⟩ := ih h
          refine ⟨hx, hsub, fun b hb hkb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd hkb hnk
          · exact hk b hb hkb
        | some wl =>
          obtain ⟨w, l⟩ := wl
          obtain ⟨hx, hsub, hk⟩ := ih h
          refine ⟨(EnvExt.cons (propAtom_bind_fresh hpa)).trans hx, hsub, fun b hb hkb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd hkb hnk
          · exact hk b hb hkb

theorem propagateBuiltinsAux_struct :
    ∀ (fuel : Nat) {envD : List (IRI × Literal)} {body : List SWRLAtom}
      {env : List (IRI × Literal)} {rem : List SWRLAtom},
    propagateBuiltinsAux fuel envD body = .ok (some (env, rem)) →
    EnvExt envD env ∧ ∀ a ∈ body, IsKept a → a ∈ rem
  | 0, envD, body, env, rem, h => by
    simp only [propagateBuiltinsAux, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨EnvExt.refl _, fun _ h _ => h⟩
  | fuel + 1, envD, body, env, rem, h => by
    simp only [propagateBuiltinsAux, bind, Except.bind] at h
    cases hp : propPass envD false [] body with
    | error e => rw [hp] at h; cases h
    | ok r =>
      rw [hp] at h
      cases r with
      | none => cases h
      | some r =>
        obtain ⟨env1, changed, kept⟩ := r
        obtain ⟨hx1, -, hk1⟩ := propPass_struct hp
        dsimp only at h
        split at h
        · obtain ⟨hx2, hk2⟩ := propagateBuiltinsAux_struct fuel h
          exact ⟨hx1.trans hx2, fun a ha hka => hk2 a (List.mem_reverse.mpr (hk1 a ha hka)) hka⟩
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hx1, fun a ha hka => List.mem_reverse.mpr (hk1 a ha hka)⟩

/-! ## 5. One ground instance -/

theorem decodeBuiltinLiteral_of_decode {l : Literal} {v : Value} (h : decodeLiteral l = some v) :
    decodeBuiltinLiteral? l = some (.owl v) := by
  have hs : supportedDatatype l.datatype = true := (datatypeMap.lexical_typed l v h).1
  have ne : ∀ t, supportedDatatype t = false → l.datatype ≠ t := fun t ht he => by
    rw [he] at hs; rw [hs] at ht; cases ht
  have h1 := ne (xsd "date") (by decide)
  have h2 := ne (xsd "time") (by decide)
  have h3 := ne (xsd "yearMonthDuration") (by decide)
  have h4 := ne (xsd "dayTimeDuration") (by decide)
  have h5 := ne (xsd "duration") (by decide)
  simp [decodeBuiltinLiteral?, h1, h2, h3, h4, h5, h]

theorem applyEnvI_nil (I : Interpretation realDatatypeMap) (σI : IRI → I.Object) :
    applyEnvI I [] σI = σI := by
  funext v; simp [applyEnvI, List.lookup]

theorem applyEnvD_nil (I : Interpretation realDatatypeMap) (σD : IRI → I.Data) :
    applyEnvD I [] σD = σD := by
  funext v; simp [applyEnvD, List.lookup]

section Instance

variable {I : Interpretation realDatatypeMap}

/-- **One ground instance is sound.** If the instance `rI` of a rule holds in `I` for every
    binding, its encoded axioms hold in `I`. The literals of `envD` are read as OWL values
    because each source variable sits in a data property atom the grounding checks. -/
theorem groundConcreteInstance_sound {emit : Bool} {rI : SWRLRule}
    {envD : List (IRI × Literal)} {axs : List Axiom} {facts : DataCandidates}
    (hok : ∀ a ∈ rI.body, AtomOK a)
    (hsrc : ∀ p ∈ envD, envD.lookup p.1 = some p.2 ∧
      ∃ pr x, SWRLAtom.dataPropertyAtom pr x (.var p.1) ∈ rI.body)
    (h : groundConcreteInstance emit rI envD = .ok (axs, facts))
    (hrule : ∀ (σI : IRI → I.Object) (σD : IRI → I.Data),
      (∀ a ∈ rI.body, atomHolds realBuiltinSem I σI σD a) →
      ∀ a ∈ rI.head, atomHolds realBuiltinSem I σI σD a) :
    satisfies I axs := by
  simp only [groundConcreteInstance, bind, Except.bind] at h
  cases hp : propagateBuiltinsAux (rI.body.length + 2) envD rI.body with
  | error e => rw [hp] at h; cases h
  | ok r =>
    rw [hp] at h
    cases r with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro a ha; cases ha
    | some r =>
      obtain ⟨env, remBody⟩ := r
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i hchk
      -- the binding's literals decode
      obtain ⟨hxs, hkeep⟩ := propagateBuiltinsAux_struct _ hp
      have henv : EnvOwl envD := by
        intro p hp'
        obtain ⟨hlk, pr, x, hmem⟩ := hsrc p hp'
        have hin := hkeep _ hmem (isKept_dataProperty _ _ _)
        have hgr : SWRLAtom.dataPropertyAtom pr (x.subst []) (.lit p.2) ∈
            (remBody.map (SWRLAtom.subst [] env) ++
              rI.head.map (SWRLAtom.subst [] env)) := by
          refine List.mem_append_left _ (List.mem_map.mpr ⟨_, hin, ?_⟩)
          simp [SWRLAtom.subst, DArg.subst, hxs _ _ hlk]
        have hf := List.any_eq_false.mp (Bool.eq_false_iff.mpr hchk) _ hgr
        cases hv : decodeLiteral p.2 with
        | none => simp [hv] at hf
        | some v => exact ⟨v, decodeBuiltinLiteral_of_decode hv⟩
      obtain ⟨-, -, hrem, hdrop⟩ := propagateBuiltinsAux_sound (I := I) _ hok henv hp
      -- the encoded axioms
      have key : ∀ (σI : IRI → I.Object) (σD : IRI → I.Data),
          (∀ b ∈ remBody.map (SWRLAtom.subst [] env), atomHolds realBuiltinSem I σI σD b) →
          ∀ a ∈ rI.head.map (SWRLAtom.subst [] env), atomHolds realBuiltinSem I σI σD a := by
        intro σI σD hb a ha
        obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
        rw [atomHolds_subst_iff, applyEnvI_nil]
        refine hrule σI (applyEnvD I env σD) (fun b hb' => ?_) a0 ha0
        rcases hdrop b hb' with hb'' | hb''
        · have := hb _ (List.mem_map_of_mem hb'')
          rwa [atomHolds_subst_iff, applyEnvI_nil] at this
        · exact hb'' env (EnvExt.refl _) σI σD
      have σI0 : IRI → I.Object := fun _ => I.individuals (.named "")
      have σD0 : IRI → I.Data := fun _ => I.literalValue ⟨"", ""⟩
      cases emit
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro a ha; cases ha
      · simp only [↓reduceIte, Except.bind] at h
        cases he1 : encodeSingleIndGroundRule
            ⟨remBody.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩ with
        | some axs1 =>
          rw [he1] at h
          simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact (encodeSingleIndGroundRule_holds_iff realBuiltinSem I σI0 σD0 he1).mpr
            (key σI0 σD0)
        | none =>
          rw [he1] at h
          cases he2 : encodeGroundRule
              ⟨remBody.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩ with
          | none =>
            rw [he2] at h
            simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
          | some axs2 =>
            rw [he2] at h
            simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact (encodeGroundRule_holds_iff realBuiltinSem I σI0 σD0 he2).mpr (key σI0 σD0)

end Instance

/-! ## 6. One rule -/

theorem mem_mapM_except {α β : Type} {f : α → Except String β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx : f x with
    | error e => rw [hx] at h; cases h
    | ok y0 =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error e => rw [hxs] at h; cases h
      | ok ys0 =>
        rw [hxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨x', hx', hfx⟩ := mem_mapM_except hxs y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx⟩

/-- Bindings with distinct keys that read back their values. -/
def EnvKeys (D : List IRI) (env : List (IRI × Literal)) : Prop :=
  ∀ p ∈ env, env.lookup p.1 = some p.2 ∧ p.1 ∈ D

theorem dataEnvs_keys {facts : DataCandidates} {r : SWRLRule} {D : List IRI} :
    ∀ {dvs : List IRI} {envs out : List (List (IRI × Literal))},
    (∀ v ∈ dvs, v ∈ D) → dvs.Nodup →
    (∀ e ∈ envs, EnvKeys D e ∧ ∀ p ∈ e, p.1 ∉ dvs) →
    dataEnvs facts r envs dvs = .ok (some out) → ∀ e ∈ out, EnvKeys D e
  | [], envs, out, _, _, hinv, h => by
    simp only [dataEnvs, Except.ok.injEq, Option.some.injEq] at h
    subst h; exact fun e he => (hinv e he).1
  | dv :: dvs, envs, out, hD, hnd, hinv, h => by
    simp only [dataEnvs, bind, Except.bind] at h
    cases hl : candidateLits facts r dv with
    | error e => rw [hl] at h; cases h
    | ok lits =>
      rw [hl] at h
      dsimp only at h
      split at h
      · cases h
      obtain ⟨hdv, hnd'⟩ := List.nodup_cons.mp hnd
      refine dataEnvs_keys (fun v hv => hD v (List.mem_cons_of_mem _ hv)) hnd' ?_ h
      intro e he
      obtain ⟨l, -, he⟩ := List.mem_flatMap.mp he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      obtain ⟨hk, hfresh⟩ := hinv e0 he0
      have hlk : e0.lookup dv = none := by
        cases hx : e0.lookup dv with
        | none => rfl
        | some l' => exact absurd (List.mem_cons_self ..) (hfresh _ (mem_of_lookup hx))
      refine ⟨fun p hp => ?_, fun p hp hpd => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by simp [List.lookup], hD _ (List.mem_cons_self ..)⟩
        · have hne : p.1 ≠ dv := fun he => hfresh p hp (he ▸ List.mem_cons_self ..)
          exact ⟨by simp [List.lookup, beq_false_of_ne hne, (hk p hp).1], (hk p hp).2⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hdv hpd
        · exact hfresh p hp (List.mem_cons_of_mem _ hpd)

theorem groundConcreteInstance_noEmit {rI : SWRLRule} {envD : List (IRI × Literal)}
    {axs : List Axiom} {facts : DataCandidates}
    (h : groundConcreteInstance false rI envD = .ok (axs, facts)) : axs = [] := by
  simp only [groundConcreteInstance, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r _
    cases r with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1.symm
    | some r =>
      obtain ⟨env, remBody⟩ := r
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      exact h.1.symm

theorem atomOK_subst {a : SWRLAtom} (envI : List (IRI × Individual)) (h : AtomOK a) :
    AtomOK (a.subst envI []) := by
  cases a with
  | builtinAtom b args =>
    obtain ⟨ht, hl⟩ := h
    have hargs : args.map (DArg.subst []) = args := by
      conv => rhs; rw [← List.map_id args]
      apply List.map_congr_left
      intro x _
      cases x <;> simp [DArg.subst, List.lookup]
    simp only [SWRLAtom.subst, hargs]
    exact ⟨ht, hl⟩
  | dataRangeAtom => exact absurd h id
  | classAtom => trivial
  | objectPropertyAtom => trivial
  | dataPropertyAtom => trivial
  | sameIndividualAtom => trivial
  | differentIndividualsAtom => trivial

theorem lookup_map_named {envI : List (IRI × IRI)} {v a : IRI} (h : envI.lookup v = some a) :
    (envI.map fun (p : IRI × IRI) => (p.1, Individual.named p.2)).lookup v = some (.named a) := by
  induction envI with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨w, x⟩ := p
    by_cases hv : v = w
    · subst hv
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne hv] at h
      simp [List.lookup, beq_false_of_ne hv, ih h]

theorem mem_bodyNonBuiltinDVars {r : SWRLRule} (hok : ∀ a ∈ r.body, AtomOK a) {v : IRI}
    (hv : v ∈ r.bodyNonBuiltinDVars) : ∃ pr x, SWRLAtom.dataPropertyAtom pr x (.var v) ∈ r.body := by
  simp only [SWRLRule.bodyNonBuiltinDVars, List.mem_eraseDups, List.mem_flatMap,
    List.mem_filter] at hv
  obtain ⟨a, ⟨ha, hnb⟩, hva⟩ := hv
  cases a with
  | dataPropertyAtom p x y =>
    cases y with
    | var w =>
      simp only [SWRLAtom.dVars, DArg.vars, List.mem_singleton] at hva
      subst hva; exact ⟨p, x, ha⟩
    | lit _ => simp [SWRLAtom.dVars, DArg.vars] at hva
  | dataRangeAtom => exact absurd (hok _ ha) id
  | builtinAtom => simp [SWRLAtom.isBuiltin] at hnb
  | classAtom => simp [SWRLAtom.dVars] at hva
  | objectPropertyAtom => simp [SWRLAtom.dVars] at hva
  | sameIndividualAtom => simp [SWRLAtom.dVars] at hva
  | differentIndividualsAtom => simp [SWRLAtom.dVars] at hva

section Rule

variable {I : Interpretation realDatatypeMap}

/-- **One rule is sound**: every axiom its grounding outputs holds in a model of the rule. -/
theorem groundConcreteRule_sound {facts : DataCandidates} {namedInds : List IRI} {r : SWRLRule}
    {emit : Bool} {axs : List Axiom} {out : DataCandidates}
    (hok : ∀ a ∈ r.body, AtomOK a) (h : groundConcreteRule facts namedInds r emit = .ok (axs, out))
    (hr : satisfiesDLSafeRule realBuiltinSem namedInds I r) : satisfies I axs := by
  simp only [groundConcreteRule, bind, Except.bind] at h
  split at h
  · cases h
  simp only [pure, Except.pure] at h
  cases hd : dataEnvs facts r [[]] r.bodyNonBuiltinDVars with
  | error e => rw [hd] at h; cases h
  | ok envs? =>
    rw [hd] at h
    cases envs? with
    | none =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro a ha; cases ha
    | some envsD =>
      dsimp only at h
      have hkeys := dataEnvs_keys (D := r.bodyNonBuiltinDVars) (fun v hv => hv)
        (SROIQD.nodup_eraseDups_list _) (fun e he => by
          rw [List.mem_singleton.mp he]; exact ⟨fun p hp => (nomatch hp), fun p hp => (nomatch hp)⟩) hd
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro a ha; cases ha
      cases hm : (((if emit = true then allVarAssignments namedInds r.iVars else [[]]).flatMap
          fun envI => envsD.map fun envD => (envI, envD)).mapM fun x =>
            groundConcreteInstance emit
              (r.subst (x.1.map fun (p : IRI × IRI) => (p.1, Individual.named p.2)) []) x.2) with
      | error e => rw [hm] at h; cases h
      | ok outs =>
        rw [hm] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro ax hax
        obtain ⟨o1, ho1, hax⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hax)
        obtain ⟨⟨envI, envD⟩, hpair, hinst⟩ := mem_mapM_except hm o1 ho1
        obtain ⟨envI', henvI, hpair⟩ := List.mem_flatMap.mp hpair
        obtain ⟨envD', henvD, hpe⟩ := List.mem_map.mp hpair
        simp only [Prod.mk.injEq] at hpe
        obtain ⟨h1, h2⟩ := hpe
        subst h1; subst h2
        obtain ⟨axs1, out1⟩ := o1
        cases emit
        · rw [groundConcreteInstance_noEmit hinst] at hax; cases hax
        · simp only [↓reduceIte] at henvI
          let envN := envI'.map fun (p : IRI × IRI) => (p.1, Individual.named p.2)
          refine groundConcreteInstance_sound (rI := r.subst envN []) (envD := envD')
            (fun a ha => ?_) (fun p hp => ?_) hinst (fun σI σD hb a ha => ?_) ax hax
          · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
            exact atomOK_subst _ (hok a0 ha0)
          · obtain ⟨hlk, hpD⟩ := hkeys envD' henvD p hp
            obtain ⟨pr, x, hmem⟩ := mem_bodyNonBuiltinDVars hok hpD
            exact ⟨hlk, pr, x.subst envN, List.mem_map.mpr ⟨_, hmem, by
              simp [SWRLAtom.subst, DArg.subst, List.lookup]⟩⟩
          · obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
            rw [atomHolds_subst_iff, applyEnvD_nil]
            refine hr (applyEnvI I envN σI) σD (fun v hv => ?_) (fun b hb' => ?_) a0 ha0
            · obtain ⟨x, hx, hlk⟩ := allVarAssignments_mem_bound henvI v hv
              exact ⟨x, hx, by simp [applyEnvI, envN, lookup_map_named hlk]⟩
            · have := hb _ (List.mem_map_of_mem hb')
              rwa [atomHolds_subst_iff, applyEnvD_nil] at this

end Rule

/-! ## 7. All rules -/

section Rules

variable {I : Interpretation realDatatypeMap}

theorem groundRoundsAux_sound {sub : List (IRI × IRI)} {namedInds : List IRI}
    {inputs : List ConcreteRuleInput} {keep : IRI × Literal → Bool} {emit : Bool}
    (hins : ∀ inp ∈ inputs, (∀ a ∈ inp.2.1.body, AtomOK a) ∧
      satisfiesDLSafeRule realBuiltinSem namedInds I inp.2.1) :
    ∀ (n : Nat) {facts : DataCandidates} {pending : List ConcreteRuleInput}
      {lowered out : List (Axiom × SWRLRule)},
    (∀ inp ∈ pending, inp ∈ inputs) → (∀ x ∈ lowered, axiomHolds I x.1) →
    groundRoundsAux sub namedInds inputs keep emit n facts pending lowered = .ok out →
    ∀ x ∈ out, axiomHolds I x.1
  | 0, _, _, _, _, _, _, h => by simp [groundRoundsAux] at h
  | n + 1, facts, pending, lowered, out, hpend, hlow, h => by
    simp only [groundRoundsAux, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i res hm
      have hres : ∀ x ∈ lowered ++ res.flatMap (·.1), axiomHolds I x.1 := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hlow x hx
        · obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
          obtain ⟨inp, hinp, hf⟩ := mem_mapM_except hm y hy
          obtain ⟨hok, hsat⟩ := hins inp (hpend inp hinp)
          cases hg : groundConcreteRule facts namedInds inp.2.1 emit with
          | error e => rw [hg] at hf; cases hf
          | ok ao =>
            rw [hg] at hf
            simp only [pure, Except.pure, Except.ok.injEq] at hf
            subst hf
            obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hxy
            exact groundConcreteRule_sound hok hg hsat a' ha'
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact fun x hx => hres x (List.mem_eraseDups.mp hx)
      split at h
      · cases h
      exact groundRoundsAux_sound hins n (fun inp hinp => (List.mem_filter.mp hinp).1) hres h

/-- **Concrete grounding is sound**: every axiom it outputs holds in a model of the rules. -/
theorem groundConcreteRules_sound {o : Ontology} {namedInds : List IRI}
    {rules : List (SWRLRule × SWRLRule)} {seedHeads : DataCandidates}
    {out : List (Axiom × SWRLRule)}
    (hins : ∀ p ∈ rules, (∀ a ∈ p.2.body, AtomOK a) ∧
      satisfiesDLSafeRule realBuiltinSem namedInds I p.2)
    (h : groundConcreteRules o namedInds rules seedHeads = .ok out) :
    ∀ x ∈ out, axiomHolds I x.1 := by
  unfold groundConcreteRules at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; intro x hx; cases hx
  have hins' : ∀ inp ∈ rules.map (fun (p : SWRLRule × SWRLRule) =>
      ((p.1, p.2, (p.2.bodyNonBuiltinDVars.flatMap (sourceProperties p.2)).eraseDups) :
        ConcreteRuleInput)),
      (∀ a ∈ inp.2.1.body, AtomOK a) ∧ satisfiesDLSafeRule realBuiltinSem namedInds I inp.2.1 := by
    intro inp hinp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hinp
    exact hins p hp
  simp only [bind, Except.bind] at h
  split at h
  · split at h
    · cases h
    · exact groundRoundsAux_sound hins' _ (fun inp h => h) (fun x hx => by simp at hx) h
  · exact groundRoundsAux_sound hins' _ (fun inp h => h) (fun x hx => by simp at hx) h

end Rules

end Sabrina.OWL2.SWRL
