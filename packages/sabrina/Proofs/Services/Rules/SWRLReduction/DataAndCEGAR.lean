import Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR
import Proofs.Semantics.Rules.RealTransferGround
import Proofs.Services.Rules.SWRLReduction.DLSafeEncode
import Proofs.Services.Rules.SWRLReduction.DataModelCheck
import Proofs.Semantics.Rules.RealTransfer

/-! Proofs about `Sabrina.Services.Rules.SWRLReduction.DataAndCEGAR`. -/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SWRL.DataModelCheck (extractVarConstraint)

private theorem evalDArg_eq_of_agree {dm : DatatypeMap} (i : Interpretation dm)
    {σ₁ σ₂ : IRI → i.Data} {a : DArg}
    (h : ∀ v ∈ a.vars, σ₁ v = σ₂ v) :
    evalDArg i σ₁ a = evalDArg i σ₂ a := by
  cases a with
  | lit _ => rfl
  | var v => exact h v (List.mem_cons_self ..)

theorem atomHolds_dVars_congr {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) {σI : IRI → i.Object} {σD₁ σD₂ : IRI → i.Data} {a : SWRLAtom}
    (h : ∀ v ∈ a.dVars, σD₁ v = σD₂ v) :
    atomHolds bSem i σI σD₁ a ↔ atomHolds bSem i σI σD₂ a := by
  cases a with
  | classAtom _ _ => rfl
  | dataRangeAtom dr x =>
    simp only [atomHolds]; rw [evalDArg_eq_of_agree i h]
  | objectPropertyAtom _ _ _ => rfl
  | dataPropertyAtom p x y =>
    simp only [atomHolds]; rw [evalDArg_eq_of_agree i h]
  | sameIndividualAtom _ _ => rfl
  | differentIndividualsAtom _ _ => rfl
  | builtinAtom b args =>
    simp only [atomHolds]
    have hmap : args.map (evalDArg i σD₁) = args.map (evalDArg i σD₂) := by
      apply List.map_congr_left
      intro arg harg
      exact evalDArg_eq_of_agree i fun v hv =>
        h v (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨arg, harg, hv⟩))
    rw [hmap]

private theorem dataHolds_intersect_iff {dm : DatatypeMap} (i : Interpretation dm) (y : i.Data)
    (drs : List DataRange) :
    dataHolds i y (DataRange.intersect drs) ↔ ∀ d ∈ drs, dataHolds i y d := by
  induction drs with
  | nil => simp [DataRange.intersect, dataHolds, i.literalDatatypeExt]
  | cons d rest ih =>
    simp only [DataRange.intersect, List.foldr_cons, dataHolds, List.mem_cons]
    change (dataHolds i y d ∧ dataHolds i y (DataRange.intersect rest)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨hd, hrest⟩ x (rfl | hx)
      · exact hd
      · exact hrest x hx
    · intro hall
      exact ⟨hall d (Or.inl rfl), fun x hx => hall x (Or.inr hx)⟩

private theorem rollupDataRange_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (y : i.Data)
    (drs : List DataRange) :
    dataHolds i y (rollupDataRange drs) ↔ ∀ d ∈ drs, dataHolds i y d := by
  cases drs with
  | nil => simp [rollupDataRange, dataHolds, i.literalDatatypeExt]
  | cons d tl =>
    cases tl with
    | nil => simp [rollupDataRange]
    | cons d2 tl2 =>
      simpa [rollupDataRange] using dataHolds_intersect_iff i y (d :: d2 :: tl2)

private theorem extractDVarConstraint_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (dv : IRI) (σI : IRI → i.Object) (σD : IRI → i.Data)
    (hBuiltin : ∀ b args w dr, builtinToDataRange? b args = some (w, dr) →
      (atomHolds bSem i σI σD (.builtinAtom b args) ↔ dataHolds i (σD w) dr))
    {a : SWRLAtom} {dr : DataRange} (h : extractVarConstraint dv a = some dr) :
    atomHolds bSem i σI σD a ↔ dataHolds i (σD dv) dr := by
  cases a with
  | dataRangeAtom d arg =>
    cases arg with
    | lit _ => simp [extractVarConstraint] at h
    | var w =>
      simp only [extractVarConstraint] at h
      split at h
      · rename_i hw; have e := beq_iff_eq.mp hw; subst e; cases h; rfl
      · cases h
  | builtinAtom b args =>
    cases hb : builtinToDataRange? b args with
    | none => simp [extractVarConstraint, hb] at h
    | some p =>
      rcases p with ⟨w, d⟩
      simp only [extractVarConstraint, hb] at h
      split at h
      · rename_i hw; have e := beq_iff_eq.mp hw; subst e; cases h
        exact hBuiltin b args w dr hb
      · cases h
  | classAtom _ _ | objectPropertyAtom _ _ _ | dataPropertyAtom _ _ _
  | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    simp [extractVarConstraint] at h

/-- Kernel-verified semantic equivalence of local data-variable roll-up:
    whenever `rollupOneDataVar r dv = some r'` (and any rolled-up built-in matches its
    data-range lowering in `i`), `r'` has the exact same DL-safe semantics as `r`. -/
theorem rollupOneDataVar_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r r' : SWRLRule} {dv : IRI}
    (hBuiltin : ∀ σI σD b args w dr, builtinToDataRange? b args = some (w, dr) →
      (atomHolds bSem i σI σD (.builtinAtom b args) ↔ dataHolds i (σD w) dr))
    (h : rollupOneDataVar r dv = some r') :
    satisfiesDLSafeRule bSem namedInds i r' ↔ satisfiesDLSafeRule bSem namedInds i r := by
  unfold rollupOneDataVar at h
  split at h
  · cases h
  · rename_i hNotHead
    dsimp only at h
    let mentioning := r.body.filter (fun a => a.dVars.contains dv)
    let others := r.body.filter (fun a => !a.dVars.contains dv)
    let dpAtoms := mentioning.filterMap (fun
      | .dataPropertyAtom p arg1 (.var w) => if w == dv then some (p, arg1) else none
      | _ => none)
    let nonDpAtoms := mentioning.filter (fun
      | .dataPropertyAtom _ _ (.var w) => !(w == dv)
      | _ => true)
    change (match dpAtoms with
      | [(p, arg1)] =>
        match nonDpAtoms.mapM (extractVarConstraint dv) with
        | some drs =>
          some { r with body := .classAtom (.dataSome p (rollupDataRange drs)) arg1 :: others }
        | none => none
      | _ => none) = some r' at h
    cases hdp : dpAtoms with
    | nil => rw [hdp] at h; cases h
    | cons pa rest =>
      cases rest with
      | cons _ _ => rw [hdp] at h; cases h
      | nil =>
        rcases pa with ⟨p, arg1⟩
        rw [hdp] at h
        cases hdrs : nonDpAtoms.mapM (extractVarConstraint dv) with
        | none => rw [hdrs] at h; cases h
        | some drs =>
          rw [hdrs] at h
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hDrFwd, hDrBwd⟩ := mem_mapM_some hdrs
          have hDpMem : SWRLAtom.dataPropertyAtom p arg1 (.var dv) ∈ r.body := by
            have h1 : (p, arg1) ∈ dpAtoms := by rw [hdp]; exact List.mem_cons_self ..
            obtain ⟨a, haMent, hfa⟩ := List.mem_filterMap.mp h1
            have haBody := (List.mem_filter.mp haMent).1
            cases a with
            | dataPropertyAtom p' arg1' arg2' =>
              cases arg2' with
              | lit _ => simp at hfa
              | var w =>
                simp only at hfa
                split at hfa
                · rename_i hw; have e := beq_iff_eq.mp hw; subst e
                  cases hfa; exact haBody
                · cases hfa
            | _ => simp at hfa
          have hDpUnique : ∀ a ∈ mentioning,
              (match a with | .dataPropertyAtom _ _ (.var w) => w == dv | _ => false) = true →
              a = .dataPropertyAtom p arg1 (.var dv) := by
            intro a haMent hmatch
            cases a with
            | dataPropertyAtom p' arg1' arg2' =>
              cases arg2' with
              | lit _ => simp at hmatch
              | var w =>
                have hw := beq_iff_eq.mp hmatch; subst hw
                have hin : (p', arg1') ∈ dpAtoms :=
                  List.mem_filterMap.mpr ⟨.dataPropertyAtom p' arg1' (.var w), haMent, by simp⟩
                rw [hdp] at hin
                have heq := List.mem_singleton.mp hin
                cases heq; rfl
            | _ => simp at hmatch
          have hIVarsEq : ∀ v, v ∈ ({ body := SWRLAtom.classAtom (.dataSome p (rollupDataRange drs)) arg1 :: others, head := r.head } : SWRLRule).iVars ↔ v ∈ r.iVars := by
            intro v
            simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars,
              List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_cons]
            constructor
            · rintro (⟨a, rfl | haOth, hv⟩ | hhd)
              · left
                refine ⟨.dataPropertyAtom p arg1 (.var dv), hDpMem, hv⟩
              · left
                exact ⟨a, (List.mem_filter.mp haOth).1, hv⟩
              · right; exact hhd
            · rintro (⟨a, haBody, hv⟩ | hhd)
              · by_cases hcont : a.dVars.contains dv
                · have haMent : a ∈ mentioning := List.mem_filter.mpr ⟨haBody, hcont⟩
                  cases hm : (match a with | .dataPropertyAtom _ _ (.var w) => w == dv | _ => false) with
                  | true =>
                    have haEq := hDpUnique a haMent hm
                    subst haEq
                    left; exact ⟨_, Or.inl rfl, hv⟩
                  | false =>
                    have haNonDp : a ∈ nonDpAtoms := by
                      refine List.mem_filter.mpr ⟨haMent, ?_⟩
                      cases a with
                      | dataPropertyAtom _ _ arg2 =>
                        cases arg2 with
                        | lit _ => rfl
                        | var w => simp at hm; simp [hm]
                      | _ => rfl
                    obtain ⟨d, _, hExt⟩ := hDrFwd a haNonDp
                    cases a with
                    | dataRangeAtom _ _ => simp [SWRLAtom.iVars] at hv
                    | builtinAtom _ _ => simp [SWRLAtom.iVars] at hv
                    | _ => simp [extractVarConstraint] at hExt
                · left
                  have hnotb : (!a.dVars.contains dv) = true := by
                    cases hc : a.dVars.contains dv
                    · rfl
                    · exact absurd hc hcont
                  exact ⟨a, Or.inr (List.mem_filter.mpr ⟨haBody, hnotb⟩), hv⟩
              · right; exact hhd
          constructor
          · intro hr' σI σD hBound hbody a ha
            have hBound' : ∀ v ∈ ({ body := SWRLAtom.classAtom (.dataSome p (rollupDataRange drs)) arg1 :: others, head := r.head } : SWRLRule).iVars,
                ∃ x ∈ namedInds, σI v = i.individuals (.named x) :=
              fun v hv => hBound v ((hIVarsEq v).mp hv)
            refine hr' σI σD hBound' ?_ a ha
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hbOth
            · simp only [atomHolds, classHolds]
              refine ⟨σD dv, hbody _ hDpMem, (rollupDataRange_holds_iff i (σD dv) drs).mpr fun d hd => ?_⟩
              obtain ⟨a0, ha0NonDp, hExt⟩ := hDrBwd d hd
              have ha0Body : a0 ∈ r.body := (List.mem_filter.mp (List.mem_filter.mp ha0NonDp).1).1
              exact (extractDVarConstraint_holds_iff bSem i dv σI σD (hBuiltin σI σD) hExt).mp (hbody a0 ha0Body)
            · exact hbody b (List.mem_filter.mp hbOth).1
          · intro hr σI σD hBound' hbody' a ha
            have hBound : ∀ v ∈ r.iVars, ∃ x ∈ namedInds, σI v = i.individuals (.named x) :=
              fun v hv => hBound' v ((hIVarsEq v).mpr hv)
            have hEx := hbody' _ (List.mem_cons_self ..)
            simp only [atomHolds, classHolds] at hEx
            obtain ⟨y, hpy, hydr⟩ := hEx
            have hydrs := (rollupDataRange_holds_iff i y drs).mp hydr
            let σD' : IRI → i.Data := fun w => if w == dv then y else σD w
            have hσD'dv : σD' dv = y := by simp [σD']
            have hHeadAgree : ∀ v ∈ a.dVars, σD' v = σD v := fun v hv => by
              have hne : v ≠ dv := by
                intro heq; subst heq
                have hmem : v ∈ r.headDVars :=
                  List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, ha, hv⟩)
                exact hNotHead (List.contains_iff_mem.mpr hmem)
              simp [σD', hne]
            have hBody' : ∀ b ∈ r.body, atomHolds bSem i σI σD' b := by
              intro b hb
              by_cases hcont : b.dVars.contains dv
              · have hbMent : b ∈ mentioning := List.mem_filter.mpr ⟨hb, hcont⟩
                cases hm : (match b with | .dataPropertyAtom _ _ (.var w) => w == dv | _ => false) with
                | true =>
                  have hbEq := hDpUnique b hbMent hm
                  subst hbEq
                  simp [atomHolds, evalDArg, hσD'dv, hpy]
                | false =>
                  have hbNonDp : b ∈ nonDpAtoms := by
                    refine List.mem_filter.mpr ⟨hbMent, ?_⟩
                    cases b with
                    | dataPropertyAtom _ _ arg2 =>
                      cases arg2 with
                      | lit _ => rfl
                      | var w => simp at hm; simp [hm]
                    | _ => rfl
                  obtain ⟨d, hdMem, hExt⟩ := hDrFwd b hbNonDp
                  exact (extractDVarConstraint_holds_iff bSem i dv σI σD' (hBuiltin σI σD') hExt).mpr
                    (hσD'dv ▸ hydrs d hdMem)
              · have hnotb : (!b.dVars.contains dv) = true := by
                  cases hc : b.dVars.contains dv
                  · rfl
                  · exact absurd hc hcont
                have hbOth : b ∈ others := List.mem_filter.mpr ⟨hb, hnotb⟩
                have hAgreeB : ∀ v ∈ b.dVars, σD' v = σD v := fun v hv => by
                  have hne : v ≠ dv := fun heq => hcont (List.contains_iff_mem.mpr (heq ▸ hv))
                  simp [σD', hne]
                exact (atomHolds_dVars_congr bSem i hAgreeB).mpr (hbody' b (List.mem_cons_of_mem _ hbOth))
            exact (atomHolds_dVars_congr bSem i hHeadAgree).mp (hr σI σD' hBound hBody' a ha)

/-! ### 6. Safe Concrete-Value Grounding for Functional `swrlb:*` Built-ins -/

/-- Real-map specialization of the local roll-up theorem. -/
theorem rollupOneDataVar_real_holds_iff {namedInds : List IRI} {i : Interpretation realDatatypeMap}
    {r r' : SWRLRule} {dv : IRI} (h : rollupOneDataVar r dv = some r') :
    satisfiesDLSafeRule realBuiltinSem namedInds i r' ↔
      satisfiesDLSafeRule realBuiltinSem namedInds i r :=
  rollupOneDataVar_holds_iff realBuiltinSem
    (fun σI σD _ _ _ _ hr => builtinToDataRange_real_iff i σI σD hr) h

theorem rollupLocalDataVars_real_holds_iff (namedInds : List IRI)
    (i : Interpretation realDatatypeMap) (r : SWRLRule) :
    satisfiesDLSafeRule realBuiltinSem namedInds i (rollupLocalDataVars r) ↔
      satisfiesDLSafeRule realBuiltinSem namedInds i r := by
  unfold rollupLocalDataVars
  generalize r.bodyDVars = variables
  induction variables generalizing r with
  | nil => rfl
  | cons v rest ih =>
    rw [List.foldl_cons, ih]
    cases h : rollupOneDataVar r v with
    | none => rfl
    | some _ => exact rollupOneDataVar_real_holds_iff h

theorem decideRealWithSWRL_iff {o : Ontology} {namedInds : List IRI} {rules : List SWRLRule}
    {ans : Bool} (h : decideRealWithSWRL? o namedInds rules = some ans) :
    ans = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules := by
  simp only [decideRealWithSWRL?, Option.bind_eq_some_iff] at h
  obtain ⟨ruleAxs, hG, hDec⟩ := h
  exact (decideRealOntology_iff hDec).trans (groundAllRules_sat_iff realBuiltinSem hG)

/-! ### 8. Lazy CEGAR Primitives for SWRL Classification -/

/-- Monotonicity theorem for lazy CEGAR classification: if every model of `(o, rules)`
    satisfies the accumulated ground-rule instances `activeAxs`, then any entailment
    (in particular, any subsumption `A ⊑ B` or inconsistency) of `o ++ activeAxs`
    is provably entailed by `(o, rules)`. -/
theorem entailsWithRules_of_ground_instances {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {o activeAxs q : Ontology} {rules : List SWRLRule}
    (hAct : ∀ (i : Interpretation dm) assign,
      satisfies (i.withAnonymous assign) o →
      (∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds (i.withAnonymous assign) r) →
      satisfies (i.withAnonymous assign) activeAxs)
    (hEnt : Entails dm (o ++ activeAxs) q) :
    EntailsWithRules dm bSem namedInds o rules q := by
  intro i ⟨assign, hsatO, hsatR⟩
  have hMod : models i (o ++ activeAxs) := by
    refine ⟨assign, fun ax hax => ?_⟩
    rcases List.mem_append.mp hax with h1 | h2
    · exact hsatO ax h1
    · exact hAct i assign hsatO hsatR ax h2
  exact hEnt i hMod

theorem objectHolds_extendObjProp_of_ne {dm : DatatypeMap} (i : Interpretation dm)
    {s : IRI} (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) {r : ObjectProperty}
    (hr : objPropMentions s r = false) (x y : i.Object) :
    objectHolds (extendObjProp i s hsTop hsBot extra) r x y ↔ objectHolds i r x y := by
  cases r with
  | named p =>
    have hne : p ≠ s := fun h => by subst h; simp [objPropMentions] at hr
    simp [objectHolds, extendObjProp, hne]
  | inverse p =>
    have hne : p ≠ s := fun h => by subst h; simp [objPropMentions] at hr
    simp [objectHolds, extendObjProp, hne]

theorem dataHolds_extendObjProp {dm : DatatypeMap} (i : Interpretation dm)
    {s : IRI} (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) (x : i.Data) (dr : DataRange) :
    dataHolds (extendObjProp i s hsTop hsBot extra) x dr ↔ dataHolds i x dr := by
  induction dr with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ iha ihb => exact and_congr iha ihb
  | union _ _ iha ihb => exact or_congr iha ihb

theorem classHolds_extendObjProp_of_not_mentions {dm : DatatypeMap} (i : Interpretation dm)
    {s : IRI} (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) :
    ∀ (c : ClassExpr), classExprHasObjProp s c = false → ∀ x,
      classHolds (extendObjProp i s hsTop hsBot extra) x c ↔ classHolds i x c
  | .named _, _, _ => Iff.rfl
  | .oneOf _, _, _ => Iff.rfl
  | .dataSome r t, _, x => exists_congr fun y => and_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t)
  | .dataAll r t, _, x => forall_congr' fun y => imp_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t)
  | .dataValue .., _, _ => Iff.rfl
  | .dataMin n r t, _, x => by
    have hp : (fun y => i.dataProperties r x y ∧ dataHolds (extendObjProp i s hsTop hsBot extra) y t) =
        (fun y => i.dataProperties r x y ∧ dataHolds i y t) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t))
    change AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds (extendObjProp i s hsTop hsBot extra) y t) ↔ _
    rw [hp]; rfl
  | .dataMax n r t, _, x => by
    have hp : (fun y => i.dataProperties r x y ∧ dataHolds (extendObjProp i s hsTop hsBot extra) y t) =
        (fun y => i.dataProperties r x y ∧ dataHolds i y t) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t))
    change ¬ AtLeast (n + 1) (fun y => i.dataProperties r x y ∧ dataHolds (extendObjProp i s hsTop hsBot extra) y t) ↔ _
    rw [hp]; rfl
  | .dataExact n r t, _, x => by
    have hp : (fun y => i.dataProperties r x y ∧ dataHolds (extendObjProp i s hsTop hsBot extra) y t) =
        (fun y => i.dataProperties r x y ∧ dataHolds i y t) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t))
    change Exactly n (fun y => i.dataProperties r x y ∧ dataHolds (extendObjProp i s hsTop hsBot extra) y t) ↔ _
    rw [hp]; rfl
  | .complement c, h, x =>
    not_congr (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h x)
  | .intersection a b, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    exact and_congr (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra a h.1 x)
      (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra b h.2 x)
  | .union a b, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    exact or_congr (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra a h.1 x)
      (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra b h.2 x)
  | .objectSome r c, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    exact exists_congr fun y =>
      and_congr (objectHolds_extendObjProp_of_ne i hsTop hsBot extra h.1 x y)
        (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h.2 y)
  | .objectAll r c, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    exact forall_congr' fun y =>
      imp_congr (objectHolds_extendObjProp_of_ne i hsTop hsBot extra h.1 x y)
        (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h.2 y)
  | .objectValue r a, h, x =>
    objectHolds_extendObjProp_of_ne i hsTop hsBot extra h x (i.individuals a)
  | .objectSelf r, h, x =>
    objectHolds_extendObjProp_of_ne i hsTop hsBot extra h x x
  | .objectMin n r c, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    have hpred : (fun y => objectHolds (extendObjProp i s hsTop hsBot extra) r x y ∧
        classHolds (extendObjProp i s hsTop hsBot extra) y c) =
        (fun y => objectHolds i r x y ∧ classHolds i y c) := by
      funext y
      exact propext (and_congr (objectHolds_extendObjProp_of_ne i hsTop hsBot extra h.1 x y)
        (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h.2 y))
    change AtLeast n (fun y => objectHolds (extendObjProp i s hsTop hsBot extra) r x y ∧
        classHolds (extendObjProp i s hsTop hsBot extra) y c) ↔ _
    rw [hpred]; rfl
  | .objectMax n r c, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    have hpred : (fun y => objectHolds (extendObjProp i s hsTop hsBot extra) r x y ∧
        classHolds (extendObjProp i s hsTop hsBot extra) y c) =
        (fun y => objectHolds i r x y ∧ classHolds i y c) := by
      funext y
      exact propext (and_congr (objectHolds_extendObjProp_of_ne i hsTop hsBot extra h.1 x y)
        (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h.2 y))
    change ¬ AtLeast (n + 1) (fun y => objectHolds (extendObjProp i s hsTop hsBot extra) r x y ∧
        classHolds (extendObjProp i s hsTop hsBot extra) y c) ↔ _
    rw [hpred]; rfl
  | .objectExact n r c, h, x => by
    simp only [classExprHasObjProp, Bool.or_eq_false_iff] at h
    have hpred : (fun y => objectHolds (extendObjProp i s hsTop hsBot extra) r x y ∧
        classHolds (extendObjProp i s hsTop hsBot extra) y c) =
        (fun y => objectHolds i r x y ∧ classHolds i y c) := by
      funext y
      exact propext (and_congr (objectHolds_extendObjProp_of_ne i hsTop hsBot extra h.1 x y)
        (classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h.2 y))
    change Exactly n (fun y => objectHolds (extendObjProp i s hsTop hsBot extra) r x y ∧
        classHolds (extendObjProp i s hsTop hsBot extra) y c) ↔ _
    rw [hpred]; rfl

private theorem pairwise_iff_of_mem {α : Type} {P Q : α → α → Prop} :
    ∀ {xs : List α}, (∀ a ∈ xs, ∀ b ∈ xs, P a b ↔ Q a b) → (xs.Pairwise P ↔ xs.Pairwise Q)
  | [], _ => by simp
  | a :: rest, h => by
    simp only [List.pairwise_cons]
    refine and_congr (forall_congr' fun b => ?_)
      (pairwise_iff_of_mem fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    by_cases hb : b ∈ rest
    · exact imp_congr Iff.rfl (h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb))
    · simp [hb]

theorem axiomHolds_extendObjProp_of_not_mentions {dm : DatatypeMap} (i : Interpretation dm)
    {s : IRI} (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) {ax : Axiom}
    (h : axiomHasObjProp s ax = false) :
    axiomHolds (extendObjProp i s hsTop hsBot extra) ax ↔ axiomHolds i ax := by
  have hc := fun {c} (hc' : classExprHasObjProp s c = false) x =>
    classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c hc' x
  have ho := fun {r} (hr' : objPropMentions s r = false) x y =>
    objectHolds_extendObjProp_of_ne i hsTop hsBot extra hr' x y
  cases ax with
  | subClassOf a b =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff] at h
    exact forall_congr' fun x => imp_congr (hc h.1 x) (hc h.2 x)
  | equivalentClasses cs =>
    simp only [axiomHasObjProp, List.any_eq_false] at h
    refine forall_congr' fun a => ?_
    by_cases ha : a ∈ cs
    · refine imp_congr Iff.rfl (forall_congr' fun b => ?_)
      by_cases hb : b ∈ cs
      · exact imp_congr Iff.rfl (forall_congr' fun x =>
          iff_congr (hc (Bool.eq_false_iff.mpr (h a ha)) x) (hc (Bool.eq_false_iff.mpr (h b hb)) x))
      · simp [hb]
    · simp [ha]
  | disjointClasses cs =>
    simp only [axiomHasObjProp, List.any_eq_false] at h
    exact pairwise_iff_of_mem fun a ha b hb =>
      forall_congr' fun x => not_congr
        (and_congr (hc (Bool.eq_false_iff.mpr (h a ha)) x) (hc (Bool.eq_false_iff.mpr (h b hb)) x))
  | disjointUnion head cs =>
    simp only [axiomHasObjProp, List.any_eq_false] at h
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl (exists_congr fun c => ?_))
      (pairwise_iff_of_mem fun a ha b hb =>
        forall_congr' fun x => not_congr
          (and_congr (hc (Bool.eq_false_iff.mpr (h a ha)) x) (hc (Bool.eq_false_iff.mpr (h b hb)) x)))
    by_cases hcm : c ∈ cs
    · exact and_congr Iff.rfl (hc (Bool.eq_false_iff.mpr (h c hcm)) x)
    · simp [hcm]
  | subObjectProperty a b =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff] at h
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ho h.1 x y) (ho h.2 x y)
  | subObjectPropertyChain bs sup =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff, List.any_eq_false] at h
    have hchain : ∀ (l : List ObjectProperty) (x y : i.Object), (∀ r ∈ l, objPropMentions s r = false) →
        (rolePath (extendObjProp i s hsTop hsBot extra) l x y ↔ rolePath i l x y) := by
      intro l
      induction l with
      | nil => intro x y _; rfl
      | cons r rs ih =>
        intro x y hl
        exact exists_congr fun z => and_congr (ho (hl r (List.mem_cons_self ..)) x z)
          (ih z y fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (hchain bs x y fun r hr => Bool.eq_false_iff.mpr (h.1 r hr)) (ho h.2 x y)
  | equivalentObjectProperties rs =>
    simp only [axiomHasObjProp, List.any_eq_false] at h
    refine forall_congr' fun a => ?_
    by_cases ha : a ∈ rs
    · refine imp_congr Iff.rfl (forall_congr' fun b => ?_)
      by_cases hb : b ∈ rs
      · exact imp_congr Iff.rfl (forall_congr' fun x => forall_congr' fun y =>
          iff_congr (ho (Bool.eq_false_iff.mpr (h a ha)) x y) (ho (Bool.eq_false_iff.mpr (h b hb)) x y))
      · simp [hb]
    · simp [ha]
  | disjointObjectProperties rs =>
    simp only [axiomHasObjProp, List.any_eq_false] at h
    exact pairwise_iff_of_mem fun a ha b hb =>
      forall_congr' fun x => forall_congr' fun y => not_congr
        (and_congr (ho (Bool.eq_false_iff.mpr (h a ha)) x y) (ho (Bool.eq_false_iff.mpr (h b hb)) x y))
  | inverseObjectProperties a b =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff] at h
    exact forall_congr' fun x => forall_congr' fun y => iff_congr (ho h.1 x y) (ho h.2 y x)
  | objectPropertyDomain r c =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff] at h
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ho h.1 x y) (hc h.2 x)
  | objectPropertyRange r c =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff] at h
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ho h.1 x y) (hc h.2 y)
  | functionalObjectProperty r =>
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr (ho h x y) (imp_congr (ho h x z) Iff.rfl)
  | inverseFunctionalObjectProperty r =>
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr (ho h y x) (imp_congr (ho h z x) Iff.rfl)
  | reflexiveObjectProperty r =>
    exact forall_congr' fun x => ho h x x
  | irreflexiveObjectProperty r =>
    exact forall_congr' fun x => not_congr (ho h x x)
  | symmetricObjectProperty r =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ho h x y) (ho h y x)
  | asymmetricObjectProperty r =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ho h x y) (not_congr (ho h y x))
  | transitiveObjectProperty r =>
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr (ho h x y) (imp_congr (ho h y z) (ho h x z))
  | dataPropertyDomain _ c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (hc h x)
  | classAssertion c a => exact hc h (i.individuals a)
  | objectAssertion r a b => exact ho h (i.individuals a) (i.individuals b)
  | negativeObjectAssertion r a b => exact not_congr (ho h (i.individuals a) (i.individuals b))
  | hasKey c rs _ =>
    simp only [axiomHasObjProp, Bool.or_eq_false_iff, List.any_eq_false] at h
    simp only [axiomHolds]
    refine forall_congr' fun x => forall_congr' fun y => imp_congr (hc h.1 x) (imp_congr (hc h.1 y)
      (imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr (forall_congr' fun r => ?_) Iff.rfl))))
    by_cases hrm : r ∈ rs
    · exact imp_congr Iff.rfl (exists_congr fun z => and_congr Iff.rfl
        (and_congr (ho (Bool.eq_false_iff.mpr (h.2 r hrm)) x z) (ho (Bool.eq_false_iff.mpr (h.2 r hrm)) y z)))
    · simp [hrm]
  | dataPropertyRange _ t =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t)
  | datatypeDefinition _ t =>
    exact forall_congr' fun y => iff_congr Iff.rfl (dataHolds_extendObjProp i hsTop hsBot extra y t)
  | subDataProperty _ _ | equivalentDataProperties _ | disjointDataProperties _
  | functionalDataProperty _
  | sameIndividuals _ | differentIndividuals _ | dataAssertion _ _ _ | negativeDataAssertion _ _ _ =>
    exact Iff.rfl

theorem atomHolds_extendObjProp_of_not_mentions {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    (i : Interpretation dm) {s : IRI} (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {a : SWRLAtom} (h : atomHasObjProp s a = false) :
    atomHolds bSem (extendObjProp i s hsTop hsBot extra) σI σD a ↔ atomHolds bSem i σI σD a := by
  cases a with
  | classAtom c arg =>
    exact classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra c h (evalIArg i σI arg)
  | objectPropertyAtom r a1 a2 =>
    exact objectHolds_extendObjProp_of_ne i hsTop hsBot extra h (evalIArg i σI a1) (evalIArg i σI a2)
  | dataRangeAtom dr arg =>
    exact dataHolds_extendObjProp i hsTop hsBot extra (evalDArg i σD arg) dr
  | builtinAtom b args =>
    have hmap : args.map (evalDArg (extendObjProp i s hsTop hsBot extra) σD) = args.map (evalDArg i σD) := by
      apply List.map_congr_left; intro x _; cases x <;> rfl
    simp only [atomHolds, hmap]
    exact hbSem i s hsTop hsBot extra b _
  | dataPropertyAtom _ _ _ | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    exact Iff.rfl

private theorem bodyImpliesClass_sound {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {i : Interpretation dm} {o : Ontology} {body : List SWRLAtom} {v : IRI} {c : ClassExpr}
    (hsat : satisfies i o) (σI : IRI → i.Object) (σD : IRI → i.Data)
    (hbody : ∀ ba ∈ body, atomHolds bSem i σI σD ba)
    (himp : bodyImpliesClass o body v c = true) :
    classHolds i (σI v) c := by
  obtain ⟨ba, hbaMem, hbaOk⟩ := List.any_eq_true.mp himp
  have hba := hbody ba hbaMem
  cases ba with
  | classAtom c' arg =>
    cases arg with
    | ind _ => simp at hbaOk
    | var v' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hbaOk
      obtain ⟨rfl, rfl⟩ := hbaOk
      exact hba
  | objectPropertyAtom p a1 a2 =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hbaOk
    rcases hbaOk with ⟨rfl, ax, haxMem, haxOk⟩ | ⟨rfl, ax, haxMem, haxOk⟩
    · cases ax with
      | objectPropertyDomain p' c' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at haxOk
        obtain ⟨rfl, rfl⟩ := haxOk
        exact hsat _ haxMem (σI v) (evalIArg i σI a2) hba
      | _ => simp at haxOk
    · cases ax with
      | objectPropertyRange p' c' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at haxOk
        obtain ⟨rfl, rfl⟩ := haxOk
        exact hsat _ haxMem (evalIArg i σI a1) (σI v) hba
      | _ => simp at haxOk
  | _ => simp at hbaOk

theorem isInertHeadObjPropRule_extend {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {namedInds : List IRI} {o : Ontology} {rules : List SWRLRule} {r : SWRLRule}
    {P : SWRLRule → Prop}
    (hinert : isInertHeadObjPropRule o rules r = true)
    (i : Interpretation dm) (hsatO : satisfies i o)
    (hsatOther : ∀ r' ∈ rules, P r' → r' ≠ r → satisfiesDLSafeRule bSem namedInds i r') :
    ∃ i' : Interpretation dm,
      (∀ a b, (∀ x, i'.classes a x → i'.classes b x) ↔ (∀ x, i.classes a x → i.classes b x)) ∧
      satisfies i' o ∧
      satisfiesDLSafeRule bSem namedInds i' r ∧
      ∀ r' ∈ rules, P r' → r' ≠ r → satisfiesDLSafeRule bSem namedInds i' r' := by
  unfold isInertHeadObjPropRule at hinert
  cases hhead : r.head with
  | nil => rw [hhead] at hinert; simp at hinert
  | cons h0 htl =>
    cases htl with
    | cons _ _ => rw [hhead] at hinert; simp at hinert
    | nil =>
      cases h0 with
      | objectPropertyAtom rp a1 a2 =>
        cases rp with
        | inverse _ => rw [hhead] at hinert; simp at hinert
        | named s =>
          cases a1 with
          | ind _ => rw [hhead] at hinert; simp at hinert
          | var vx =>
            cases a2 with
            | ind _ => rw [hhead] at hinert; simp at hinert
            | var vz =>
              rw [hhead] at hinert
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false,
                List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hinert
              obtain ⟨⟨⟨⟨hsTop, hsBot⟩, hbodyNoS⟩, hotherNoS⟩, hontOk⟩ := hinert
              let extra : i.Object → i.Object → Prop := fun x z =>
                ∃ σI σD, (∀ v ∈ r.iVars, ∃ a ∈ namedInds, σI v = i.individuals (.named a)) ∧
                  (∀ ba ∈ r.body, atomHolds bSem i σI σD ba) ∧
                  σI vx = x ∧ σI vz = z
              let i' := extendObjProp i s hsTop hsBot extra
              refine ⟨i', fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
              · intro ax hax
                rcases hontOk ax hax with hnoS | hspecial
                · exact (axiomHolds_extendObjProp_of_not_mentions i hsTop hsBot extra hnoS).mpr (hsatO ax hax)
                · cases ax with
                  | objectPropertyDomain rp' d =>
                    cases rp' with
                    | inverse _ => simp at hspecial
                    | named s' =>
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hspecial
                      obtain ⟨⟨rfl, hdNoS⟩, hdomImp⟩ := hspecial
                      intro x y hxy
                      rw [classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra d hdNoS]
                      simp only [objectHolds, i', extendObjProp, ↓reduceIte] at hxy
                      rcases hxy with hOld | ⟨σI, σD, _, hbody, rfl, _⟩
                      · exact hsatO _ hax x y hOld
                      · exact bodyImpliesClass_sound bSem hsatO σI σD hbody hdomImp
                  | objectPropertyRange rp' d =>
                    cases rp' with
                    | inverse _ => simp at hspecial
                    | named s' =>
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hspecial
                      obtain ⟨⟨rfl, hdNoS⟩, hrngImp⟩ := hspecial
                      intro x y hxy
                      rw [classHolds_extendObjProp_of_not_mentions i hsTop hsBot extra d hdNoS]
                      simp only [objectHolds, i', extendObjProp, ↓reduceIte] at hxy
                      rcases hxy with hOld | ⟨σI, σD, _, hbody, _, rfl⟩
                      · exact hsatO _ hax x y hOld
                      · exact bodyImpliesClass_sound bSem hsatO σI σD hbody hrngImp
                  | objectAssertion rp' a b =>
                    cases rp' with
                    | inverse _ => simp at hspecial
                    | named s' =>
                      simp only [beq_iff_eq] at hspecial; subst hspecial
                      simp only [axiomHolds, objectHolds, i', extendObjProp, ↓reduceIte]
                      exact Or.inl (hsatO _ hax)
                  | _ => simp at hspecial
              · intro σI σD hsafe hbody ha haMem
                rw [hhead] at haMem
                have hha := List.mem_singleton.mp haMem; subst hha
                simp only [atomHolds, evalIArg, objectHolds, i', extendObjProp, ↓reduceIte]
                refine Or.inr ⟨σI, σD, hsafe, fun ba hba => ?_, rfl, rfl⟩
                have hno : atomHasObjProp s ba = false := Bool.eq_false_iff.mpr (hbodyNoS ba hba)
                exact (atomHolds_extendObjProp_of_not_mentions bSem hbSem i hsTop hsBot extra σI σD hno).mp (hbody ba hba)
              · intro r' hr' hP hrr
                have hnoR : ruleHasObjProp s r' = false := by
                  rcases hotherNoS r' hr' with hEq | hno
                  · exact absurd hEq hrr
                  · exact hno
                simp only [ruleHasObjProp, Bool.or_eq_false_iff, List.any_eq_false] at hnoR
                intro σI σD hsafe hbody ha haMem
                have haNo : atomHasObjProp s ha = false := Bool.eq_false_iff.mpr (hnoR.2 ha haMem)
                rw [atomHolds_extendObjProp_of_not_mentions bSem hbSem i hsTop hsBot extra σI σD haNo]
                refine hsatOther r' hr' hP hrr σI σD hsafe (fun ba hba => ?_) ha haMem
                have hbNo : atomHasObjProp s ba = false := Bool.eq_false_iff.mpr (hnoR.1 ba hba)
                exact (atomHolds_extendObjProp_of_not_mentions bSem hbSem i hsTop hsBot extra σI σD hbNo).mp (hbody ba hba)
      | _ => rw [hhead] at hinert; simp at hinert

/-- A rule that does not mention `s` holds after extending `s` exactly when it held before. -/
theorem satisfiesDLSafeRule_extendObjProp_of_not_mentions {dm : DatatypeMap}
    (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {namedInds : List IRI} (i : Interpretation dm) {s : IRI} (hsTop : s ≠ topObjectProperty)
    (hsBot : s ≠ bottomObjectProperty) (extra : i.Object → i.Object → Prop) {r : SWRLRule}
    (hr : ruleHasObjProp s r = false) :
    satisfiesDLSafeRule bSem namedInds (extendObjProp i s hsTop hsBot extra) r ↔
      satisfiesDLSafeRule bSem namedInds i r := by
  simp only [ruleHasObjProp, Bool.or_eq_false_iff, List.any_eq_false] at hr
  have hat := fun σI σD {a : SWRLAtom} (h : atomHasObjProp s a = false) =>
    atomHolds_extendObjProp_of_not_mentions bSem hbSem i hsTop hsBot extra σI σD h
  constructor
  · intro h σI σD hsafe hbody ha haMem
    have haNo : atomHasObjProp s ha = false := Bool.eq_false_iff.mpr (hr.2 ha haMem)
    refine (hat σI σD haNo).mp (h σI σD hsafe (fun ba hba => ?_) ha haMem)
    exact (hat σI σD (Bool.eq_false_iff.mpr (hr.1 ba hba))).mpr (hbody ba hba)
  · intro h σI σD hsafe hbody ha haMem
    have haNo : atomHasObjProp s ha = false := Bool.eq_false_iff.mpr (hr.2 ha haMem)
    refine (hat σI σD haNo).mpr (h σI σD hsafe (fun ba hba => ?_) ha haMem)
    exact (hat σI σD (Bool.eq_false_iff.mpr (hr.1 ba hba))).mp (hbody ba hba)

theorem dropInertHeadObjPropRules_models_extend {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {namedInds : List IRI} {o : Ontology} {rules : List SWRLRule}
    (i : Interpretation dm) (hsatO : satisfies i o)
    (hsatKeep : ∀ r ∈ dropInertHeadObjPropRules o rules, satisfiesDLSafeRule bSem namedInds i r) :
    ∃ i' : Interpretation dm,
      (∀ a b, (∀ x, i'.classes a x → i'.classes b x) ↔ (∀ x, i.classes a x → i.classes b x)) ∧
      satisfies i' o ∧
      ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i' r := by
  have hstep : ∀ (todo : List SWRLRule),
      (∀ r ∈ todo, r ∈ rules ∧ isInertHeadObjPropRule o rules r = true) →
      ∀ (j : Interpretation dm), satisfies j o →
        (∀ r ∈ rules, r ∉ todo → satisfiesDLSafeRule bSem namedInds j r) →
        ∃ j' : Interpretation dm,
          (∀ a b, (∀ x, j'.classes a x → j'.classes b x) ↔ (∀ x, j.classes a x → j.classes b x)) ∧
          satisfies j' o ∧ ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds j' r := by
    intro todo
    induction todo with
    | nil => intro _ j hjO hjR; exact ⟨j, fun _ _ => Iff.rfl, hjO, fun r hr => hjR r hr List.not_mem_nil⟩
    | cons r0 rest ih =>
      intro htodo j hjO hjR
      obtain ⟨_, hr0Inert⟩ := htodo r0 (List.mem_cons_self ..)
      have hrest : ∀ r ∈ rest, r ∈ rules ∧ isInertHeadObjPropRule o rules r = true :=
        fun r hr => htodo r (List.mem_cons_of_mem _ hr)
      obtain ⟨j1, hj1Cls, hj1O, hj1r0, hj1Other⟩ :=
        isInertHeadObjPropRule_extend bSem hbSem (P := fun r => r ∉ rest) hr0Inert j hjO
          (fun r' hr' hnotRest hne => hjR r' hr' (fun hm =>
            (List.mem_cons.mp hm).elim hne hnotRest))
      obtain ⟨j2, hj2Cls, hj2O, hj2All⟩ := ih hrest j1 hj1O (fun r' hr' hnotRest =>
        if hEq : r' = r0 then hEq ▸ hj1r0 else hj1Other r' hr' hnotRest hEq)
      exact ⟨j2, fun a b => (hj2Cls a b).trans (hj1Cls a b), hj2O, hj2All⟩
  let dropped := rules.filter (isInertHeadObjPropRule o rules)
  refine hstep dropped (fun r hr => ?_) i hsatO (fun r hr hnot => ?_)
  · exact List.mem_filter.mp hr
  · apply hsatKeep r
    refine List.mem_filter.mpr ⟨hr, ?_⟩
    cases hi : isInertHeadObjPropRule o rules r with
    | false => rfl
    | true => exact absurd (List.mem_filter.mpr ⟨hr, hi⟩) hnot

theorem Interpretation.withAnonymous_self' {dm : DatatypeMap} (i : Interpretation dm) :
    i.withAnonymous (fun d l => i.individuals (.anonymous d l)) = i := by
  cases i
  simp only [Interpretation.withAnonymous]
  congr 1
  funext ind
  cases ind <;> rfl

/-- Dropping inert head-object-property rules preserves satisfiability under any datatype map
    and built-in semantics invariant under `extendObjProp`. -/
theorem dropInertHeadObjPropRules_sat_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {namedInds : List IRI} {o : Ontology} {rules : List SWRLRule} :
    SatisfiableWithRules dm bSem namedInds o rules ↔
    SatisfiableWithRules dm bSem namedInds o (dropInertHeadObjPropRules o rules) := by
  constructor
  · rintro ⟨i, assign, hsatO, hsatAll⟩
    exact ⟨i, assign, hsatO, fun r hr => hsatAll r (List.mem_filter.mp hr).1⟩
  · rintro ⟨i, assign, hsatO, hsatKeep⟩
    obtain ⟨i', _, hsatO', hsatAll'⟩ :=
      dropInertHeadObjPropRules_models_extend bSem hbSem (i.withAnonymous assign) hsatO hsatKeep
    exact ⟨i', fun d l => i'.individuals (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hsatO',
      by rw [Interpretation.withAnonymous_self']; exact hsatAll'⟩

theorem dropInertHeadObjPropRules_entails_subClass_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (hbSem : ∀ (i : Interpretation dm) s hsTop hsBot extra b xs,
      bSem (extendObjProp i s hsTop hsBot extra) b xs ↔ bSem i b xs)
    {namedInds : List IRI} {o : Ontology} {rules : List SWRLRule} {a b : IRI} :
    EntailsWithRules dm bSem namedInds o rules [.subClassOf (.named a) (.named b)] ↔
    EntailsWithRules dm bSem namedInds o (dropInertHeadObjPropRules o rules) [.subClassOf (.named a) (.named b)] := by
  constructor
  · intro h i ⟨assign, hsatO, hsatKeep⟩
    obtain ⟨i', hCls, hsatO', hsatAll'⟩ :=
      dropInertHeadObjPropRules_models_extend bSem hbSem (i.withAnonymous assign) hsatO hsatKeep
    have hax := h i' ⟨fun d l => i'.individuals (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hsatO',
      by rw [Interpretation.withAnonymous_self']; exact hsatAll'⟩
    obtain ⟨assign', hax'⟩ := hax
    have hsub := hax' (.subClassOf (.named a) (.named b)) (List.mem_singleton_self _)
    refine ⟨assign, fun ax hmem => ?_⟩
    have hEq := List.mem_singleton.mp hmem; subst hEq
    exact (hCls a b).mp hsub
  · intro h i ⟨assign, hsatO, hsatAll⟩
    exact h i ⟨assign, hsatO, fun r hr => hsatAll r (List.mem_filter.mp hr).1⟩

section GroundCheckSoundness

variable (m : SROIQDModel) (defs : Normalize.DatatypeDefs)
  (hlit : defs.lookup literalDatatype = none)
  (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none)

private theorem mapM_some_eq_map {α : Type} {f : α → Option Bool} :
    ∀ {xs : List α} {bs : List Bool}, xs.mapM f = some bs →
      bs = xs.map (fun x => (f x).getD false) ∧ ∀ x ∈ xs, f x = some ((f x).getD false)
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, bs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_some_eq_map hbs
    exact ⟨by rw [List.map_cons, ← h1, hb]; rfl,
      List.forall_mem_cons.mpr ⟨by rw [hb]; rfl, h2⟩⟩

private theorem countAtLeast_iff {α : Type} (xs : List α) (hx : xs.Nodup) (test : α → Bool)
    (P : α → Prop) (hP : ∀ x, P x ↔ x ∈ xs ∧ test x = true) (n : Nat) :
    n ≤ (xs.filter test).length ↔ AtLeast n P := by
  constructor
  · intro h
    refine ⟨(xs.filter test).take n, List.length_take_of_le h,
      ((List.take_sublist ..).nodup (List.filter_sublist.nodup hx)), ?_⟩
    exact fun _ hm => (hP _).mpr (List.mem_filter.mp (List.mem_of_mem_take hm))
  · rintro ⟨ys, hlen, hy, hp⟩
    rw [← hlen]
    exact hy.length_le_of_subset fun a ha => List.mem_filter.mpr ((hP a).mp (hp a ha))

private theorem mem_worlds (g : Sabrina.RoleChains.Graph) (y : g.World) : y ∈ g.worlds :=
  List.mem_finRange y

private theorem worlds_nodup (g : Sabrina.RoleChains.Graph) : g.worlds.Nodup :=
  List.nodup_finRange _

private theorem roleEdge_iff {r : ObjectProperty}
    (h : (atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty) = false)
    (x y : m.graph.World) :
    roleEdge m r x y = true ↔ objectHolds (modelInterp m defs hlit hbi) r x y := by
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  cases r <;> simp_all [roleEdge, objectHolds, atomRoleIRI]

/-- What the flags of the successors say about `C` at them. -/
private theorem succFlags_spec {r : ObjectProperty} {w : m.graph.World}
    {f : m.graph.World → Option Bool} {dflt : Bool} {bs : List Bool} {P : m.graph.World → Prop}
    (hf : ∀ y b, f y = some b → (b = true ↔ P y)) (h : succFlags m r w f dflt = some bs) :
    ∃ t : m.graph.World → Bool, bs = m.graph.worlds.map t ∧
      ∀ y, (objectHolds (modelInterp m defs hlit hbi) r w y → (t y = true ↔ P y)) ∧
        (¬ objectHolds (modelInterp m defs hlit hbi) r w y → t y = dflt) := by
  unfold succFlags at h
  split at h
  · cases h
  rename_i hr
  obtain ⟨h1, h2⟩ := mapM_some_eq_map h
  refine ⟨_, h1, fun y => ?_⟩
  have hy := h2 y (mem_worlds _ y)
  rw [← roleEdge_iff m defs hlit hbi (Bool.eq_false_iff.mpr hr)]
  refine ⟨fun he => ?_, fun he => ?_⟩
  · simp only [he, ↓reduceIte] at hy ⊢
    exact hf y _ hy
  · simp [he]

private theorem succFlags_count {r : ObjectProperty} {w : m.graph.World}
    {f : m.graph.World → Option Bool} {bs : List Bool} {P : m.graph.World → Prop}
    (hf : ∀ y b, f y = some b → (b = true ↔ P y)) (h : succFlags m r w f false = some bs)
    (n : Nat) : n ≤ (bs.filter id).length ↔
      AtLeast n (fun y => objectHolds (modelInterp m defs hlit hbi) r w y ∧ P y) := by
  obtain ⟨t, rfl, ht⟩ := succFlags_spec m defs hlit hbi hf h
  have hl : ((m.graph.worlds.map t).filter id).length = (m.graph.worlds.filter t).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hl]
  refine countAtLeast_iff _ (worlds_nodup _) t _ (fun y => ?_) n
  simp only [mem_worlds, true_and]
  by_cases he : objectHolds (modelInterp m defs hlit hbi) r w y
  · simp only [he, true_and]; exact ((ht y).1 he).symm
  · simp [he, (ht y).2 he]

private theorem countValues_iff {w : m.graph.World} {dp : IRI} {dr : DataRange} {k : Nat}
    (h : countValues m w dp dr = some k) (n : Nat) : n ≤ k ↔
      AtLeast n (fun y => (modelInterp m defs hlit hbi).dataProperties dp w y ∧
        dataHolds (modelInterp m defs hlit hbi) y dr) := by
  unfold countValues at h
  split at h
  · cases h
  rename_i h0
  obtain ⟨comp, -, rfl⟩ := Option.map_eq_some_iff.mp h
  have ⟨h1, h2⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using h0
  have hinj : ∀ a b : Value, some a = some b → a = b := fun _ _ h => Option.some.inj h
  have hl : ((m.dataValues dp w).filter comp.holds).length =
      (((m.dataValues dp w).map some).filter fun y => y.any comp.holds).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hl]
  have hnd : ((m.dataValues dp w).map some).Nodup :=
    List.pairwise_map.mpr ((nodup_eraseDups_list _).imp fun hne he => hne (hinj _ _ he))
  refine countAtLeast_iff _ hnd _ _ (fun y => ?_) n
  simp only [List.mem_map, mem_dataValues_iff]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨v, rfl, hedge⟩ : ∃ v, y = some v ∧ m.hasDataEdge dp w v = true := by
      simpa [h1, h2] using hp
    exact ⟨⟨v, hedge, rfl⟩, (comp.holds_iff (modelInterp m defs hlit hbi) v).mpr hd⟩
  · rintro ⟨⟨v, hedge, rfl⟩, hc⟩
    exact ⟨by simpa [h1, h2] using hedge, (comp.holds_iff (modelInterp m defs hlit hbi) v).mp hc⟩

private theorem evalClassExprInModel_sound :
    ∀ (c : ClassExpr) (w : m.graph.World) (b : Bool), evalClassExprInModel m w c = some b →
      (b = true ↔ classHolds (modelInterp m defs hlit hbi) w c)
  | .named c, w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h1 : c = thing
    · subst h1; simp at h; subst h; simp [classHolds]
    · by_cases h2 : c = nothing
      · subst h2; simp [h1] at h; subst h; simp [classHolds, h1]
      · have h1' : (c == thing) = false := by simpa using h1
        have h2' : (c == nothing) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [classHolds, h1, h2]
  | .complement c, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := evalClassExprInModel_sound c w b' hb'
    simp only [classHolds, ← ih]; cases b' <;> simp
  | .intersection c d, w, b, h => by
    simp only [evalClassExprInModel] at h
    cases hc : evalClassExprInModel m w c with
    | none => simp [hc] at h
    | some bc =>
      cases hd : evalClassExprInModel m w d with
      | none => simp [hc, hd] at h
      | some bd =>
        simp [hc, hd] at h; subst h
        simp only [classHolds, ← evalClassExprInModel_sound c w bc hc,
          ← evalClassExprInModel_sound d w bd hd, Bool.and_eq_true]
  | .union c d, w, b, h => by
    simp only [evalClassExprInModel] at h
    cases hc : evalClassExprInModel m w c with
    | none => simp [hc] at h
    | some bc =>
      cases hd : evalClassExprInModel m w d with
      | none => simp [hc, hd] at h
      | some bd =>
        simp [hc, hd] at h; subst h
        simp only [classHolds, ← evalClassExprInModel_sound c w bc hc,
          ← evalClassExprInModel_sound d w bd hd, Bool.or_eq_true]
  | .oneOf inds, w, b, h => by
    simp only [evalClassExprInModel, Option.some.injEq] at h
    subst h; simp [classHolds, List.any_eq_true]
  | .objectValue (.named r) ind, w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h1 : r = topObjectProperty
    · subst h1; simp at h; subst h; simp [classHolds, objectHolds]
    · by_cases h2 : r = bottomObjectProperty
      · subst h2; simp [h1] at h; subst h; simp [classHolds, h1, objectHolds]
      · have h1' : (r == topObjectProperty) = false := by simpa using h1
        have h2' : (r == bottomObjectProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [classHolds, objectHolds, h1, h2]
  | .objectValue (.inverse r) ind, w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h1 : r = topObjectProperty
    · subst h1; simp at h; subst h; simp [classHolds, objectHolds]
    · by_cases h2 : r = bottomObjectProperty
      · subst h2; simp [h1] at h; subst h; simp [classHolds, h1, objectHolds]
      · have h1' : (r == topObjectProperty) = false := by simpa using h1
        have h2' : (r == bottomObjectProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [classHolds, objectHolds, h1, h2]
  | .objectSelf (.named r), w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h1 : r = topObjectProperty
    · subst h1; simp at h; subst h; simp [classHolds, objectHolds]
    · by_cases h2 : r = bottomObjectProperty
      · subst h2; simp [h1] at h; subst h; simp [classHolds, h1, objectHolds]
      · have h1' : (r == topObjectProperty) = false := by simpa using h1
        have h2' : (r == bottomObjectProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [classHolds, objectHolds, h1, h2]
  | .objectSelf (.inverse r), w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h1 : r = topObjectProperty
    · subst h1; simp at h; subst h; simp [classHolds, objectHolds]
    · by_cases h2 : r = bottomObjectProperty
      · subst h2; simp [h1] at h; subst h; simp [classHolds, h1, objectHolds]
      · have h1' : (r == topObjectProperty) = false := by simpa using h1
        have h2' : (r == bottomObjectProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [classHolds, objectHolds, h1, h2]
  | .dataValue dp l, w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h1 : dp = topDataProperty
    · subst h1; simp at h; subst h; simp [classHolds]
    · by_cases h2 : dp = bottomDataProperty
      · subst h2; simp [h1] at h; subst h; simp [classHolds, h1]
      · have h1' : (dp == topDataProperty) = false := by simpa using h1
        have h2' : (dp == bottomDataProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [classHolds, h1, h2, hv]
  | .dataSome dp dr, w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h0 : (dp == topDataProperty || dp == bottomDataProperty) = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨comp, _, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨h1, h2⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
        simpa [Bool.or_eq_true, beq_iff_eq, not_or] using h0
      simp only [classHolds, List.any_eq_true, mem_dataValues_iff, h1, h2, ↓reduceIte]
      constructor
      · rintro ⟨v, hedge, hcomp⟩
        exact ⟨some v, ⟨v, rfl, hedge⟩, (comp.holds_iff (modelInterp m defs hlit hbi) v).mp hcomp⟩
      · rintro ⟨y, ⟨v, rfl, hedge⟩, hdata⟩
        exact ⟨v, hedge, (comp.holds_iff (modelInterp m defs hlit hbi) v).mpr hdata⟩
  | .dataAll dp dr, w, b, h => by
    simp only [evalClassExprInModel] at h
    by_cases h0 : (dp == topDataProperty || dp == bottomDataProperty) = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨comp, _, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨h1, h2⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
        simpa [Bool.or_eq_true, beq_iff_eq, not_or] using h0
      simp only [classHolds, List.all_eq_true, mem_dataValues_iff, h1, h2, ↓reduceIte]
      constructor
      · rintro hall y ⟨v, rfl, hedge⟩
        exact (comp.holds_iff (modelInterp m defs hlit hbi) v).mp (hall v hedge)
      · intro hall v hedge
        exact (comp.holds_iff (modelInterp m defs hlit hbi) v).mpr (hall _ ⟨v, rfl, hedge⟩)
  | .dataMin n dp dr, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [decide_eq_true_eq, classHolds]
    exact countValues_iff m defs hlit hbi hk n
  | .dataMax n dp dr, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, classHolds]
    exact not_congr (countValues_iff m defs hlit hbi hk (n + 1))
  | .dataExact n dp dr, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      classHolds]
    exact and_congr (countValues_iff m defs hlit hbi hk n)
      (not_congr (countValues_iff m defs hlit hbi hk (n + 1)))
  | .objectSome r c, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, rfl, ht⟩ := succFlags_spec m defs hlit hbi
      (fun y b hb => evalClassExprInModel_sound c y b hb) hbs
    simp only [List.any_map, List.any_eq_true, Function.comp, id, classHolds]
    constructor
    · rintro ⟨y, -, hy⟩
      by_cases he : objectHolds (modelInterp m defs hlit hbi) r w y
      · exact ⟨y, he, ((ht y).1 he).mp hy⟩
      · rw [(ht y).2 he] at hy; cases hy
    · rintro ⟨y, he, hy⟩
      exact ⟨y, mem_worlds _ y, ((ht y).1 he).mpr hy⟩
  | .objectAll r c, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨t, rfl, ht⟩ := succFlags_spec m defs hlit hbi
      (fun y b hb => evalClassExprInModel_sound c y b hb) hbs
    simp only [List.all_map, List.all_eq_true, Function.comp, id, classHolds]
    constructor
    · exact fun hall y he => ((ht y).1 he).mp (hall y (mem_worlds _ y))
    · intro hall y _
      by_cases he : objectHolds (modelInterp m defs hlit hbi) r w y
      · exact ((ht y).1 he).mpr (hall y he)
      · exact (ht y).2 he
  | .objectMin n r c, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [decide_eq_true_eq, classHolds]
    exact succFlags_count m defs hlit hbi (fun y b hb => evalClassExprInModel_sound c y b hb) hbs n
  | .objectMax n r c, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, classHolds]
    exact not_congr (succFlags_count m defs hlit hbi
      (fun y b hb => evalClassExprInModel_sound c y b hb) hbs (n + 1))
  | .objectExact n r c, w, b, h => by
    simp only [evalClassExprInModel] at h
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    have hc := succFlags_count m defs hlit hbi
      (fun y b hb => evalClassExprInModel_sound c y b hb) hbs
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      classHolds]
    exact and_congr (hc n) (not_congr (hc (n + 1)))

private theorem evalGroundAtomInModel_sound (bSem : BuiltinSemantics datatypeMap)
    (σI : IRI → (modelInterp m defs hlit hbi).Object) (σD : IRI → (modelInterp m defs hlit hbi).Data) :
    ∀ (a : SWRLAtom) (b : Bool), evalGroundAtomInModel m a = some b →
      (b = true ↔ atomHolds bSem (modelInterp m defs hlit hbi) σI σD a)
  | .classAtom c (.ind x), b, h => by
    simp only [evalGroundAtomInModel] at h
    exact evalClassExprInModel_sound m defs hlit hbi c _ b h
  | .objectPropertyAtom (.named r) (.ind x) (.ind y), b, h => by
    simp only [evalGroundAtomInModel] at h
    by_cases h1 : r = topObjectProperty
    · subst h1; simp at h; subst h; simp [atomHolds, objectHolds]
    · by_cases h2 : r = bottomObjectProperty
      · subst h2; simp [h1] at h; subst h; simp [atomHolds, objectHolds, h1]
      · have h1' : (r == topObjectProperty) = false := by simpa using h1
        have h2' : (r == bottomObjectProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [atomHolds, objectHolds, evalIArg, h1, h2]
  | .objectPropertyAtom (.inverse r) (.ind x) (.ind y), b, h => by
    simp only [evalGroundAtomInModel] at h
    by_cases h1 : r = topObjectProperty
    · subst h1; simp at h; subst h; simp [atomHolds, objectHolds]
    · by_cases h2 : r = bottomObjectProperty
      · subst h2; simp [h1] at h; subst h; simp [atomHolds, objectHolds, h1]
      · have h1' : (r == topObjectProperty) = false := by simpa using h1
        have h2' : (r == bottomObjectProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; simp [atomHolds, objectHolds, evalIArg, h1, h2]
  | .dataPropertyAtom p (.ind x) (.lit l), b, h => by
    simp only [evalGroundAtomInModel] at h
    by_cases h1 : p = topDataProperty
    · subst h1; simp at h; subst h; simp [atomHolds]
    · by_cases h2 : p = bottomDataProperty
      · subst h2; simp [h1] at h; subst h; simp [atomHolds, h1]
      · have h1' : (p == topDataProperty) = false := by simpa using h1
        have h2' : (p == bottomDataProperty) = false := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [atomHolds, evalIArg, evalDArg, h1, h2, hv]
  | .sameIndividualAtom (.ind x) (.ind y), b, h => by
    simp only [evalGroundAtomInModel, Option.some.injEq] at h
    subst h; simp [atomHolds, evalIArg]
  | .differentIndividualsAtom (.ind x) (.ind y), b, h => by
    simp only [evalGroundAtomInModel, Option.some.injEq] at h
    subst h; simp [atomHolds, evalIArg]
  | .classAtom _ (.var _), _, h | .dataRangeAtom .., _, h
  | .objectPropertyAtom (.named _) (.var _) _, _, h
  | .objectPropertyAtom (.named _) (.ind _) (.var _), _, h
  | .objectPropertyAtom (.inverse _) (.var _) _, _, h
  | .objectPropertyAtom (.inverse _) (.ind _) (.var _), _, h
  | .dataPropertyAtom _ (.var _) _, _, h | .dataPropertyAtom _ (.ind _) (.var _), _, h
  | .sameIndividualAtom (.var _) _, _, h | .sameIndividualAtom (.ind _) (.var _), _, h
  | .differentIndividualsAtom (.var _) _, _, h
  | .differentIndividualsAtom (.ind _) (.var _), _, h | .builtinAtom .., _, h => by
    simp [evalGroundAtomInModel] at h

/-- An edge of an ordinary role leaves `x` in the graph. -/
private theorem hasOut_of_edge {p : IRI} {x y : m.graph.World}
    (h : (modelInterp m defs hlit hbi).objectProperties p x y) :
    (p == topObjectProperty || (p != bottomObjectProperty &&
      m.graph.edges.any fun (ep, src, _) => ep == p && src == x)) = true := by
  by_cases h1 : p = topObjectProperty
  · simp [h1]
  · by_cases h2 : p = bottomObjectProperty
    · subst h2; simp [h1] at h
    · simp only [h1, h2, ↓reduceIte] at h
      have hm : (p, x, y) ∈ m.graph.edges := List.contains_iff_mem.mp h
      simp only [Bool.or_eq_true, beq_iff_eq, h1, false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        h2, not_false_eq_true, true_and, List.any_eq_true]
      exact ⟨(p, x, y), hm, by simp⟩

private theorem hasIn_of_edge {p : IRI} {x y : m.graph.World}
    (h : (modelInterp m defs hlit hbi).objectProperties p x y) :
    (p == topObjectProperty || (p != bottomObjectProperty &&
      m.graph.edges.any fun (ep, _, dst) => ep == p && dst == y)) = true := by
  by_cases h1 : p = topObjectProperty
  · simp [h1]
  · by_cases h2 : p = bottomObjectProperty
    · subst h2; simp [h1] at h
    · simp only [h1, h2, ↓reduceIte] at h
      have hm : (p, x, y) ∈ m.graph.edges := List.contains_iff_mem.mp h
      simp only [Bool.or_eq_true, beq_iff_eq, h1, false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        h2, not_false_eq_true, true_and, List.any_eq_true]
      exact ⟨(p, x, y), hm, by simp⟩

private theorem direct_of_edge {p : IRI} {x y : m.graph.World}
    (h : (modelInterp m defs hlit hbi).objectProperties p x y) :
    (p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p x y)) = true := by
  by_cases h1 : p = topObjectProperty
  · simp [h1]
  · by_cases h2 : p = bottomObjectProperty
    · subst h2; simp [h1] at h
    · simp only [h1, h2, ↓reduceIte] at h
      simp [h1, h2, h]

/-- The candidate filter drops no individual that a satisfying assignment of the body uses. -/
private theorem mem_candidateIndsForVar (bSem : BuiltinSemantics datatypeMap)
    {namedInds : List IRI} {body : List SWRLAtom} {v a : IRI}
    (σI : IRI → (modelInterp m defs hlit hbi).Object) (σD : IRI → (modelInterp m defs hlit hbi).Data)
    (ha : a ∈ namedInds) (hσ : σI v = m.nomVal a)
    (hbody : ∀ x ∈ body, atomHolds bSem (modelInterp m defs hlit hbi) σI σD x) :
    a ∈ candidateIndsForVar m namedInds body v := by
  unfold candidateIndsForVar
  refine List.mem_filter.mpr ⟨ha, List.all_eq_true.mpr fun atom hat => ?_⟩
  have hh := hbody atom hat
  have hw : m.indVal (.named a) = m.nomVal a := rfl
  rcases atom with ⟨c, x⟩ | ⟨_, _⟩ | ⟨r, x, y⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · cases x with
    | ind _ => rfl
    | var u =>
      simp only
      by_cases hu : u = v
      · subst hu
        simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hw]
        intro hf
        have := (evalClassExprInModel_sound m defs hlit hbi c _ false hf).mpr
        simp only [atomHolds, evalIArg, hσ] at hh
        exact absurd (this hh) (by simp)
      · simp [hu]
  · rfl
  · cases r with
    | named p =>
      cases x with
      | var u1 =>
        cases y with
        | var u2 =>
          simp only [atomHolds, evalIArg, objectHolds] at hh
          simp only [Bool.and_eq_true]
          constructor
          · by_cases hu : u1 = v
            · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
              rw [hσ] at hh; exact hasOut_of_edge m defs hlit hbi hh
            · simp [hu]
          · by_cases hu : u2 = v
            · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
              rw [hσ] at hh; exact hasIn_of_edge m defs hlit hbi hh
            · simp [hu]
        | ind b =>
          simp only [atomHolds, evalIArg, objectHolds] at hh
          by_cases hu : u1 = v
          · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
            rw [hσ] at hh; exact direct_of_edge m defs hlit hbi hh
          · simp [hu]
      | ind b =>
        cases y with
        | var u =>
          simp only [atomHolds, evalIArg, objectHolds] at hh
          by_cases hu : u = v
          · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
            rw [hσ] at hh; exact direct_of_edge m defs hlit hbi hh
          · simp [hu]
        | ind _ => rfl
    | inverse p =>
      cases x with
      | var u1 =>
        cases y with
        | var u2 =>
          simp only [atomHolds, evalIArg, objectHolds] at hh
          simp only [Bool.and_eq_true]
          constructor
          · by_cases hu : u1 = v
            · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
              rw [hσ] at hh; exact hasIn_of_edge m defs hlit hbi hh
            · simp [hu]
          · by_cases hu : u2 = v
            · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
              rw [hσ] at hh; exact hasOut_of_edge m defs hlit hbi hh
            · simp [hu]
        | ind b =>
          simp only [atomHolds, evalIArg, objectHolds] at hh
          by_cases hu : u1 = v
          · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
            rw [hσ] at hh; exact direct_of_edge m defs hlit hbi hh
          · simp [hu]
      | ind b =>
        cases y with
        | var u =>
          simp only [atomHolds, evalIArg, objectHolds] at hh
          by_cases hu : u = v
          · subst hu; simp only [beq_self_eq_true, ↓reduceIte, hw]
            rw [hσ] at hh; exact direct_of_edge m defs hlit hbi hh
          · simp [hu]
        | ind _ => rfl
  all_goals rfl

private theorem mem_filteredVarAssignments {namedInds : List IRI} {body : List SWRLAtom}
    (f : IRI → IRI) : ∀ (vars : List IRI),
    (∀ v ∈ vars, f v ∈ candidateIndsForVar m namedInds body v) →
    vars.map (fun v => (v, f v)) ∈ filteredVarAssignments m namedInds body vars
  | [], _ => by simp [filteredVarAssignments]
  | v :: vs, h => by
    have hv := h v (List.mem_cons_self ..)
    have hrest := mem_filteredVarAssignments f vs (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hne : (candidateIndsForVar m namedInds body v).isEmpty = false := by
      cases hc : candidateIndsForVar m namedInds body v with
      | nil => rw [hc] at hv; cases hv
      | cons => rfl
    simp only [filteredVarAssignments, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons]
    exact List.mem_flatMap.mpr ⟨f v, hv, List.mem_map.mpr ⟨_, hrest, rfl⟩⟩

private theorem lookup_map_pairs (f : IRI → IRI) (v : IRI) : ∀ vars : List IRI,
    ((vars.map fun u => (u, f u)).map fun (u, a) => (u, Individual.named a)).lookup v =
      if v ∈ vars then some (.named (f v)) else none
  | [] => by simp
  | u :: us => by
    by_cases h : v = u
    · subst h; simp
    · have hb : (v == u) = false := by simpa using h
      have ih := lookup_map_pairs f v us
      simp only [List.map_map] at ih
      simp only [List.map_cons, List.map_map, List.mem_cons, h, false_or]
      unfold List.lookup
      simp only [hb]
      exact ih

private theorem groundBodyStatus_false :
    ∀ body, groundBodyStatus (evalGroundAtomInModel m) body = some false → ∃ b ∈ body, evalGroundAtomInModel m b = some false
  | [], h => by simp [groundBodyStatus] at h
  | b :: bs, h => by
    simp only [groundBodyStatus] at h
    cases he : evalGroundAtomInModel m b with
    | none =>
      simp only [he] at h
      by_cases hr : groundBodyStatus (evalGroundAtomInModel m) bs = some false
      · obtain ⟨x, hx, hxf⟩ := groundBodyStatus_false bs hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxf⟩
      · simp [hr] at h
    | some bb =>
      cases bb with
      | false => exact ⟨b, List.mem_cons_self .., he⟩
      | true =>
        simp only [he] at h
        obtain ⟨x, hx, hxf⟩ := groundBodyStatus_false bs h
        exact ⟨x, List.mem_cons_of_mem _ hx, hxf⟩

private theorem groundHeadStatus_ok :
    ∀ head, groundHeadStatus (evalGroundAtomInModel m) head = .ok → ∀ h ∈ head, evalGroundAtomInModel m h = some true
  | [], _, h, hh => by cases hh
  | x :: xs, hs, h, hh => by
    simp only [groundHeadStatus] at hs
    cases he : evalGroundAtomInModel m x with
    | none => simp [he] at hs
    | some bb =>
      cases bb with
      | false => simp [he] at hs
      | true =>
        simp only [he] at hs
        rcases List.mem_cons.mp hh with rfl | hm
        · exact he
        · exact groundHeadStatus_ok xs hs h hm

private theorem scanInstances_full_ne {maxBatch : Nat} {r : SWRLRule} :
    ∀ envs acc acc', scanInstances (evalGroundAtomInModel m) maxBatch r envs acc = .full acc' → acc' ≠ []
  | [], _, _, h => by simp [scanInstances] at h
  | env :: envs, acc, acc', h => by
    simp only [scanInstances] at h
    cases hc : checkGroundRule (evalGroundAtomInModel m) (groundInstance r env) with
    | ok => simp only [hc] at h; exact scanInstances_full_ne envs acc acc' h
    | unknown => simp [hc] at h
    | violated =>
      simp only [hc] at h
      split at h
      · cases h; simp
      · exact scanInstances_full_ne envs _ acc' h

private theorem scanInstances_cont_nil {maxBatch : Nat} {r : SWRLRule} :
    ∀ envs acc, scanInstances (evalGroundAtomInModel m) maxBatch r envs acc = .cont [] →
      acc = [] ∧ ∀ env ∈ envs, checkGroundRule (evalGroundAtomInModel m) (groundInstance r env) = .ok
  | [], acc, h => by simp [scanInstances] at h; exact ⟨h, by simp⟩
  | env :: envs, acc, h => by
    simp only [scanInstances] at h
    cases hc : checkGroundRule (evalGroundAtomInModel m) (groundInstance r env) with
    | ok =>
      simp only [hc] at h
      obtain ⟨hacc, hall⟩ := scanInstances_cont_nil envs acc h
      refine ⟨hacc, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hm
      · exact hc
      · exact hall e hm
    | unknown => simp [hc] at h
    | violated =>
      simp only [hc] at h
      split at h
      · cases h
      · exact absurd (scanInstances_cont_nil envs _ h).1 (by simp)

theorem scanDataEnvs_full_ne {maxBatch : Nat} {r1 : SWRLRule} :
    ∀ envsD acc acc', scanDataEnvs m maxBatch r1 envsD acc = .full acc' → acc' ≠ []
  | [], _, _, h => by simp [scanDataEnvs] at h
  | envD :: rest, acc, acc', h => by
    simp only [scanDataEnvs] at h
    cases hc : DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD with
    | ok => simp only [hc] at h; exact scanDataEnvs_full_ne rest acc acc' h
    | unknown => simp [hc] at h
    | violated =>
      simp only [hc] at h
      cases hb : DataModelCheck.buildViolatedDataRules r1 envD with
      | none => simp [hb] at h
      | some grs =>
        simp only [hb] at h
        split at h
        · cases h
          intro hnil
          exact DataModelCheck.buildViolatedDataRules_ne_nil hb (List.append_eq_nil_iff.mp hnil).1
        · exact scanDataEnvs_full_ne rest (grs ++ acc) acc' h

theorem scanDataEnvs_cont_nil {maxBatch : Nat} {r1 : SWRLRule} :
    ∀ envsD acc, scanDataEnvs m maxBatch r1 envsD acc = .cont [] →
      acc = [] ∧ ∀ envD ∈ envsD,
        DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD = .ok
  | [], acc, h => by simp only [scanDataEnvs, ScanResult.cont.injEq] at h; exact ⟨h, by simp⟩
  | envD :: rest, acc, h => by
    simp only [scanDataEnvs] at h
    cases hc : DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD with
    | ok =>
      simp only [hc] at h
      obtain ⟨hacc, hall⟩ := scanDataEnvs_cont_nil rest acc h
      refine ⟨hacc, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hm
      · exact hc
      · exact hall e hm
    | unknown => simp [hc] at h
    | violated =>
      simp only [hc] at h
      cases hb : DataModelCheck.buildViolatedDataRules r1 envD with
      | none => simp [hb] at h
      | some grs =>
        simp only [hb] at h
        split at h
        · cases h
        · exact absurd (List.append_eq_nil_iff.mp (scanDataEnvs_cont_nil rest _ h).1).1
            (DataModelCheck.buildViolatedDataRules_ne_nil hb)

theorem scanDataInstances_full_ne {maxBatch : Nat} {r : SWRLRule} :
    ∀ envs acc acc', scanDataInstances m maxBatch r envs acc = .full acc' → acc' ≠ []
  | [], _, _, h => by simp [scanDataInstances] at h
  | env :: envs, acc, acc', h => by
    simp only [scanDataInstances] at h
    cases he : DataModelCheck.enumDataEnvs m (groundInstance r env).body (groundInstance r env).dVars with
    | none => simp [he] at h
    | some envsD =>
      simp only [he] at h
      cases hs : scanDataEnvs m maxBatch (groundInstance r env) envsD acc with
      | abort => simp [hs] at h
      | full a =>
        simp only [hs, ScanResult.full.injEq] at h
        subst h
        exact scanDataEnvs_full_ne m envsD acc a hs
      | cont a =>
        simp only [hs] at h
        exact scanDataInstances_full_ne envs a acc' h

theorem scanDataInstances_cont_nil {maxBatch : Nat} {r : SWRLRule} :
    ∀ envs acc, scanDataInstances m maxBatch r envs acc = .cont [] →
      acc = [] ∧ ∀ env ∈ envs,
        ∃ envsD, DataModelCheck.enumDataEnvs m (groundInstance r env).body (groundInstance r env).dVars = some envsD ∧
          ∀ envD ∈ envsD,
            DataModelCheck.checkDataRule m (evalGroundAtomInModel m) (groundInstance r env) envD = .ok
  | [], acc, h => by simp only [scanDataInstances, ScanResult.cont.injEq] at h; exact ⟨h, by simp⟩
  | env :: envs, acc, h => by
    simp only [scanDataInstances] at h
    cases he : DataModelCheck.enumDataEnvs m (groundInstance r env).body (groundInstance r env).dVars with
    | none => simp [he] at h
    | some envsD =>
      simp only [he] at h
      cases hs : scanDataEnvs m maxBatch (groundInstance r env) envsD acc with
      | abort => simp [hs] at h
      | full _ => simp [hs] at h
      | cont a =>
        simp only [hs] at h
        obtain ⟨ha, hrest⟩ := scanDataInstances_cont_nil envs a h
        subst ha
        obtain ⟨hacc, hcur⟩ := scanDataEnvs_cont_nil m envsD acc hs
        refine ⟨hacc, fun e he' => ?_⟩
        rcases List.mem_cons.mp he' with rfl | hm
        · exact ⟨envsD, he, hcur⟩
        · exact hrest e hm

theorem scanRules_nil {namedInds : List IRI} {maxBatch : Nat} :
    ∀ rules acc, scanRules m (scanAll m namedInds maxBatch) namedInds maxBatch rules acc = some [] →
      acc = [] ∧ ∀ r ∈ rules, ruleCheckedOk m namedInds r
  | [], acc, h => by
    simp only [scanRules, Option.some.injEq, List.reverse_eq_nil_iff] at h
    exact ⟨h, by simp⟩
  | r :: rs, acc, h => by
    simp only [scanRules, scanAll] at h
    by_cases hd : (r.hasDVars || r.hasBuiltins) = true
    · simp only [hd, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i acc' hs
        simp only [Option.some.injEq, List.reverse_eq_nil_iff] at h
        exact absurd h (scanDataInstances_full_ne m _ _ _ hs)
      · rename_i acc' hs
        obtain ⟨hacc', hrest⟩ := scanRules_nil rs acc' h
        subst hacc'
        obtain ⟨hacc, hr⟩ := scanDataInstances_cont_nil m _ _ hs
        refine ⟨hacc, fun r' hr' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hm
        · intro env henv; simp only [hd, ↓reduceIte]; exact hr env henv
        · exact hrest r' hm
    · simp only [hd, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i acc' hs
        simp only [Option.some.injEq, List.reverse_eq_nil_iff] at h
        exact absurd h (scanInstances_full_ne m _ _ _ hs)
      · rename_i acc' hs
        obtain ⟨hacc', hrest⟩ := scanRules_nil rs acc' h
        subst hacc'
        obtain ⟨hacc, hr⟩ := scanInstances_cont_nil m _ _ hs
        refine ⟨hacc, fun r' hr' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hm
        · intro env henv; simp only [hd, ↓reduceIte]; exact hr env henv
        · exact hrest r' hm

/-- A rule all of whose candidate ground instances check `ok` holds in the model. -/
theorem satisfiesDLSafeRule_of_groundOk (bSem : BuiltinSemantics datatypeMap)
    {namedInds : List IRI} {r : SWRLRule}
    (hok : ∀ env ∈ filteredVarAssignments m namedInds r.body r.iVars,
      checkGroundRule (evalGroundAtomInModel m) (groundInstance r env) = .ok) :
    satisfiesDLSafeRule bSem namedInds (modelInterp m defs hlit hbi) r := by
  classical
  intro σI σD hbound hbody a ha
  let f : IRI → IRI := fun v => if hv : v ∈ r.iVars then Classical.choose (hbound v hv) else ""
  have hf : ∀ v ∈ r.iVars, f v ∈ namedInds ∧ σI v = m.nomVal (f v) := by
    intro v hv
    have hs := Classical.choose_spec (hbound v hv)
    simp only [f, hv, dite_true]
    exact hs
  have hcand : ∀ v ∈ r.iVars, f v ∈ candidateIndsForVar m namedInds r.body v := fun v hv =>
    mem_candidateIndsForVar m defs hlit hbi bSem σI σD (hf v hv).1 (hf v hv).2 hbody
  have hck := hok _ (mem_filteredVarAssignments m f r.iVars hcand)
  let envI := (r.iVars.map fun u => (u, f u)).map fun (u, a) => (u, Individual.named a)
  have hσ : applyEnvI (modelInterp m defs hlit hbi) envI σI = σI := by
    funext v
    by_cases hv : v ∈ r.iVars
    · simp only [applyEnvI, envI, lookup_map_pairs, hv, ↓reduceIte]
      exact ((hf v hv).2).symm
    · simp only [applyEnvI, envI, lookup_map_pairs, hv, ↓reduceIte]
  have hD : applyEnvD (modelInterp m defs hlit hbi) [] σD = σD := by funext v; rfl
  have hsubst : ∀ x, atomHolds bSem (modelInterp m defs hlit hbi) σI σD (x.subst envI []) ↔
      atomHolds bSem (modelInterp m defs hlit hbi) σI σD x := by
    intro x; rw [atomHolds_subst_iff, hσ, hD]
  unfold checkGroundRule at hck
  cases hb : groundBodyStatus (evalGroundAtomInModel m) (groundInstance r (r.iVars.map fun u => (u, f u))).body with
  | none => simp [hb] at hck
  | some bb =>
    cases bb with
    | false =>
      obtain ⟨b, hbm, hbf⟩ := groundBodyStatus_false m _ hb
      simp only [groundInstance, SWRLRule.subst] at hbm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hbm
      have := (evalGroundAtomInModel_sound m defs hlit hbi bSem σI σD _ false hbf).mpr
        ((hsubst x).mpr (hbody x hx))
      cases this
    | true =>
      simp only [hb] at hck
      have hh := groundHeadStatus_ok m _ hck
      have hmem : a.subst envI [] ∈ (groundInstance r (r.iVars.map fun u => (u, f u))).head := by
        simp only [groundInstance, SWRLRule.subst]; exact List.mem_map_of_mem ha
      exact (hsubst a).mp
        ((evalGroundAtomInModel_sound m defs hlit hbi bSem σI σD _ true (hh _ hmem)).mp rfl)

/-- A rule all of whose candidate ground (and data) instances check `ok` holds in `m` under
    `stdBuiltinSem`. -/
theorem satisfiesDLSafeRule_of_ruleCheckedOk {namedInds : List IRI} {r : SWRLRule}
    (hok : ruleCheckedOk m namedInds r) :
    satisfiesDLSafeRule stdBuiltinSem namedInds (modelInterp m defs hlit hbi) r := by
  by_cases hd : (r.hasDVars || r.hasBuiltins) = true
  · classical
    intro σI σD hbound hbody a ha
    let f : IRI → IRI := fun v => if hv : v ∈ r.iVars then Classical.choose (hbound v hv) else ""
    have hf : ∀ v ∈ r.iVars, f v ∈ namedInds ∧ σI v = m.nomVal (f v) := by
      intro v hv
      have hs := Classical.choose_spec (hbound v hv)
      simp only [f, hv, dite_true]
      exact hs
    have hcand : ∀ v ∈ r.iVars, f v ∈ candidateIndsForVar m namedInds r.body v := fun v hv =>
      mem_candidateIndsForVar m defs hlit hbi stdBuiltinSem σI σD (hf v hv).1 (hf v hv).2 hbody
    have hck := hok _ (mem_filteredVarAssignments m f r.iVars hcand)
    simp only [hd, ↓reduceIte] at hck
    obtain ⟨envsD, henum, hallOk⟩ := hck
    let envI := (r.iVars.map fun u => (u, f u)).map fun (u, a) => (u, Individual.named a)
    have hσ : applyEnvI (modelInterp m defs hlit hbi) envI σI = σI := by
      funext v
      by_cases hv : v ∈ r.iVars
      · simp only [applyEnvI, envI, lookup_map_pairs, hv, ↓reduceIte]
        exact ((hf v hv).2).symm
      · simp only [applyEnvI, envI, lookup_map_pairs, hv, ↓reduceIte]
    have hD : applyEnvD (modelInterp m defs hlit hbi) [] σD = σD := by funext v; rfl
    have hsubst : ∀ x, atomHolds stdBuiltinSem (modelInterp m defs hlit hbi) σI σD (x.subst envI []) ↔
        atomHolds stdBuiltinSem (modelInterp m defs hlit hbi) σI σD x := by
      intro x; rw [atomHolds_subst_iff, hσ, hD]
    have hbody1 : ∀ b ∈ (groundInstance r (r.iVars.map fun u => (u, f u))).body,
        atomHolds stdBuiltinSem (modelInterp m defs hlit hbi) σI σD b := by
      intro b hb
      simp only [groundInstance, SWRLRule.subst] at hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact (hsubst x).mpr (hbody x hx)
    have hhead1 := DataModelCheck.dataRule_ok_sound
      (fun a res σI' σD' he => evalGroundAtomInModel_sound m defs hlit hbi stdBuiltinSem σI' σD' a res he)
      henum hallOk σI σD hbody1
    have hmem : a.subst envI [] ∈ (groundInstance r (r.iVars.map fun u => (u, f u))).head := by
      simp only [groundInstance, SWRLRule.subst]; exact List.mem_map_of_mem ha
    exact (hsubst a).mp (hhead1 _ hmem)
  · apply satisfiesDLSafeRule_of_groundOk m defs hlit hbi stdBuiltinSem
    intro env henv
    have hck := hok env henv
    simpa [hd] using hck

end GroundCheckSoundness

theorem evalGroundAtomIdx_eq (m : SROIQDModel) :
    evalGroundAtomIdx (ModelIndex.build m) = evalGroundAtomInModel m := by
  funext a
  unfold evalGroundAtomIdx
  split
  · split <;> simp only [evalGroundAtomInModel, evalClassExprInModel, ModelIndex.indVal_eq,
      ModelIndex.atomSet_eq]
  all_goals first
    | rfl
    | simp only [evalGroundAtomInModel, ModelIndex.indVal_eq, ModelIndex.edgeSet_eq]

section Join

variable (m : SROIQDModel)

/-- `xs` is `ys` without some elements that satisfy `P`. -/
private inductive Thin {α : Type} (P : α → Prop) : List α → List α → Prop
  | nil : Thin P [] []
  | keep (x : α) {xs ys : List α} : Thin P xs ys → Thin P (x :: xs) (x :: ys)
  | drop {y : α} {xs ys : List α} : P y → Thin P xs ys → Thin P xs (y :: ys)

private theorem Thin.append {α : Type} {P : α → Prop} {a b c d : List α} (h : Thin P a b)
    (h' : Thin P c d) : Thin P (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | keep x _ ih => exact .keep x ih
  | drop hp _ ih => exact .drop hp ih

private theorem Thin.flatMap {α β : Type} {P : β → Prop} {f g : α → List β}
    (h : ∀ a, Thin P (f a) (g a)) : ∀ l : List α, Thin P (l.flatMap f) (l.flatMap g)
  | [] => .nil
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (Thin.flatMap h l)

/-- `env` assigns exactly `vs`, and makes an atom of `body` false. -/
private def Dead (m : SROIQDModel) (body : List SWRLAtom) (vs : List IRI) (env : List (IRI × IRI)) : Prop :=
  env.map Prod.fst = vs ∧
    ∃ a ∈ body, evalGroundAtomInModel m (a.subst (env.map fun (v, x) => (v, Individual.named x)) []) = some false

private theorem iarg_subst_cons {env : List (IRI × Individual)} {v : IRI} {x : Individual}
    (hv : env.lookup v = none) {t : IArg} {i : Individual} (h : t.subst env = .ind i) :
    t.subst ((v, x) :: env) = .ind i := by
  cases t with
  | ind _ => exact h
  | var u =>
    simp only [IArg.subst, List.lookup] at h ⊢
    by_cases huv : u = v
    · subst huv; simp [hv] at h
    · have : (u == v) = false := by simpa using huv
      simpa only [this] using h

/-- An atom that evaluates is ground, so a further variable does not change it. -/
private theorem eval_subst_cons {env : List (IRI × Individual)} {v : IRI} {x : Individual}
    (hv : env.lookup v = none) {a : SWRLAtom} {b : Bool}
    (h : evalGroundAtomInModel m (a.subst env []) = some b) :
    evalGroundAtomInModel m (a.subst ((v, x) :: env) []) = some b := by
  have key : a.subst ((v, x) :: env) [] = a.subst env [] := by
    cases a with
    | classAtom c t =>
      cases ht : t.subst env with
      | var u => simp [SWRLAtom.subst, ht, evalGroundAtomInModel] at h
      | ind i => simp only [SWRLAtom.subst, ht, iarg_subst_cons hv ht]
    | objectPropertyAtom r t t' =>
      cases ht : t.subst env with
      | var u => cases r <;> simp [SWRLAtom.subst, ht, evalGroundAtomInModel] at h
      | ind i =>
        cases ht' : t'.subst env with
        | var u => cases r <;> simp [SWRLAtom.subst, ht, ht', evalGroundAtomInModel] at h
        | ind i' => simp only [SWRLAtom.subst, ht, ht', iarg_subst_cons hv ht, iarg_subst_cons hv ht']
    | dataPropertyAtom p t d =>
      cases ht : t.subst env with
      | var u => simp [SWRLAtom.subst, ht, evalGroundAtomInModel] at h
      | ind i => simp only [SWRLAtom.subst, ht, iarg_subst_cons hv ht]
    | sameIndividualAtom t t' =>
      cases ht : t.subst env with
      | var u => simp [SWRLAtom.subst, ht, evalGroundAtomInModel] at h
      | ind i =>
        cases ht' : t'.subst env with
        | var u => simp [SWRLAtom.subst, ht, ht', evalGroundAtomInModel] at h
        | ind i' => simp only [SWRLAtom.subst, ht, ht', iarg_subst_cons hv ht, iarg_subst_cons hv ht']
    | differentIndividualsAtom t t' =>
      cases ht : t.subst env with
      | var u => simp [SWRLAtom.subst, ht, evalGroundAtomInModel] at h
      | ind i =>
        cases ht' : t'.subst env with
        | var u => simp [SWRLAtom.subst, ht, ht', evalGroundAtomInModel] at h
        | ind i' => simp only [SWRLAtom.subst, ht, ht', iarg_subst_cons hv ht, iarg_subst_cons hv ht']
    | _ => rfl
  rw [key]; exact h

private theorem lookup_none_of_keys {vs : List IRI} {v : IRI} (hv : v ∉ vs) :
    ∀ {env : List (IRI × IRI)}, env.map Prod.fst = vs →
      (env.map fun (u, x) => (u, Individual.named x)).lookup v = none := by
  intro env h
  subst h
  induction env with
  | nil => rfl
  | cons e env ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    have : (v == e.1) = false := by simpa using hv.1
    simp only [List.map_cons, List.lookup, this]
    exact ih hv.2

private theorem filteredVarAssignments_keys {namedInds : List IRI} {body : List SWRLAtom} :
    ∀ (vs : List IRI), ∀ env ∈ filteredVarAssignments m namedInds body vs, env.map Prod.fst = vs
  | [], env, h => by simp [filteredVarAssignments] at h; subst h; rfl
  | v :: vs, env, h => by
    unfold filteredVarAssignments at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨env', h', rfl⟩ := List.mem_map.mp h
      simp [filteredVarAssignments_keys vs env' h']

private theorem thin_extend {body : List SWRLAtom} {v a : IRI} {vs : List IRI} (hv : v ∉ vs)
    {xs ys : List (List (IRI × IRI))} (h : Thin (Dead m body vs) xs ys)
    (hk : ∀ env ∈ ys, env.map Prod.fst = vs) :
    Thin (Dead m body (v :: vs))
      (xs.filterMap fun env =>
        if deadUnder (evalGroundAtomInModel m) (body.filter fun a => a.iVars.contains v) ((v, a) :: env) then none
        else some ((v, a) :: env))
      (ys.map fun env => (v, a) :: env) := by
  induction h with
  | nil => exact .nil
  | keep x _ ih =>
    have hx := hk x (List.mem_cons_self ..)
    have ih := ih fun e he => hk e (List.mem_cons_of_mem _ he)
    simp only [List.filterMap_cons, List.map_cons]
    split
    · rename_i hd
      split at hd
      · rename_i hdead
        refine .drop ⟨by simp [hx], ?_⟩ ih
        obtain ⟨t, ht, he⟩ := List.any_eq_true.mp hdead
        exact ⟨t, (List.mem_filter.mp ht).1, by simpa using he⟩
      · cases hd
    · rename_i hd
      split at hd
      · cases hd
      · cases hd; exact .keep _ ih
  | drop hp _ ih =>
    obtain ⟨hx, t, ht, he⟩ := hp
    exact .drop ⟨by simp [hx], t, ht, eval_subst_cons m (lookup_none_of_keys hv hx) he⟩
      (ih fun e he => hk e (List.mem_cons_of_mem _ he))

private theorem joinVarAssignments_thin {namedInds : List IRI} {body : List SWRLAtom} :
    ∀ (vs : List IRI), vs.Nodup → Thin (Dead m body vs)
      (joinVarAssignments (evalGroundAtomInModel m) (candidateIndsForVar m namedInds body) body vs)
      (filteredVarAssignments m namedInds body vs)
  | [], _ => .keep _ .nil
  | v :: vs, hn => by
    obtain ⟨hv, hn⟩ := List.nodup_cons.mp hn
    have ih := joinVarAssignments_thin (namedInds := namedInds) (body := body) vs hn
    unfold joinVarAssignments filteredVarAssignments
    dsimp only
    split
    · rename_i he
      rw [List.isEmpty_iff.mp he]; exact .nil
    · exact Thin.flatMap (fun a => thin_extend m hv ih (filteredVarAssignments_keys m vs)) _

private theorem groundBodyStatus_of_false {ev : SWRLAtom → Option Bool} :
    ∀ {body : List SWRLAtom} {a : SWRLAtom}, a ∈ body → ev a = some false → groundBodyStatus ev body = some false
  | b :: bs, a, ha, h => by
    unfold groundBodyStatus
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [h]
    · have := groundBodyStatus_of_false ha h
      split <;> simp_all

private theorem scanInstances_thin {r : SWRLRule} {vs : List IRI} {maxBatch : Nat}
    {xs ys : List (List (IRI × IRI))} (h : Thin (Dead m r.body vs) xs ys) : ∀ acc,
    scanInstances (evalGroundAtomInModel m) maxBatch r xs acc =
      scanInstances (evalGroundAtomInModel m) maxBatch r ys acc := by
  induction h with
  | nil => intro _; rfl
  | keep x _ ih => intro acc; simp only [scanInstances, ih]
  | @drop y _ _ hp _ ih =>
    intro acc
    obtain ⟨_, t, ht, he⟩ := hp
    have hok : checkGroundRule (evalGroundAtomInModel m) (groundInstance r y) = .ok := by
      unfold checkGroundRule
      rw [groundBodyStatus_of_false (a := t.subst (y.map fun (v, x) => (v, Individual.named x)) [])
        (by simp only [groundInstance, SWRLRule.subst]; exact List.mem_map_of_mem ht) he]
    simp only [scanInstances, hok, ih]

theorem scanJoined_eq (m : SROIQDModel) (namedInds : List IRI) (maxBatch : Nat) :
    scanJoined m (evalGroundAtomInModel m) namedInds maxBatch = scanAll m namedInds maxBatch := by
  funext r acc
  unfold scanJoined scanAll
  split
  · rename_i hn
    exact scanInstances_thin m (joinVarAssignments_thin m r.iVars hn) acc
  · rfl

end Join

theorem findViolatedGroundRules_eq (m : SROIQDModel) (namedInds : List IRI) (rules : List SWRLRule)
    (maxBatch : Nat) : findViolatedGroundRules m namedInds rules maxBatch =
      scanRules m (scanAll m namedInds maxBatch) namedInds maxBatch rules [] := by
  unfold findViolatedGroundRules
  dsimp only
  rw [evalGroundAtomIdx_eq, scanJoined_eq]

/-- Soundness of the ground (and data-variable) rule check: when `findViolatedGroundRules`
    finds no violated instance, every rule holds in the model's interpretation under
    `stdBuiltinSem`. -/
theorem findViolatedGroundRules_sound {m : SROIQDModel}
    {namedInds : List IRI} {rules : List SWRLRule} {maxBatch : Nat}
    (h : findViolatedGroundRules m namedInds rules maxBatch = some [])
    (defs : Normalize.DatatypeDefs) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none) :
    ∀ r ∈ rules, satisfiesDLSafeRule stdBuiltinSem namedInds
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) r := fun r hr =>
  satisfiesDLSafeRule_of_ruleCheckedOk m defs hlit hbi ((scanRules_nil m rules []
    (findViolatedGroundRules_eq .. ▸ h)).2 r hr)

/-- A model accepted by `checkModel` for the normalized ontology, in which every rule holds
    (after reinterpreting defined datatypes), shows the ontology satisfiable with the rules. -/
theorem satisfiableWithRules_of_checkModel_of_rules (bSem : BuiltinSemantics datatypeMap)
    {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem} {m : SROIQDModel}
    {namedInds : List IRI} {rules : List SWRLRule}
    (hn : Normalize.normalizeWithDefs o = some (defs, p)) (hc : checkModel p m = true)
    (hr : ∀ (hlit : defs.lookup literalDatatype = none)
      (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
      ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds
        (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) r) :
    SatisfiableWithRules datatypeMap bSem namedInds o rules := by
  obtain ⟨hlit, hbi, hsat⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn _ (checkModel_models hc)
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  refine ⟨j, fun d l => j.individuals (.anonymous d l), ?_, ?_⟩
  · rw [Interpretation.withAnonymous_self']; exact hsat
  · rw [Interpretation.withAnonymous_self']; exact hr hlit hbi

/-- End-to-end soundness of a satisfiable verdict of the CEGAR loop: a model that passes
    `checkModel` on the normalized ontology and has no violated ground rule instance shows the
    ontology satisfiable with the rules under `stdBuiltinSem`. -/
theorem satisfiableWithRules_of_checkModel
    {o : Ontology} {defs : Normalize.DatatypeDefs} {p : Problem} {m : SROIQDModel}
    {namedInds : List IRI} {rules : List SWRLRule} {maxBatch : Nat}
    (hn : Normalize.normalizeWithDefs o = some (defs, p)) (hc : checkModel p m = true)
    (hr : findViolatedGroundRules m namedInds rules maxBatch = some []) :
    SatisfiableWithRules datatypeMap stdBuiltinSem namedInds o rules :=
  satisfiableWithRules_of_checkModel_of_rules stdBuiltinSem hn hc fun hlit hbi =>
    findViolatedGroundRules_sound hr defs hlit hbi

/-- `FastWitness.satisfies` is sound: a `true` answer shows `ontology ++ extra` satisfiable with
    the witness's rules under `stdBuiltinSem`. -/
theorem FastWitness.satisfies_sound (w : FastWitness)
    {extra : List Axiom} (h : w.satisfies extra = true) :
    SatisfiableWithRules datatypeMap stdBuiltinSem w.namedInds (w.ontology ++ extra) w.lazyRules := by
  unfold FastWitness.satisfies at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  split at h2
  · rename_i defs p hn
    simp only [Bool.and_eq_true] at h2
    exact satisfiableWithRules_of_checkModel hn h2.2 w.rulesOk
  · cases h2

private theorem atomMentions_subst (s : IRI) (envI : List (IRI × Individual))
    (envD : List (IRI × Literal)) (a : SWRLAtom) :
    atomMentions s (a.subst envI envD) = atomMentions s a := by
  cases a <;> rfl

private theorem ruleMentions_false {s : IRI} {r : SWRLRule} (h : ruleMentions s r = false) :
    (∀ a ∈ r.body, atomMentions s a = false) ∧ (∀ a ∈ r.head, atomMentions s a = false) := by
  simp only [ruleMentions, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact ⟨fun a ha => by simpa using h.1 a ha, fun a ha => by simpa using h.2 a ha⟩

/-- The model `patchModel` returns differs from the witness model only on the changed names. -/
private theorem patchModel_shape {o : Ontology} {m : SROIQDModel} {closed : Sabrina.ALC.RoleTheory}
    {ax : Axiom} {m' : SROIQDModel} {changed : List IRI}
    (h : patchModel o m closed ax = some (m', changed)) :
    ∃ (atoms : List (String × m.graph.World)) (edges : List (String × m.graph.World × m.graph.World))
      (dataEdges : List (String × m.graph.World × Value)),
      m' = modelWithGraph m atoms edges dataEdges ∧
      (∀ s, s ∉ changed → atoms.filter (fun e => e.1 == s) = m.graph.atoms.filter (fun e => e.1 == s)) ∧
      (∀ s, s ∉ changed → edges.filter (fun e => e.1 == s) = m.graph.edges.filter (fun e => e.1 == s)) ∧
      (∀ s, s ∉ changed → dataEdges.filter (fun e => e.1 == s) = m.dataEdges.filter (fun e => e.1 == s)) := by
  unfold patchModel at h
  split at h
  · rename_i c a
    split at h
    · cases h
    · cases h
      refine ⟨_, _, _, rfl, fun s hs => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      rw [List.filter_append]
      have hnil : ((toldClassClosure o true c).map fun d => (d, m.nomVal a)).filter (fun e => e.1 == s) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he hes
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
        exact hs (by simpa using (beq_iff_eq.mp hes) ▸ hd)
      rw [hnil, List.nil_append]
  · rename_i c a
    split at h
    · cases h
    · cases h
      refine ⟨_, _, _, rfl, fun s hs => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases he : e.1 = s
      · have hnotin : e ∉ (toldClassClosure o false c).map fun d => (d, m.nomVal a) := by
          intro hm; obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
          exact hs (by rw [← he, ← hde]; exact hd)
        simp [he, hnotin]
      · simp [he]
  · rename_i r a b
    split at h
    · cases h
    · cases h
      refine ⟨_, _, _, rfl, fun _ _ => rfl, fun s hs => ?_, fun _ _ => rfl⟩
      rw [List.filter_append]
      have hnil : (hierarchyEdges m closed true r a b).filter (fun e => e.1 == s) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he hes
        exact hs (List.mem_map.mpr ⟨e, he, by simpa using hes⟩)
      rw [hnil, List.nil_append]
  · rename_i r a b
    split at h
    · cases h
    · cases h
      refine ⟨_, _, _, rfl, fun _ _ => rfl, fun s hs => ?_, fun _ _ => rfl⟩
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases he : e.1 = s
      · have hnotin : e ∉ hierarchyEdges m closed false r a b := fun hm =>
          hs (List.mem_map.mpr ⟨e, hm, he⟩)
        simp [he, hnotin]
      · simp [he]
  · rename_i dp a lit
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i v _
        cases h
        refine ⟨_, _, _, rfl, fun _ _ => rfl, fun _ _ => rfl, fun s hs => ?_⟩
        rw [List.filter_append]
        have hnil : ((toldDataPropClosure o true dp).map fun p => (p, m.nomVal a, v)).filter (fun e => e.1 == s) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro e he hes
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
          exact hs (by simpa using (beq_iff_eq.mp hes) ▸ hp)
        rw [hnil, List.nil_append]
  · rename_i dp a lit
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i v _
        cases h
        refine ⟨_, _, _, rfl, fun _ _ => rfl, fun _ _ => rfl, fun s hs => ?_⟩
        rw [List.filter_filter]
        apply List.filter_congr
        intro e _
        by_cases he : e.1 = s
        · have hnotin : e ∉ (toldDataPropClosure o false dp).map fun p => (p, m.nomVal a, v) := by
            intro hm; obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
            exact hs (by rw [← he, ← hpe]; exact hp)
          simp [he, hnotin]
        · simp [he]
  · cases h

/-- `FastWitness.satisfiesPatched` is sound: a `true` answer shows `ontology ++ [ax]` satisfiable
    with the witness's rules. The rules that mention no changed name are covered by `rulesOk`
    through the patched model, which evaluates them as the witness model does. -/
theorem FastWitness.satisfiesPatched_sound (w : FastWitness)
    {ax : Axiom} (h : w.satisfiesPatched ax = true) :
    SatisfiableWithRules datatypeMap stdBuiltinSem w.namedInds (w.ontology ++ [ax]) w.lazyRules := by
  unfold FastWitness.satisfiesPatched at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  split at h2
  · cases h2
  · rename_i m' changed hpatch
    split at h2
    · cases h2
    · rename_i defs p hn
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨_, hcheck⟩, hfv⟩ := h2
      obtain ⟨atoms, edges, dataEdges, rfl, hA, hE, hD⟩ := patchModel_shape hpatch
      refine satisfiableWithRules_of_checkModel_of_rules stdBuiltinSem hn hcheck fun hlit hbi r hr => ?_
      by_cases hm : (changed.any (ruleMentions · r) || r.hasDVars || r.hasBuiltins) = true
      · exact findViolatedGroundRules_sound hfv defs hlit hbi r (List.mem_filter.mpr ⟨hr, hm⟩)
      · simp only [Bool.or_eq_true, not_or] at hm
        obtain ⟨⟨hmc, hnd⟩, hnb⟩ := hm
        have hnm : ∀ t ∈ changed, ruleMentions t r = false := fun t ht => by
          cases hc : ruleMentions t r
          · rfl
          · exact absurd (List.any_eq_true.mpr ⟨t, ht, hc⟩) hmc
        have hbody : ∀ t ∈ changed, ∀ a ∈ r.body, atomMentions t a = false :=
          fun t ht => (ruleMentions_false (hnm t ht)).1
        have hhead : ∀ t ∈ changed, ∀ a ∈ r.head, atomMentions t a = false :=
          fun t ht => (ruleMentions_false (hnm t ht)).2
        apply satisfiesDLSafeRule_of_groundOk (modelWithGraph w.model atoms edges dataEdges) defs hlit hbi stdBuiltinSem
        intro env henv
        rw [filteredVarAssignments_patched hA hE hD hbody] at henv
        have hok := (scanRules_nil w.model w.lazyRules []
          (findViolatedGroundRules_eq .. ▸ w.rulesOk)).2 r hr env henv
        have hndb : (r.hasDVars || r.hasBuiltins) = false := by
          cases h1 : r.hasDVars <;> cases h2 : r.hasBuiltins <;> simp_all
        simp only [hndb, Bool.false_eq_true, ↓reduceIte] at hok
        have hgb : ∀ t ∈ changed, ∀ a ∈ (groundInstance r env).body, atomMentions t a = false := by
          intro t ht a ha
          simp only [groundInstance, SWRLRule.subst] at ha
          obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
          rw [atomMentions_subst]; exact hbody t ht a₀ ha₀
        have hgh : ∀ t ∈ changed, ∀ a ∈ (groundInstance r env).head, atomMentions t a = false := by
          intro t ht a ha
          simp only [groundInstance, SWRLRule.subst] at ha
          obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
          rw [atomMentions_subst]; exact hhead t ht a₀ ha₀
        unfold checkGroundRule at hok ⊢
        rw [groundBodyStatus_patched hA hE hD _ hgb, groundHeadStatus_patched hA hE hD _ hgh]
        exact hok

#print axioms findViolatedGroundRules_sound

#print axioms satisfiableWithRules_of_checkModel

#print axioms FastWitness.satisfies_sound

#print axioms FastWitness.satisfiesPatched_sound

#print axioms unsatisfiable_withRules_of_base

#print axioms entailsWithRules_of_ground_instances

#print axioms encodeGroundAtom_holds_iff

#print axioms encodeGroundRule_holds_iff

#print axioms encodeSingleIndGroundRule_holds_iff

#print axioms encodeUnaryRule_holds_iff

#print axioms encodeAnchoredUnaryRuleWithGuard_sound

#print axioms encodeAnchoredUnaryRuleWithGuard_complete

#print axioms rollupOneIndVar_holds_iff

#print axioms rollupLocalIndVars_holds_iff

#print axioms groundRuleAll_holds_iff

#print axioms encodeDLSafeRule_holds_iff

#print axioms groundAllRules_holds_iff

#print axioms groundAllRules_sat_iff

#print axioms groundAllRules_entails_iff

#print axioms groundAllRulesWithGuard_real_sat_iff

#print axioms groundAllRulesWithGuard_real_entails_iff

#print axioms rollupOneDataVar_holds_iff

#print axioms rollupLocalDataVars_real_holds_iff

#print axioms decideRealWithSWRL_iff

#print axioms dropInertHeadObjPropRules_models_extend

#print axioms dropInertHeadObjPropRules_entails_subClass_iff

end Sabrina.OWL2.SWRL
