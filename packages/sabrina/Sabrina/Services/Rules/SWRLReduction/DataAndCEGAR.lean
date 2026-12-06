import Sabrina.Services.Rules.SWRLReduction.DLSafeEncode

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-! ### 5. Local Data-Variable Roll-Up (`rollupLocalDataVars`) -/

/-- Extract a data-range constraint on data variable `dv` from a body atom, if it constrains
    only `dv` (`dataRangeAtom dr (.var dv)` or a facet-reducible `builtinAtom`). -/
def extractDVarConstraint (dv : IRI) : SWRLAtom → Option DataRange
  | .dataRangeAtom dr (.var w) => if w == dv then some dr else none
  | .builtinAtom b args =>
    match builtinToDataRange? b args with
    | some (w, dr) => if w == dv then some dr else none
    | none => none
  | _ => none

/-- Combine rolled-up data-range constraints on a single local data variable. -/
def rollupDataRange : List DataRange → DataRange
  | [] => .datatype literalDatatype
  | [d] => d
  | ds => DataRange.intersect ds

/-- Attempt to roll up a single local data variable `dv` in `r`:
    succeeds when `dv` does not occur in `r.head`, occurs in exactly one
    `dataPropertyAtom p arg1 (.var dv)` in `r.body`, and every other body atom
    mentioning `dv` is a `dataRangeAtom` or facet-reducible built-in on `dv`. -/
def rollupOneDataVar (r : SWRLRule) (dv : IRI) : Option SWRLRule :=
  if r.headDVars.contains dv then none
  else
    let mentioning := r.body.filter fun a => a.dVars.contains dv
    let others := r.body.filter fun a => !a.dVars.contains dv
    let dpAtoms := mentioning.filterMap fun
      | .dataPropertyAtom p arg1 (.var w) => if w == dv then some (p, arg1) else none
      | _ => none
    let nonDpAtoms := mentioning.filter fun
      | .dataPropertyAtom _ _ (.var w) => !(w == dv)
      | _ => true
    match dpAtoms with
    | [(p, arg1)] =>
      match nonDpAtoms.mapM (extractDVarConstraint dv) with
      | some drs =>
        some { r with body := .classAtom (.dataSome p (rollupDataRange drs)) arg1 :: others }
      | none => none
    | _ => none

/-- Iteratively roll up all local data variables in `r` into existential data restrictions. -/
def rollupLocalDataVars (r : SWRLRule) : SWRLRule :=
  r.bodyDVars.foldl (fun cur dv => (rollupOneDataVar cur dv).getD cur) r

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
    {a : SWRLAtom} {dr : DataRange} (h : extractDVarConstraint dv a = some dr) :
    atomHolds bSem i σI σD a ↔ dataHolds i (σD dv) dr := by
  cases a with
  | dataRangeAtom d arg =>
    cases arg with
    | lit _ => simp [extractDVarConstraint] at h
    | var w =>
      simp only [extractDVarConstraint] at h
      split at h
      · rename_i hw; have e := beq_iff_eq.mp hw; subst e; cases h; rfl
      · cases h
  | builtinAtom b args =>
    cases hb : builtinToDataRange? b args with
    | none => simp [extractDVarConstraint, hb] at h
    | some p =>
      rcases p with ⟨w, d⟩
      simp only [extractDVarConstraint, hb] at h
      split at h
      · rename_i hw; have e := beq_iff_eq.mp hw; subst e; cases h
        exact hBuiltin b args w dr hb
      · cases h
  | classAtom _ _ | objectPropertyAtom _ _ _ | dataPropertyAtom _ _ _
  | sameIndividualAtom _ _ | differentIndividualsAtom _ _ =>
    simp [extractDVarConstraint] at h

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
        match nonDpAtoms.mapM (extractDVarConstraint dv) with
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
        cases hdrs : nonDpAtoms.mapM (extractDVarConstraint dv) with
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
                    | _ => simp [extractDVarConstraint] at hExt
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

private def evalDataRangeOnLit (dr : DataRange) (l : Literal) : Option Bool :=
  match decodeLiteral l with
  | none => none
  | some v => some (go dr v)
where
  go : DataRange → Value → Bool
  | .datatype t, v => if t == literalDatatype then true else checkValue t v
  | .complement d, v => !go d v
  | .intersection a b, v => go a v && go b v
  | .union a b, v => go a v || go b v
  | .oneOf ls, v =>
    match ls.mapM decodeLiteral with
    | some vs => vs.contains v
    | none => false
  | .restriction t fs, v =>
    checkValue t v && fs.all fun f =>
      match decodeLiteral f.bound with
      | some bv => checkFacet t f.name bv v
      | none => false

private def evalDArgWithEnv (envD : List (IRI × Literal)) : DArg → Option BuiltinValue
  | .lit l => decodeBuiltinLiteral? l
  | .var v => (envD.lookup v).bind decodeBuiltinLiteral?

/-- Propagate functional `swrlb:*` built-ins and check ground predicate built-ins
    under a partial data-variable binding `envD`.
    Returns `some (envD', remainingBody)` if consistent, or `none` if a built-in is refuted. -/
private def propagateBuiltinsAux :
    Nat → List (IRI × Literal) → List SWRLAtom →
      Except String (Option (List (IRI × Literal) × List SWRLAtom))
  | 0, envD, body => .ok (some (envD, body))
  | fuel + 1, envD, body => do
    let mut curEnv := envD
    let mut changed := false
    let mut kept : List SWRLAtom := []
    for a in body do
      match a with
      | .builtinAtom b args =>
        if !isSupportedConcreteBuiltin b then
          kept := a :: kept
        else
          match args.mapM (evalDArgWithEnv curEnv) with
          | some vals =>
            -- All arguments are bound: evaluate the built-in predicate directly
            if requireConcreteBuiltinOutput b && (evalConcreteBuiltinOutput? b vals.tail).isNone then
              throw s!"SWRL built-in '{b}' is outside the supported exact concrete-value fragment"
            if evalConcreteBuiltinRel b vals then
              changed := true
            else
              return none
          | none =>
            -- Check if functional built-in with unbound output `args[0]` and all inputs bound
            match args with
            | .var outVar :: inArgs =>
              if isConcreteFunctionalBuiltin b && (curEnv.lookup outVar).isNone then
                match inArgs.mapM (evalDArgWithEnv curEnv) with
                | some inVals =>
                  match evalConcreteBuiltinOutput? b inVals with
                  | some outVal =>
                    match builtinValueToLiteral? outVal with
                    | some outLit =>
                      if decodeBuiltinLiteral? outLit == some outVal then
                        curEnv := (outVar, outLit) :: curEnv
                        changed := true
                      else
                        kept := a :: kept
                    | none => kept := a :: kept
                  | none =>
                    if requireConcreteBuiltinOutput b then
                      throw s!"SWRL built-in '{b}' is outside the supported exact concrete-value fragment"
                    return none
                | none => kept := a :: kept
              else
                kept := a :: kept
            | _ => kept := a :: kept
      | .dataRangeAtom dr arg =>
        match arg.subst curEnv with
        | .lit l =>
          match evalDataRangeOnLit dr l with
          | some true => changed := true
          | some false => return none
          | none => kept := a :: kept
        | .var _ => kept := a :: kept
      | _ => kept := a :: kept
    if changed then
      propagateBuiltinsAux fuel curEnv kept.reverse
    else
      return some (curEnv, kept.reverse)

/-- Literal candidates are tracked by property. Ground rule bodies still test
    each concrete assertion, so an alias or a potential rule head only adds
    candidates and never asserts a new fact on its own. -/
private abbrev DataCandidates := List (IRI × Literal)

private def dataCandidateSeed (o : Ontology) : DataCandidates :=
  o.flatMap fun a =>
    (Profile.axiomSig a).data.flatMap fun p => (axiomLiterals a).map (p, ·)

private def dataPropertyClosure (o : Ontology) : List (IRI × IRI) :=
  Sabrina.ALCH.closeIndexed (o.flatMap fun
    | .subDataProperty p q => [(p, q)]
    | .equivalentDataProperties ps => ps.flatMap fun p => ps.map (p, ·)
    | _ => [])

private def sourceProperties (r : SWRLRule) (dv : IRI) : List IRI :=
  (r.body.filterMap fun
    | .dataPropertyAtom p _ (.var v) =>
      if v == dv && p != topDataProperty then some p else none
    | _ => none).eraseDups

private def headDataCandidates (r : SWRLRule) : DataCandidates :=
  r.head.filterMap fun
    | .dataPropertyAtom p _ (.lit l) => some (p, l)
    | _ => none

private def expandDataCandidates (sub : List (IRI × IRI)) (facts : DataCandidates) :
    DataCandidates :=
  (facts.flatMap fun (p, l) => (p, l) ::
    (sub.filterMap fun (q, r) => if q == p then some (r, l) else none)).eraseDups

/-- Ground only body-variable bindings with a finite concrete data-property
    source. The source signatures are tested before enumerating individuals. -/
private def groundConcreteRule (facts : DataCandidates) (namedInds : List IRI)
    (r : SWRLRule) (emitAxioms : Bool := true) :
    Except String (List Axiom × DataCandidates) := do
  for a in r.body do
    if let .builtinAtom b _ := a then
      if !isSupportedConcreteBuiltin b then throw s!"unsupported SWRL built-in '{b}'"
  let mut envsD : List (List (IRI × Literal)) := [[]]
  for dv in r.bodyNonBuiltinDVars do
    let p :: ps := sourceProperties r dv | throw s!"SWRL data variable '{dv}' needs a finite concrete data-property source"
    let lits := (facts.filterMap fun (q, l) =>
      if p == q && ps.all (fun prop => facts.any fun (target, other) =>
        prop == target && decodeLiteral l == decodeLiteral other) then some l else none).eraseDups
    if lits.isEmpty then return ([], [])
    envsD := lits.flatMap fun l => envsD.map fun env => (dv, l) :: env
  let mut outAxs := []
  let mut outFacts := []
  let vars := r.iVars
  if namedInds.isEmpty && !vars.isEmpty then return ([], [])
  -- Individual bindings affect encoding, but neither built-in evaluation
  -- nor the property/literal pairs collected from the head.
  let assignments := if emitAxioms then allVarAssignments namedInds vars else [[]]
  for envI in assignments do
    let rI := r.subst (envI.map fun (v, x) => (v, Individual.named x)) []
    for envD in envsD do
      match ← propagateBuiltinsAux (rI.body.length + 2) envD rI.body with
      | none => pure ()
      | some (env, remBody) =>
        let gr : SWRLRule := ⟨remBody.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩
        if !gr.dVars.isEmpty || gr.hasBuiltins then
          throw "SWRL rule contains data variables or functional built-ins not bound by concrete data values"
        if (gr.body ++ gr.head).any (fun
          | .dataPropertyAtom _ _ (.lit l) => (decodeLiteral l).isNone
          | _ => false) then
          throw "SWRL data property uses a value outside the supported OWL 2 datatype map"
        if emitAxioms then
          let some axs := encodeSingleIndGroundRule gr <|> encodeGroundRule gr
            | throw "failed to encode grounded SWRL rule into OWL 2 DL"
          outAxs := outAxs ++ axs
        outFacts := outFacts ++ headDataCandidates gr
  return (outAxs.eraseDups, outFacts.eraseDups)

def groundRuleWithDataBuiltins (o : Ontology) (namedInds : List IRI) (r : SWRLRule) :
    Except String (List Axiom) := do
  let facts := expandDataCandidates (dataPropertyClosure o) (dataCandidateSeed o)
  return (← groundConcreteRule facts namedInds r).1

private def needsConcreteGrounding (r : SWRLRule) : Bool := r.hasDVars || r.hasBuiltins

private abbrev ConcreteRuleInput := SWRLRule × SWRLRule × List IRI

/-- Select rules for a cheap candidate-only preflight. Edges overapproximate
    how data values can move through rule heads and OWL data property inclusions.
    A cycle selects the preflight; it does not establish divergence. -/
private def hasGeneratedValueFeedback (sub : List (IRI × IRI))
    (inputs : List ConcreteRuleInput) : Bool := Id.run do
  let mut flows := sub
  let mut generated := []
  for (_, r, props) in inputs do
    let bound := r.bodyNonBuiltinDVars
    for atom in r.head do
      if let .dataPropertyAtom target _ (.var v) := atom then
        if bound.contains v then
          flows := flows ++ (sourceProperties r v).map (·, target)
        else if r.body.any (fun
          | .builtinAtom b (.var out :: _) => out == v && isConcreteFunctionalBuiltin b
          | _ => false) then
          generated := generated ++ props.map (·, target)
  if generated.isEmpty then return false
  let reachable := Sabrina.ALCH.closeIndexed (flows ++ generated)
  return generated.any fun (source, target) =>
    source == target || reachable.contains (target, source)

private def groundConcreteRounds (sub : List (IRI × IRI)) (namedInds : List IRI)
    (inputs : List ConcreteRuleInput) (seed : DataCandidates) (emitAxioms : Bool) :
    Except String (List (Axiom × SWRLRule)) := do
  let needed := (inputs.flatMap fun (_, _, props) => props).eraseDups
  let keep := fun (p, _) => needed.contains p
  let mut facts := (expandDataCandidates sub seed).filter keep
  let mut pending := inputs
  let mut lowered := []
  for _ in [:inputs.length + 64] do
    let mut newFacts := []
    for (original, r, _) in pending do
      let (axs, outputs) ← groundConcreteRule facts namedInds r emitAxioms
      lowered := lowered ++ axs.map (·, original)
      newFacts := newFacts ++ outputs
    let delta := (expandDataCandidates sub newFacts).filter fun fact =>
      keep fact && !facts.contains fact
    if delta.isEmpty then return lowered.eraseDups
    -- Continued growth beyond this budget can also occur in a finite chain.
    if facts.length > 32 then
      throw "SWRL concrete-value grounding exceeded its candidate growth budget before reaching a fixpoint"
    facts := facts ++ delta
    let changed := (delta.map Prod.fst).eraseDups
    pending := inputs.filter fun (_, _, props) => props.any changed.contains
  throw "SWRL concrete-value grounding did not reach a finite fixpoint within the configured round bound"

private def groundConcreteRules (o : Ontology) (namedInds : List IRI)
    (rules : List (SWRLRule × SWRLRule)) (seedHeads : DataCandidates) :
    Except String (List (Axiom × SWRLRule)) := do
  if rules.isEmpty then return []
  let sub := dataPropertyClosure o
  let inputs := rules.map fun (original, r) =>
    (original, r, (r.bodyNonBuiltinDVars.flatMap (sourceProperties r)).eraseDups)
  let seed := dataCandidateSeed o ++ seedHeads
  if hasGeneratedValueFeedback sub inputs then
    let _ ← groundConcreteRounds sub namedInds inputs seed false
  groundConcreteRounds sub namedInds inputs seed true

/-- Lower the rule set together so functional outputs can become candidate
    inputs of later rules. Uses Motik–Sattler–Studer auxiliary-guard encoding
    (`groundAllRulesWithGuard`) when `namedInds.length > 8` to avoid repeated
    `ObjectOneOf(namedInds)` AST blowups and `owl:topObjectProperty`.
    Returns `(guardCls?, guardAssertions, loweredRuleProvenance)`. -/
def lowerSWRLRulesGuardedWithProvenance (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) (extraForbidden : List IRI := []) :
    Except String (Option IRI × List Axiom × List (Axiom × SWRLRule)) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let useAuxGuard := namedInds.length > 8 && static.any (fun (_, r) => !r.iVars.isEmpty)
  let guardCls? : Option IRI :=
    if useAuxGuard then some (freshGuardClass o rules extraForbidden) else none
  let guardExpr : ClassExpr :=
    match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom :=
    match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  let staticAxs ← static.flatMapM fun (original, r) => do
    let some axs := encodeDLSafeRuleWithGuard namedInds guardExpr r
      | throw s!"SWRL rule grounding exceeded budget ({defaultSWRLGroundingBudget} axioms) or could not be encoded into OWL 2 DL"
    return axs.map (·, original)
  let more ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  return (guardCls?, guardAxs, staticAxs ++ more)

/-- Lower the rule set together so functional outputs can become candidate
    inputs of later rules. Retain the source rule for explanation rendering. -/
def lowerSWRLRulesWithProvenance (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) : Except String (List (Axiom × SWRLRule)) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let guardExpr := ClassExpr.oneOf (namedInds.map Individual.named)
  let staticAxs ← static.flatMapM fun (original, r) => do
    let some axs := encodeDLSafeRuleWithGuard namedInds guardExpr r
      | throw s!"SWRL rule grounding exceeded budget ({defaultSWRLGroundingBudget} axioms) or could not be encoded into OWL 2 DL"
    return axs.map (·, original)
  let more ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  return staticAxs ++ more

def lowerSWRLRules (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (List Axiom) :=
  (lowerSWRLRulesWithProvenance o namedInds rules).map (List.map Prod.fst)

/-! ### 7. Verified Exact Decision & Lazy CEGAR Loop -/

/-- Exact, kernel-verified decision procedure for OWL 2 DL + data-variable-free DL-Safe SWRL
    under Dedekind-cut `realDatatypeMap`. -/
def decideRealWithSWRL? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) : Option Bool :=
  (groundAllRules namedInds rules).bind fun ruleAxs =>
    decideRealOntology? (o ++ ruleAxs)

theorem decideRealWithSWRL_iff {o : Ontology} {namedInds : List IRI} {rules : List SWRLRule}
    {ans : Bool} (h : decideRealWithSWRL? o namedInds rules = some ans) :
    ans = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem namedInds o rules := by
  simp only [decideRealWithSWRL?, Option.bind_eq_some_iff] at h
  obtain ⟨ruleAxs, hG, hDec⟩ := h
  exact (decideRealOntology_iff hDec).trans (groundAllRules_sat_iff realBuiltinSem hG)

/-- Evaluate an OWL 2 `ClassExpr` at world `w` in a finite `SROIQDModel`. -/
private def evalClassExprInModel (m : SROIQDModel) (w : m.graph.World) : ClassExpr → Option Bool
  | .named c =>
    if c == thing then some true
    else if c == nothing then some false
    else some (m.graph.atom c w)
  | .complement c => (evalClassExprInModel m w c).map (!·)
  | .intersection a b => do
    return (← evalClassExprInModel m w a) && (← evalClassExprInModel m w b)
  | .union a b => do
    return (← evalClassExprInModel m w a) || (← evalClassExprInModel m w b)
  | .oneOf inds => some (inds.any fun ind => m.indVal ind == w)
  | .objectValue (.named r) ind =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r w (m.indVal ind))
  | .objectValue (.inverse r) ind =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r (m.indVal ind) w)
  | .objectSelf (.named r) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r w w)
  | .objectSelf (.inverse r) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r w w)
  | .dataValue dp l =>
    if dp == topDataProperty then some true
    else if dp == bottomDataProperty then some false
    else (decodeLiteral l).map fun v => m.hasDataEdge dp w v
  | .dataSome dp dr =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else (DataRanges.compile dr).map fun c => (m.dataValues dp w).any c.holds
  | _ => none

/-- Evaluate whether a ground SWRL atom holds in a finite `SROIQDModel`. -/
private def evalGroundAtomInModel (m : SROIQDModel) : SWRLAtom → Option Bool
  | .classAtom c (.ind x) => evalClassExprInModel m (m.indVal x) c
  | .objectPropertyAtom (.named r) (.ind x) (.ind y) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r (m.indVal x) (m.indVal y))
  | .objectPropertyAtom (.inverse r) (.ind x) (.ind y) =>
    if r == topObjectProperty then some true
    else if r == bottomObjectProperty then some false
    else some (m.graph.edge r (m.indVal y) (m.indVal x))
  | .dataPropertyAtom p (.ind x) (.lit l) =>
    if p == topDataProperty then some true
    else if p == bottomDataProperty then some false
    else (decodeLiteral l).map fun v => m.hasDataEdge p (m.indVal x) v
  | .sameIndividualAtom (.ind x) (.ind y) =>
    some (m.indVal x == m.indVal y)
  | .differentIndividualsAtom (.ind x) (.ind y) =>
    some (m.indVal x != m.indVal y)
  | _ => none

/-- Narrow candidate individuals for variable `v` using unary `ClassAtom` and
    `ObjectPropertyAtom` edge incidence in `m`, avoiding $O(|I|^k)$ Cartesian enumeration. -/
private def candidateIndsForVar (m : SROIQDModel) (namedInds : List IRI)
    (body : List SWRLAtom) (v : IRI) : List IRI :=
  let hasOut (p : IRI) (w : m.graph.World) : Bool :=
    p == topObjectProperty || (p != bottomObjectProperty &&
      m.graph.edges.any fun (ep, src, _) => ep == p && src == w)
  let hasIn (p : IRI) (w : m.graph.World) : Bool :=
    p == topObjectProperty || (p != bottomObjectProperty &&
      m.graph.edges.any fun (ep, _, dst) => ep == p && dst == w)
  namedInds.filter fun a =>
    let w := m.indVal (.named a)
    body.all fun atom =>
      match atom with
      | .classAtom c (.var u) =>
        if u == v then evalClassExprInModel m w c != some false else true
      | .objectPropertyAtom (.named p) (.var u1) (.var u2) =>
        (if u1 == v then hasOut p w else true) && (if u2 == v then hasIn p w else true)
      | .objectPropertyAtom (.inverse p) (.var u1) (.var u2) =>
        (if u1 == v then hasIn p w else true) && (if u2 == v then hasOut p w else true)
      | .objectPropertyAtom (.named p) (.var u) (.ind b) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p w (m.indVal b))
        else true
      | .objectPropertyAtom (.named p) (.ind b) (.var u) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p (m.indVal b) w)
        else true
      | .objectPropertyAtom (.inverse p) (.var u) (.ind b) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p (m.indVal b) w)
        else true
      | .objectPropertyAtom (.inverse p) (.ind b) (.var u) =>
        if u == v then
          p == topObjectProperty || (p != bottomObjectProperty && m.graph.edge p w (m.indVal b))
        else true
      | _ => true

private def filteredVarAssignments (m : SROIQDModel) (namedInds : List IRI)
    (body : List SWRLAtom) : List IRI → List (List (IRI × IRI))
  | [] => [[]]
  | v :: vs =>
    let cands := candidateIndsForVar m namedInds body v
    if cands.isEmpty then []
    else
      let rest := filteredVarAssignments m namedInds body vs
      cands.flatMap fun a => rest.map fun env => (v, a) :: env

/-- Find violated ground instances of multi-variable SWRL rules in a verified finite model `m`
    (batched up to `maxBatch` per CEGAR round).
    Returns `some []` if all groundings are verified satisfied in `m`,
    `some grs` (non-empty) if violated ground instances are found, or `none` if uncertain. -/
private def findViolatedGroundRules (m : SROIQDModel) (namedInds : List IRI)
    (rules : List SWRLRule) (maxBatch : Nat := 64) : Option (List SWRLRule) := Id.run do
  let mut violated : List SWRLRule := []
  for r in rules do
    let envs := filteredVarAssignments m namedInds r.body r.iVars
    for env in envs do
      let gr := r.subst (env.map fun (v, a) => (v, Individual.named a)) []
      let mut bodyAllTrue := true
      let mut bodyUncertain := false
      for b in gr.body do
        match evalGroundAtomInModel m b with
        | some false => bodyAllTrue := false; break
        | some true => pure ()
        | none => bodyUncertain := true
      if !bodyAllTrue then continue
      if bodyUncertain then return none
      for h in gr.head do
        match evalGroundAtomInModel m h with
        | some true => pure ()
        | some false =>
          violated := gr :: violated
          if violated.length ≥ maxBatch then return some violated.reverse
          break
        | none => return none
  return some violated.reverse

/-- Replace occurrences of a specific named individual `ind` with a fresh variable `v` in an `IArg`. -/
private def abstractIndIArg (ind v : IRI) : IArg → IArg
  | .ind (.named x) => if x == ind then .var v else .ind (.named x)
  | a => a

private def abstractIndAtom (ind v : IRI) : SWRLAtom → SWRLAtom
  | .classAtom c a => .classAtom c (abstractIndIArg ind v a)
  | .objectPropertyAtom r a1 a2 => .objectPropertyAtom r (abstractIndIArg ind v a1) (abstractIndIArg ind v a2)
  | .dataPropertyAtom p a1 a2 => .dataPropertyAtom p (abstractIndIArg ind v a1) a2
  | .sameIndividualAtom a1 a2 => .sameIndividualAtom (abstractIndIArg ind v a1) (abstractIndIArg ind v a2)
  | .differentIndividualsAtom a1 a2 => .differentIndividualsAtom (abstractIndIArg ind v a1) (abstractIndIArg ind v a2)
  | a => a

/-- Fold a single-head connected ground SWRL rule into a `topObjectProperty`-free
    single-anchor axiom by rolling up all non-anchor body individuals via singleton
    nominal guards `{a}` (keeping head individuals concrete) before applying
    `encodeSingleIndGroundRule`, falling back to `encodeGroundRule` if disconnected. -/
private def encodeSingleHeadGroundRuleSmart (gr : SWRLRule) : Option (List Axiom) :=
  match encodeSingleIndGroundRule gr with
  | some axs => some axs
  | none =>
    let headInds := (gr.head.flatMap SWRLAtom.namedIndividuals).eraseDups
    let anchor? := headInds.head?
    let bodyInds := (gr.body.flatMap SWRLAtom.namedIndividuals).eraseDups
    let toRoll := match anchor? with
      | some anc => bodyInds.filter (· != anc)
      | none => bodyInds
    let rollPass (cur : SWRLRule) : SWRLRule :=
      toRoll.foldl (fun acc a =>
        let v := "urn:swrl:ground#" ++ a
        let absRule : SWRLRule := {
          body := acc.body.map (abstractIndAtom a v),
          head := acc.head
        }
        match rollupOneIndVar [a] absRule v with
        | some rolled => rolled
        | none => acc) cur
    let folded := rollPass (rollPass gr)
    encodeSingleIndGroundRule folded <|> encodeGroundRule gr

/-- Fold a connected ground SWRL rule into `topObjectProperty`-free single-anchor axioms
    by splitting multi-atom heads and rolling up non-anchor body individuals. -/
private def encodeGroundRuleSmart (gr : SWRLRule) : Option (List Axiom) :=
  if gr.head.length ≤ 1 then
    encodeSingleHeadGroundRuleSmart gr
  else
    (gr.head.mapM fun h => encodeSingleHeadGroundRuleSmart { body := gr.body, head := [h] }).map List.flatten

/-- Fast verified CEGAR consistency solver for OWL 2 DL + DL-Safe SWRL rules:
    - Small rules (≤ 8 named individuals and compact unary/rolled-up form) are lowered directly.
    - Larger ABoxes (`namedInds.length > 8`) or multi-variable rules are instantiated lazily via
      verified CEGAR only when violated by a kernel-verified countermodel `m`, falling back to
      exact smart encoding + `fastConsistencyCheck` if limits are reached (preserving soundness,
      completeness, and termination). -/
def decideWithSWRLFast? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool) := do
  if rules.isEmpty then
    return Classification.fastConsistencyCheck o
  if let some err := diagnoseDLSafeRules rules then
    throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let grounded ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  let mut staticAxs := grounded.map Prod.fst
  let mut lazyRules : List SWRLRule := []
  for (_, r) in static do
    if namedInds.length > 8 && !r.iVars.isEmpty then
      -- Use verified lazy CEGAR on larger ABoxes to avoid large `oneOf(N)` GCI branching
      lazyRules := lazyRules ++ [r]
    else
      let rInd := rollupLocalIndVars namedInds r
      match encodeUnaryRule namedInds rInd with
      | some axs => staticAxs := staticAxs ++ axs
      | none =>
        let estSize := namedInds.length ^ rInd.iVars.length
        if rInd.iVars.isEmpty || estSize ≤ 64 then
          match encodeDLSafeRule namedInds rInd with
          | some axs => staticAxs := staticAxs ++ axs
          | none => throw "failed to encode DL-safe SWRL rule"
        else
          lazyRules := lazyRules ++ [rInd]
  let baseOnt := o ++ staticAxs
  if lazyRules.isEmpty then
    return Classification.fastConsistencyCheck baseOnt
  -- Verified lazy CEGAR loop for larger ABoxes / multi-variable rules
  let mut activeAxs : List Axiom := []
  let maxRounds := 32
  for _ in List.range maxRounds do
    let curOnt := baseOnt ++ activeAxs
    match Normalize.normalizeWithDefs curOnt with
    | some (_, p) =>
      -- Only trust finite `datatypeMap` countermodels when `owl:real` / built-in data props aren't in play
      let hasRealOrBuiltIn :=
        p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
        p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)
      if hasRealOrBuiltIn then break
      let limits := SROIQD.Limits.forProblem p
      match SROIQD.propose p limits with
      | some ev =>
        if p.checkSimple && SROIQD.checkEvidence p limits.worlds ev then
          if !ev.isModel then
            -- Sound UNSAT: every axiom in `activeAxs` is a proved consequence of `lazyRules`
            return some false
          else
            match ev with
            | .model m =>
              match findViolatedGroundRules m namedInds lazyRules with
              | some [] => return some true -- Verified model satisfies all SWRL rules!
              | some grs =>
                let mut addedAny := false
                for gr in grs do
                  match encodeGroundRuleSmart gr with
                  | some gAxs =>
                    activeAxs := activeAxs ++ gAxs
                    addedAny := true
                  | none => pure ()
                if !addedAny then break
              | none => break
            | .refutation _ => return some false
        else break
      | none => break
    | none => break
  -- Fallback: guarded nominal-anchored exact encoding + fast/exact decision
  -- (guarantees completeness & termination without `ObjectOneOf(namedInds)` blowup)
  let useAuxGuard := namedInds.length > 8
  let guardCls? := if useAuxGuard then some (freshGuardClass baseOnt lazyRules) else none
  let guardExpr : ClassExpr := match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let mut fullAxs : List Axiom := match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  for r in lazyRules do
    match encodeDLSafeRuleWithGuard namedInds guardExpr r with
    | some axs => fullAxs := fullAxs ++ axs
    | none => throw "failed to encode DL-safe SWRL rule"
  return Classification.fastConsistencyCheck (baseOnt ++ fullAxs)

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

/-- Result of probing a candidate model for `(ont, lazyRules)` during lazy CEGAR classification. -/
inductive CEGARProbeResult where
  | verifiedModel (m : SROIQDModel)
  | violated (newAxioms : List Axiom)
  | refuted
  | unknown

/-- Check whether a verified `SROIQDModel` witnesses satisfiability of class `a`. -/
def modelWitnessesClassSat (m : SROIQDModel) (a : IRI) : Bool :=
  m.graph.worlds.any fun w => m.graph.atom a w

/-- Check whether a verified `SROIQDModel` witnesses non-subsumption `a ⋢ b`. -/
def modelWitnessesNonSub (m : SROIQDModel) (a b : IRI) : Bool :=
  m.graph.worlds.any fun w => m.graph.atom a w && !m.graph.atom b w

/-- Partition DL-safe SWRL rules into eagerly lowered axioms (rules that encode compactly
    within `eagerBudget`) and remaining `lazyRules` to be instantiated on demand via CEGAR. -/
def partitionSWRLRulesForCEGAR (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) (extraForbidden : List IRI := [])
    (eagerBudget : Nat := 512) :
    Except String (Option IRI × List Axiom × List Axiom × List SWRLRule) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let useAuxGuard := namedInds.length > 8 && static.any (fun (_, r) => !r.iVars.isEmpty)
  let guardCls? : Option IRI :=
    if useAuxGuard then some (freshGuardClass o rules extraForbidden) else none
  let guardExpr : ClassExpr :=
    match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom :=
    match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  let mut eagerAxs : List Axiom := []
  let mut lazyRules : List SWRLRule := []
  for (_, r) in static do
    let rInd := rollupLocalIndVarsWithGuard guardExpr r
    if rInd.iVars.length ≥ 2 && namedInds.length > 8 then
      lazyRules := lazyRules ++ [r]
    else
      match encodeDLSafeRuleWithGuard namedInds guardExpr r eagerBudget with
      | some axs => eagerAxs := eagerAxs ++ axs
      | none => lazyRules := lazyRules ++ [r]
  let more ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  return (guardCls?, guardAxs, eagerAxs ++ more.map Prod.fst, lazyRules)

/-- Propose and kernel-verify a finite `SROIQDModel` for `ont`, then check it against
    `lazyRules` on `namedInds`. Returns `.verifiedModel m` if `m` satisfies all `lazyRules`,
    `.violated newAxs` with encoded ground-rule axioms for violated instances, `.refuted`
    if `ont` is provably unsatisfiable, or `.unknown` if finite verification cannot decide. -/
def proposeAndVerifyModelForCEGAR (ont : Ontology) (namedInds : List IRI)
    (lazyRules : List SWRLRule) (maxBatch : Nat := 64) : CEGARProbeResult :=
  match Normalize.normalizeWithDefs ont with
  | none => .unknown
  | some (_, p) =>
    let hasRealOrBuiltIn :=
      p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
      p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)
    if hasRealOrBuiltIn then .unknown
    else
      let limits := SROIQD.Limits.forProblem p
      match SROIQD.propose p limits with
      | none => .unknown
      | some ev =>
        if !(p.checkSimple && SROIQD.checkEvidence p limits.worlds ev) then .unknown
        else if !ev.isModel then .refuted
        else
          match ev with
          | .refutation _ => .refuted
          | .model m =>
            match findViolatedGroundRules m namedInds lazyRules maxBatch with
            | some [] => .verifiedModel m
            | some grs =>
              let newAxs := grs.foldl (fun acc gr =>
                match encodeGroundRuleSmart gr with
                | some gAxs => acc ++ gAxs
                | none => acc) []
              if newAxs.isEmpty then .unknown else .violated newAxs
            | none => .unknown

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


end Sabrina.OWL2.SWRL
