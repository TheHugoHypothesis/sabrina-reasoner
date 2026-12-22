import Sabrina.Services.Rules.SWRLReduction.DLSafeEncode
import Sabrina.Services.Rules.SWRLReduction.DataModelCheck
import Sabrina.Semantics.Rules.RealTransfer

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

def evalDataRangeOnLit (dr : DataRange) (l : Literal) : Option Bool :=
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

def evalDArgWithEnv (envD : List (IRI × Literal)) : DArg → Option BuiltinValue
  | .lit l => decodeBuiltinLiteral? l
  | .var v => (envD.lookup v).bind decodeBuiltinLiteral?

/-- What propagation does with one body atom. -/
inductive PropOut where
  /-- A built-in or data range is false: the instance is refuted. -/
  | refuted
  /-- The atom stays in the body. -/
  | keep
  /-- The atom is true and leaves the body, possibly binding an output variable. -/
  | drop (bind : Option (IRI × Literal))

/-- Evaluate one body atom under the partial data-variable binding `curEnv`. -/
def propAtom (curEnv : List (IRI × Literal)) : SWRLAtom → Except String PropOut
  | .builtinAtom b args =>
    if !isSupportedConcreteBuiltin b then .ok .keep
    else
      match args.mapM (evalDArgWithEnv curEnv) with
      | some vals =>
        -- All arguments are bound: evaluate the built-in predicate directly
        if requireConcreteBuiltinOutput b && (evalConcreteBuiltinOutput? b vals.tail).isNone then
          .error s!"SWRL built-in '{b}' is outside the supported exact concrete-value fragment"
        else if evalConcreteBuiltinRel b vals then .ok (.drop none)
        else .ok .refuted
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
                  if decodeBuiltinLiteral? outLit == some outVal then .ok (.drop (some (outVar, outLit)))
                  else .ok .keep
                | none => .ok .keep
              | none =>
                if requireConcreteBuiltinOutput b then
                  .error s!"SWRL built-in '{b}' is outside the supported exact concrete-value fragment"
                else .ok .refuted
            | none => .ok .keep
          else .ok .keep
        | _ => .ok .keep
  | .dataRangeAtom dr arg =>
    match arg.subst curEnv with
    | .lit l =>
      match evalDataRangeOnLit dr l with
      | some true => .ok (.drop none)
      | some false => .ok .refuted
      | none => .ok .keep
    | .var _ => .ok .keep
  | _ => .ok .keep

/-- One propagation pass over a body: the new binding, whether an atom left the body, and the
    kept atoms (reversed); `none` if an atom is refuted. -/
def propPass : List (IRI × Literal) → Bool → List SWRLAtom → List SWRLAtom →
    Except String (Option (List (IRI × Literal) × Bool × List SWRLAtom))
  | env, changed, kept, [] => .ok (some (env, changed, kept))
  | env, changed, kept, a :: as => do
    match ← propAtom env a with
    | .refuted => return none
    | .keep => propPass env changed (a :: kept) as
    | .drop none => propPass env true kept as
    | .drop (some bnd) => propPass (bnd :: env) true kept as

/-- Propagate functional `swrlb:*` built-ins and check ground predicate built-ins
    under a partial data-variable binding `envD`.
    Returns `some (envD', remainingBody)` if consistent, or `none` if a built-in is refuted. -/
def propagateBuiltinsAux :
    Nat → List (IRI × Literal) → List SWRLAtom →
      Except String (Option (List (IRI × Literal) × List SWRLAtom))
  | 0, envD, body => .ok (some (envD, body))
  | fuel + 1, envD, body => do
    match ← propPass envD false [] body with
    | none => return none
    | some (env, changed, kept) =>
      if changed then propagateBuiltinsAux fuel env kept.reverse
      else return some (env, kept.reverse)

/-- Literal candidates are tracked by property. Ground rule bodies still test
    each concrete assertion, so an alias or a potential rule head only adds
    candidates and never asserts a new fact on its own. -/
abbrev DataCandidates := List (IRI × Literal)

def dataCandidateSeed (o : Ontology) : DataCandidates :=
  o.flatMap fun a =>
    (Profile.axiomSig a).data.flatMap fun p => (axiomLiterals a).map (p, ·)

def dataPropertyClosure (o : Ontology) : List (IRI × IRI) :=
  Sabrina.ALCH.closeIndexed (o.flatMap fun
    | .subDataProperty p q => [(p, q)]
    | .equivalentDataProperties ps => ps.flatMap fun p => ps.map (p, ·)
    | _ => [])

def sourceProperties (r : SWRLRule) (dv : IRI) : List IRI :=
  (r.body.filterMap fun
    | .dataPropertyAtom p _ (.var v) =>
      if v == dv && p != topDataProperty then some p else none
    | _ => none).eraseDups

def headDataCandidates (r : SWRLRule) : DataCandidates :=
  r.head.filterMap fun
    | .dataPropertyAtom p _ (.lit l) => some (p, l)
    | _ => none

def expandDataCandidates (sub : List (IRI × IRI)) (facts : DataCandidates) :
    DataCandidates :=
  (facts.flatMap fun (p, l) => (p, l) ::
    (sub.filterMap fun (q, r) => if q == p then some (r, l) else none)).eraseDups

/-- The candidate literals of data variable `dv`: values of its first source property that
    every other source property also has. -/
def candidateLits (facts : DataCandidates) (r : SWRLRule) (dv : IRI) :
    Except String (List Literal) :=
  match sourceProperties r dv with
  | [] => .error s!"SWRL data variable '{dv}' needs a finite concrete data-property source"
  | p :: ps =>
    .ok (facts.filterMap fun (q, l) =>
      if p == q && ps.all (fun prop => facts.any fun (target, other) =>
        prop == target && decodeLiteral l == decodeLiteral other) then some l else none).eraseDups

/-- All bindings of the data variables `dvs` to candidates; `none` if one has no candidate. -/
def dataEnvs (facts : DataCandidates) (r : SWRLRule) :
    List (List (IRI × Literal)) → List IRI → Except String (Option (List (List (IRI × Literal))))
  | envs, [] => .ok (some envs)
  | envs, dv :: dvs => do
    let lits ← candidateLits facts r dv
    if lits.isEmpty then return none
    dataEnvs facts r (lits.flatMap fun l => envs.map fun env => (dv, l) :: env) dvs

/-- Ground one instance: propagate its built-ins, check it is data-variable free, and encode it.
    Returns its axioms and the property/literal pairs of its head. -/
def groundConcreteInstance (emitAxioms : Bool) (rI : SWRLRule) (envD : List (IRI × Literal)) :
    Except String (List Axiom × DataCandidates) := do
  match ← propagateBuiltinsAux (rI.body.length + 2) envD rI.body with
  | none => return ([], [])
  | some (env, remBody) =>
    let gr : SWRLRule := ⟨remBody.map (SWRLAtom.subst [] env), rI.head.map (SWRLAtom.subst [] env)⟩
    if !gr.dVars.isEmpty || gr.hasBuiltins then
      throw "SWRL rule contains data variables or functional built-ins not bound by concrete data values"
    if (gr.body ++ gr.head).any (fun
      | .dataPropertyAtom _ _ (.lit l) => (decodeLiteral l).isNone
      | _ => false) then
      throw "SWRL data property uses a value outside the supported OWL 2 datatype map"
    let axs ← if emitAxioms then
        match encodeSingleIndGroundRule gr <|> encodeGroundRule gr with
        | some axs => pure axs
        | none => throw "failed to encode grounded SWRL rule into OWL 2 DL"
      else pure []
    return (axs, headDataCandidates gr)

/-- Ground only body-variable bindings with a finite concrete data-property
    source. The source signatures are tested before enumerating individuals. -/
def groundConcreteRule (facts : DataCandidates) (namedInds : List IRI)
    (r : SWRLRule) (emitAxioms : Bool := true) :
    Except String (List Axiom × DataCandidates) := do
  if let some b := r.body.findSome? (fun
      | .builtinAtom b _ => if !isSupportedConcreteBuiltin b then some b else none
      | _ => none) then
    throw s!"unsupported SWRL built-in '{b}'"
  let some envsD ← dataEnvs facts r [[]] r.bodyNonBuiltinDVars | return ([], [])
  let vars := r.iVars
  if namedInds.isEmpty && !vars.isEmpty then return ([], [])
  -- Individual bindings affect encoding, but neither built-in evaluation
  -- nor the property/literal pairs collected from the head.
  let assignments := if emitAxioms then allVarAssignments namedInds vars else [[]]
  let outs ← (assignments.flatMap fun envI => envsD.map fun envD => (envI, envD)).mapM
    fun (envI, envD) =>
      groundConcreteInstance emitAxioms (r.subst (envI.map fun (v, x) => (v, Individual.named x)) []) envD
  return ((outs.flatMap (·.1)).eraseDups, (outs.flatMap (·.2)).eraseDups)

def needsConcreteGrounding (r : SWRLRule) : Bool := r.hasDVars || r.hasBuiltins

abbrev ConcreteRuleInput := SWRLRule × SWRLRule × List IRI

/-- Select rules for a cheap candidate-only preflight. Edges overapproximate
    how data values can move through rule heads and OWL data property inclusions.
    A cycle selects the preflight; it does not establish divergence. -/
def hasGeneratedValueFeedback (sub : List (IRI × IRI))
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

/-- The grounding rounds: ground the pending rules on the current candidates, add the new
    candidates their heads produce, and stop when none is new. -/
def groundRoundsAux (sub : List (IRI × IRI)) (namedInds : List IRI)
    (inputs : List ConcreteRuleInput) (keep : IRI × Literal → Bool) (emitAxioms : Bool) :
    Nat → DataCandidates → List ConcreteRuleInput → List (Axiom × SWRLRule) →
      Except String (List (Axiom × SWRLRule))
  | 0, _, _, _ =>
    throw "SWRL concrete-value grounding did not reach a finite fixpoint within the configured round bound"
  | n + 1, facts, pending, lowered => do
    let res ← pending.mapM fun (original, r, _) => do
      let (axs, outputs) ← groundConcreteRule facts namedInds r emitAxioms
      pure (axs.map (·, original), outputs)
    let lowered := lowered ++ res.flatMap (·.1)
    let delta := (expandDataCandidates sub (res.flatMap (·.2))).filter fun fact =>
      keep fact && !facts.contains fact
    if delta.isEmpty then return lowered.eraseDups
    -- Continued growth beyond this budget can also occur in a finite chain.
    if facts.length > 32 then
      throw "SWRL concrete-value grounding exceeded its candidate growth budget before reaching a fixpoint"
    let changed := (delta.map Prod.fst).eraseDups
    groundRoundsAux sub namedInds inputs keep emitAxioms n (facts ++ delta)
      (inputs.filter fun (_, _, props) => props.any changed.contains) lowered

def groundConcreteRounds (sub : List (IRI × IRI)) (namedInds : List IRI)
    (inputs : List ConcreteRuleInput) (seed : DataCandidates) (emitAxioms : Bool) :
    Except String (List (Axiom × SWRLRule)) :=
  let needed := (inputs.flatMap fun (_, _, props) => props).eraseDups
  let keep := fun ((p, _) : IRI × Literal) => needed.contains p
  groundRoundsAux sub namedInds inputs keep emitAxioms (inputs.length + 64)
    ((expandDataCandidates sub seed).filter keep) inputs []

def groundConcreteRules (o : Ontology) (namedInds : List IRI)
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

/-! ### Closed data sources

Concrete grounding binds a rule's data variables only to candidate literals. That is complete
when the properties the variables read from (`concreteSourceProps`) never get a value that is not
asserted: such a value comes only from a data restriction that forces one (`DataSomeValuesFrom`,
`DataMinCardinality` or `DataExactCardinality` where it holds, `DataAllValuesFrom` or
`DataMaxCardinality` where it fails) or is lost by keys. `concreteDataClosed` checks this. -/

/-- The data properties concrete rules read from, closed downward under data property inclusion. -/
def concreteSourceProps (o : Ontology) (rules : List SWRLRule) : List IRI :=
  let concrete := (rules.map rollupLocalDataVars).filter needsConcreteGrounding
  let srcs := (concrete.flatMap fun r => r.bodyNonBuiltinDVars.flatMap (sourceProperties r)).eraseDups
  if srcs.isEmpty then []
  else (srcs ++ (dataPropertyClosure o).filterMap fun (p, q) =>
    if srcs.contains q then some p else none).eraseDups

/-- `c` at polarity `pos` can force a value of a property in `P` that is not asserted. -/
def dataOpenIn (P : List IRI) : Bool → ClassExpr → Bool
  | pos, .complement c => dataOpenIn P (!pos) c
  | pos, .intersection a b | pos, .union a b => dataOpenIn P pos a || dataOpenIn P pos b
  | pos, .objectSome _ c | pos, .objectAll _ c | pos, .objectMin _ _ c => dataOpenIn P pos c
  | pos, .objectMax _ _ c => dataOpenIn P (!pos) c
  | _, .objectExact _ _ c => dataOpenIn P true c || dataOpenIn P false c
  | pos, .dataSome p _ | pos, .dataMin _ p _ => pos && P.contains p
  | pos, .dataAll p _ | pos, .dataMax _ p _ => !pos && P.contains p
  | _, .dataExact _ p _ => P.contains p
  | _, _ => false

/-- `c` can force such a value at either polarity. -/
def dataOpenBoth (P : List IRI) (c : ClassExpr) : Bool := dataOpenIn P true c || dataOpenIn P false c

/-- The axiom can force a value of a property in `P` that is not asserted. -/
def axiomDataOpen (P : List IRI) : Axiom → Bool
  | .subClassOf a b => dataOpenIn P false a || dataOpenIn P true b
  | .equivalentClasses cs => cs.any (dataOpenBoth P)
  | .disjointClasses cs => cs.any (dataOpenIn P false)
  | .disjointUnion _ cs => cs.any (dataOpenBoth P)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ => dataOpenIn P true c
  | .hasKey c _ dps => dps.any P.contains || dataOpenBoth P c
  | _ => false

/-- A query axiom can force such a value when asserted or negated (entailment checks add the
    negation). -/
def queryDataOpen (P : List IRI) : Axiom → Bool
  | .classAssertion c _ => dataOpenBoth P c
  | .subClassOf a b => dataOpenBoth P a || dataOpenBoth P b
  | a => axiomDataOpen P a

/-- The rule atom can force such a value: class atoms in heads, at either polarity in bodies. -/
def atomDataOpen (P : List IRI) (head : Bool) : SWRLAtom → Bool
  | .classAtom c _ => dataOpenIn P head c
  | _ => false

/-- `c` mentions `DataHasValue(p l)` for some `p` in `P`. -/
def dataValueOn (P : List IRI) : ClassExpr → Bool
  | .complement c => dataValueOn P c
  | .intersection a b | .union a b => dataValueOn P a || dataValueOn P b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c
  | .objectMax _ _ c | .objectExact _ _ c => dataValueOn P c
  | .dataValue p _ => P.contains p
  | _ => false

/-- A rule atom whose literals the candidates may miss: a class atom with `DataHasValue` on `P`, or
    a head data property atom on `P` whose literal does not decode. -/
def atomValueOpen (P : List IRI) : SWRLAtom → Bool
  | .classAtom c _ => dataValueOn P c
  | .dataPropertyAtom p _ (.lit l) => P.contains p && (decodeLiteral l).isNone
  | _ => false

/-- Concrete grounding is complete for `o` and `rules`: no axiom and no rule can give a source
    property of a data variable a value that is not asserted, `owl:topDataProperty` is not a
    source, and the literals that seed the candidates of a source decode. -/
def concreteDataClosed (o : Ontology) (rules : List SWRLRule) : Bool :=
  let P := concreteSourceProps o rules
  P.isEmpty || (!P.contains topDataProperty && !o.any (axiomDataOpen P) &&
    o.all (fun a => !(Profile.axiomSig a).data.any P.contains ||
      (axiomLiterals a).all fun l => (decodeLiteral l).isSome) &&
    (rules.map rollupLocalDataVars).all fun r =>
      !r.body.any (atomDataOpen P false) && !r.head.any (atomDataOpen P true) &&
        !(r.body ++ r.head).any (atomValueOpen P))

/-- The rule uses a temporal built-in (`swrlb:addDayTimeDurationToDate`, …). The engine evaluates
    these on `xsd:date`, `xsd:time` and duration literals, which are outside the OWL 2 datatype
    map, and the official built-in semantics `realBuiltinSem` does not define them. -/
def SWRLRule.hasTemporalBuiltin (r : SWRLRule) : Bool :=
  (r.body ++ r.head).any fun | .builtinAtom b _ => isTemporalBuiltin b | _ => false

/-- A body atom of a concrete rule the proofs cover: a built-in that is not temporal and whose
    literals decode to OWL values, or an atom propagation keeps. Data range atoms are excluded. -/
def SWRLAtom.concreteOK : SWRLAtom → Bool
  | .builtinAtom b args => !isTemporalBuiltin b && args.all fun
    | .lit l => match decodeBuiltinLiteral? l with | some (.owl _) => true | _ => false
    | .var _ => true
  | .dataRangeAtom _ _ => false
  | _ => true

/-- Concrete grounding gives exact answers: the data sources are closed
    (`concreteDataClosed`), no rule uses a temporal built-in, and the body atoms of the rules
    that are grounded concretely are covered (`SWRLAtom.concreteOK`). -/
def concreteGroundingExact (o : Ontology) (rules : List SWRLRule) : Bool :=
  concreteDataClosed o rules && !rules.any SWRLRule.hasTemporalBuiltin &&
    ((rules.map rollupLocalDataVars).filter needsConcreteGrounding).all
      (·.body.all SWRLAtom.concreteOK)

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
  let useAuxGuard := namedInds.length > 1 && static.any (fun (_, r) => !r.iVars.isEmpty)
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

/-- The name of an object property expression. -/
def atomRoleIRI : ObjectProperty → IRI
  | .named r | .inverse r => r

/-- Whether `r` links `x` to `y` in a finite model, for a property other than the built-in ones. -/
def roleEdge (m : SROIQDModel) : ObjectProperty → m.graph.World → m.graph.World → Bool
  | .named r, x, y => m.graph.edge r x y
  | .inverse r, x, y => m.graph.edge r y x

/-- `f` at every `r`-successor of `w` and `dflt` at every other world, or `none` when `r` is a
    built-in property or `f` is undecided at a successor. -/
def succFlags (m : SROIQDModel) (r : ObjectProperty) (w : m.graph.World)
    (f : m.graph.World → Option Bool) (dflt : Bool) : Option (List Bool) :=
  if atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty then none
  else m.graph.worlds.mapM fun y => if roleEdge m r w y then f y else some dflt

/-- The number of `dp`-values of `w` in the range `dr`. -/
def countValues (m : SROIQDModel) (w : m.graph.World) (dp : IRI) (dr : DataRange) : Option Nat :=
  if dp == topDataProperty || dp == bottomDataProperty then none
  else (DataRanges.compile dr).map fun c => ((m.dataValues dp w).filter c.holds).length

/-- Evaluate an OWL 2 `ClassExpr` at world `w` in a finite `SROIQDModel`. -/
def evalClassExprInModel (m : SROIQDModel) (w : m.graph.World) : ClassExpr → Option Bool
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
  | .dataAll dp dr =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else (DataRanges.compile dr).map fun c => (m.dataValues dp w).all c.holds
  | .dataMin n dp dr => (countValues m w dp dr).map fun k => decide (n ≤ k)
  | .dataMax n dp dr => (countValues m w dp dr).map fun k => !decide (n + 1 ≤ k)
  | .dataExact n dp dr =>
    (countValues m w dp dr).map fun k => decide (n ≤ k) && !decide (n + 1 ≤ k)
  | .objectSome r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map (·.any id)
  | .objectAll r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) true).map (·.all id)
  | .objectMin n r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map fun bs =>
      decide (n ≤ (bs.filter id).length)
  | .objectMax n r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map fun bs =>
      !decide (n + 1 ≤ (bs.filter id).length)
  | .objectExact n r c =>
    (succFlags m r w (fun y => evalClassExprInModel m y c) false).map fun bs =>
      decide (n ≤ (bs.filter id).length) && !decide (n + 1 ≤ (bs.filter id).length)

/-- Evaluate whether a ground SWRL atom holds in a finite `SROIQDModel`. -/
def evalGroundAtomInModel (m : SROIQDModel) : SWRLAtom → Option Bool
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
def candidateIndsForVar (m : SROIQDModel) (namedInds : List IRI)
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

def filteredVarAssignments (m : SROIQDModel) (namedInds : List IRI)
    (body : List SWRLAtom) : List IRI → List (List (IRI × IRI))
  | [] => [[]]
  | v :: vs =>
    let cands := candidateIndsForVar m namedInds body v
    if cands.isEmpty then []
    else
      let rest := filteredVarAssignments m namedInds body vs
      cands.flatMap fun a => rest.map fun env => (v, a) :: env

/-- Outcome of checking one ground rule instance in a finite model. -/
inductive GroundCheck where
  | ok
  | violated
  | unknown
  deriving DecidableEq

/-- The body of a ground instance: `some false` if an atom is false, otherwise `none` if an atom
    cannot be evaluated, otherwise `some true`. -/
private def groundBodyStatus (m : SROIQDModel) : List SWRLAtom → Option Bool
  | [] => some true
  | b :: bs =>
    match evalGroundAtomInModel m b with
    | some false => some false
    | some true => groundBodyStatus m bs
    | none => if groundBodyStatus m bs == some false then some false else none

/-- The head of a ground instance whose body holds: the first atom that is not true decides. -/
private def groundHeadStatus (m : SROIQDModel) : List SWRLAtom → GroundCheck
  | [] => .ok
  | h :: hs =>
    match evalGroundAtomInModel m h with
    | some true => groundHeadStatus m hs
    | some false => .violated
    | none => .unknown

/-- Check one ground rule instance in `m`. -/
private def checkGroundRule (m : SROIQDModel) (gr : SWRLRule) : GroundCheck :=
  match groundBodyStatus m gr.body with
  | some false => .ok
  | none => .unknown
  | some true => groundHeadStatus m gr.head

/-- The ground instance of `r` for an assignment of its variables to named individuals. -/
def groundInstance (r : SWRLRule) (env : List (IRI × IRI)) : SWRLRule :=
  r.subst (env.map fun (v, a) => (v, Individual.named a)) []

inductive ScanResult where
  | abort
  | full (acc : List SWRLRule)
  | cont (acc : List SWRLRule)

/-- Check the instances of `r` for `envs`, collecting violated ones (newest first) in `acc`. -/
def scanInstances (m : SROIQDModel) (maxBatch : Nat) (r : SWRLRule) :
    List (List (IRI × IRI)) → List SWRLRule → ScanResult
  | [], acc => .cont acc
  | env :: envs, acc =>
    let gr := groundInstance r env
    match checkGroundRule m gr with
    | .ok => scanInstances m maxBatch r envs acc
    | .unknown => .abort
    | .violated =>
      if (gr :: acc).length ≥ maxBatch then .full (gr :: acc)
      else scanInstances m maxBatch r envs (gr :: acc)

/-- Check the data assignments of a data-variable/built-in rule instance `r1` (no individual
    variables) in `m`, collecting violated concrete ground rules (newest first) in `acc`. -/
def scanDataEnvs (m : SROIQDModel) (maxBatch : Nat) (r1 : SWRLRule) :
    List (List (IRI × Value)) → List SWRLRule → ScanResult
  | [], acc => .cont acc
  | envD :: envsD, acc =>
    match DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD with
    | .ok => scanDataEnvs m maxBatch r1 envsD acc
    | .unknown => .abort
    | .violated =>
      match DataModelCheck.buildViolatedDataRules r1 envD with
      | none => .abort
      | some grs =>
        let acc' := grs ++ acc
        if acc'.length ≥ maxBatch then .full acc'
        else scanDataEnvs m maxBatch r1 envsD acc'

/-- Check the instances of a rule `r` with data variables or built-ins for individual
    assignments `envsI`, enumerating model data values per instance. -/
def scanDataInstances (m : SROIQDModel) (maxBatch : Nat) (r : SWRLRule) :
    List (List (IRI × IRI)) → List SWRLRule → ScanResult
  | [], acc => .cont acc
  | env :: envs, acc =>
    let r1 := groundInstance r env
    match DataModelCheck.enumDataEnvs m r1.body r1.dVars with
    | none => .abort
    | some envsD =>
      match scanDataEnvs m maxBatch r1 envsD acc with
      | .abort => .abort
      | .full acc' => .full acc'
      | .cont acc' => scanDataInstances m maxBatch r envs acc'

def scanRules (m : SROIQDModel) (namedInds : List IRI) (maxBatch : Nat) :
    List SWRLRule → List SWRLRule → Option (List SWRLRule)
  | [], acc => some acc.reverse
  | r :: rs, acc =>
    let envsI := filteredVarAssignments m namedInds r.body r.iVars
    let res :=
      if r.hasDVars || r.hasBuiltins then
        scanDataInstances m maxBatch r envsI acc
      else
        scanInstances m maxBatch r envsI acc
    match res with
    | .abort => none
    | .full acc => some acc.reverse
    | .cont acc => scanRules m namedInds maxBatch rs acc

/-- Find violated ground instances of multi-variable SWRL rules in a verified finite model `m`
    (batched up to `maxBatch` per CEGAR round).
    Returns `some []` if all groundings are verified satisfied in `m`,
    `some grs` (non-empty) if violated ground instances are found, or `none` if uncertain.
    `some []` is proved sound by `findViolatedGroundRules_sound`. -/
def findViolatedGroundRules (m : SROIQDModel) (namedInds : List IRI)
    (rules : List SWRLRule) (maxBatch : Nat := 64) : Option (List SWRLRule) :=
  scanRules m namedInds maxBatch rules []

/-- Replace occurrences of a specific named individual `ind` with a fresh variable `v` in an `IArg`. -/
def abstractIndIArg (ind v : IRI) : IArg → IArg
  | .ind (.named x) => if x == ind then .var v else .ind (.named x)
  | a => a

def abstractIndAtom (ind v : IRI) : SWRLAtom → SWRLAtom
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
def encodeSingleHeadGroundRuleSmart (gr : SWRLRule) : Option (List Axiom) :=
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
def encodeGroundRuleSmart (gr : SWRLRule) : Option (List Axiom) :=
  if gr.head.length ≤ 1 then
    encodeSingleHeadGroundRuleSmart gr
  else
    (gr.head.mapM fun h => encodeSingleHeadGroundRuleSmart { body := gr.body, head := [h] }).map List.flatten

/-- A model found by the fast check's CEGAR loop: `model` passed `checkModel` for the normalized
    `ontology` (the input ontology, the statically encoded rules and the ground rule instances the
    loop added) and satisfies every ground instance of `lazyRules` over `namedInds` (`rulesOk`).
    `roleRules` / `chains` are the normalized RBox, `closed` its role closure and `simpleRoles`
    the roles already checked simple against it. -/
structure FastWitness where
  ontology : Ontology
  model : SROIQDModel
  namedInds : List IRI
  lazyRules : List SWRLRule
  rulesOk : findViolatedGroundRules model namedInds lazyRules = some []
  roleRules : Sabrina.ALC.RoleTheory
  chains : List Sabrina.RoleChains.Chain
  closed : Sabrina.ALC.RoleTheory
  simpleRoles : List Sabrina.ALC.OrientedRole

/-- Encode the static rules: each is lowered directly (unary encoding of its roll-up, or the
    DL-safe encoding when small), or kept for lazy instantiation. Returns the axioms and the
    lazy rules. -/
def staticPass (namedInds : List IRI) :
    List SWRLRule → List Axiom → List SWRLRule → Except String (List Axiom × List SWRLRule)
  | [], axs, lazy => .ok (axs, lazy)
  | r :: rs, axs, lazy =>
    if namedInds.length > 1 && !r.iVars.isEmpty then
      -- Use verified lazy CEGAR when > 1 named individual to avoid `oneOf(N)` GCI branching
      staticPass namedInds rs axs (lazy ++ [r])
    else
      let rInd := rollupLocalIndVars namedInds r
      match encodeUnaryRule namedInds rInd with
      | some a => staticPass namedInds rs (axs ++ a) lazy
      | none =>
        let estSize := namedInds.length ^ rInd.iVars.length
        if rInd.iVars.isEmpty || estSize ≤ 64 then
          match encodeDLSafeRule namedInds rInd with
          | some a => staticPass namedInds rs (axs ++ a) lazy
          | none => throw "failed to encode DL-safe SWRL rule"
        else staticPass namedInds rs axs (lazy ++ [rInd])

/-- `owl:real` atoms or built-in data properties in a normalized problem: the CEGAR loop then
    stops, since its finite models are `datatypeMap` models. -/
def problemHasRealOrBuiltIn (p : Problem) : Bool :=
  p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
  p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)

/-- The lazy CEGAR loop: decide `baseOnt ++ activeAxs` with the tableau; on a model, check the
    lazy rules' ground instances in it and add the encodings of the violated ones. `none` means
    the loop stopped without an answer (out of rounds, no evidence, or nothing to add).
    `realGate` is checked on `activeAxs` each round: when the input is certified for the official
    semantics, the loop answers only while its ontology stays real-free. -/
def cegarLoop (baseOnt : Ontology) (namedInds : List IRI) (lazyRules : List SWRLRule)
    (realGate : Ontology → Bool) : Nat → List Axiom → Option (Option Bool × Option FastWitness)
  | 0, _ => none
  | n + 1, activeAxs =>
    let curOnt := baseOnt ++ activeAxs
    if !realGate activeAxs then none else
    match Normalize.normalizeWithDefs curOnt with
    | some (_, p) =>
      -- Only trust finite `datatypeMap` countermodels when `owl:real` / built-in data props aren't in play
      if problemHasRealOrBuiltIn p then none else
      let fallbackUnsat (_ : Unit) : Option (Option Bool × Option FastWitness) :=
        if Classification.fastConsistencyCheck curOnt == some false then some (some false, none)
        else none
      let limits := SROIQD.Limits.forProblem p
      match SROIQD.propose p limits with
      | some ev =>
        if SROIQD.checkEvidence p limits.worlds ev then
          match ev with
          | .model m =>
            match hRules : findViolatedGroundRules m namedInds lazyRules with
            | some [] => -- Verified model satisfies all SWRL rules!
              let w : FastWitness := {
                ontology := curOnt
                model := m
                namedInds := namedInds
                lazyRules := lazyRules
                rulesOk := hRules
                roleRules := p.rules
                chains := p.chains
                closed := Sabrina.ALC.roleClosure p.rules
                simpleRoles := p.simpleRoles }
              some (some true, some w)
            | some grs =>
              let added := grs.filterMap encodeGroundRuleSmart
              if added.isEmpty then none
              else cegarLoop baseOnt namedInds lazyRules realGate n (activeAxs ++ added.flatten)
            | none => none
          -- Sound UNSAT: every axiom in `activeAxs` is a proved consequence of `lazyRules`
          | .refutation _ _ => some (some false, none)
        else fallbackUnsat ()
      | none => fallbackUnsat ()
    | none => none

/-- `fastConsistencyCheck`, except that when `cert` holds an ontology that is not real-free goes
    to the exact `decideRealOntology?`: the fast check decides `datatypeMap`. -/
def consistencyForCert (cert : Bool) (x : Ontology) : Option Bool :=
  if cert && !x.realFree then decideRealOntology? x else Classification.fastConsistencyCheck x

/-- Fast verified CEGAR consistency solver for OWL 2 DL + DL-Safe SWRL rules:
    - Small rules (≤ 8 named individuals and compact unary/rolled-up form) are lowered directly.
    - Larger ABoxes (`namedInds.length > 8`) or multi-variable rules are instantiated lazily via
      verified CEGAR only when violated by a kernel-verified countermodel `m`, falling back to
      exact smart encoding + `fastConsistencyCheck` if limits are reached (preserving soundness,
      completeness, and termination).
    A satisfiable verdict reached by the CEGAR loop also returns its verified model
    (`FastWitness`), which later checks can reuse.
    `cert` is the runtime condition for answers under the official semantics (real-free input,
    real-safe rules); under it, every `datatypeMap` step is run only on real-free ontologies. -/
-- Pure data-aware CEGAR consistency check for open-data-source SWRL rules: runs `cegarLoop`
-- directly on rolled-up rules without incomplete concrete grounding.
def decideWithSWRLDataCegar? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) := do
  if rules.isEmpty then
    return (Classification.fastConsistencyCheck o, none)
  if let some err := diagnoseDLSafeRules rules then
    throw err
  let cert := o.realFree && rulesRealSafeBuiltins rules
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let (staticAxs, lazyObj) ← staticPass namedInds (static.map Prod.snd) [] []
  let lazyAll := lazyObj ++ concrete.map Prod.snd
  let baseOnt := o ++ staticAxs
  if lazyAll.isEmpty then
    return (consistencyForCert cert baseOnt, none)
  if !cert || (baseOnt.realFree && rulesRealSafeBuiltins lazyAll) then
    if let some res := cegarLoop baseOnt namedInds lazyAll
        (fun active => !cert || active.realFree) 32 [] then
      return res
  return (none, none)

def decideWithSWRLFastWitness? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool × Option FastWitness) := do
  if rules.isEmpty then
    return (Classification.fastConsistencyCheck o, none)
  if let some err := diagnoseDLSafeRules rules then
    throw err
  let cert := o.realFree && rulesRealSafeBuiltins rules
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  -- C.1 Tier 1: when concrete grounding is not exact on open data sources, try exact
  -- data-aware CEGAR first before falling back to incomplete concrete grounding.
  if !concreteGroundingExact o rules && !concrete.isEmpty && rulesRealSafeBuiltins rules &&
      !rules.any SWRLRule.hasTemporalBuiltin then
    if let .ok (some b, w) := decideWithSWRLDataCegar? o namedInds rules then
      return (some b, w)
  let grounded ← groundConcreteRules o namedInds concrete (static.flatMap fun (_, r) => headDataCandidates r)
  let (staticAxs, lazyRules) ← staticPass namedInds (static.map Prod.snd) (grounded.map Prod.fst) []
  let baseOnt := o ++ staticAxs
  if lazyRules.isEmpty then
    return (consistencyForCert cert baseOnt, none)
  -- Verified lazy CEGAR loop for larger ABoxes / multi-variable rules
  let cegar :=
    if !cert || (baseOnt.realFree && rulesRealSafeBuiltins lazyRules) then
      cegarLoop baseOnt namedInds lazyRules
        (fun active => !cert || active.realFree) 32 []
    else none
  if let some res := cegar then return res
  -- Fallback: guarded nominal-anchored exact encoding + fast/exact decision
  -- (guarantees completeness & termination without `ObjectOneOf(namedInds)` blowup)
  let useAuxGuard := namedInds.length > 1
  let guardCls? :=
    if useAuxGuard then
      let g := freshGuardClass baseOnt lazyRules
      if g != thing && g != nothing && !ontologyHasClass g baseOnt && !rulesHaveClass g lazyRules then
        some g
      else none
    else none
  let guardExpr : ClassExpr := match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom := match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  match groundAllRulesWithGuard namedInds guardExpr lazyRules with
  | some ruleAxs => return (consistencyForCert cert (baseOnt ++ (guardAxs ++ ruleAxs)), none)
  | none => throw "failed to encode DL-safe SWRL rule"


/-- The conditions the CEGAR loop puts on a normalized problem before trusting a model of it:
    no `owl:real` or built-in data properties, and simple roles. Simplicity is checked from the
    cached closure when the RBox is unchanged, since it depends only on the RBox; then only roles
    not checked before are checked. -/
def FastWitness.problemOk (w : FastWitness) (p : Problem) : Bool :=
  let hasRealOrBuiltIn :=
    p.allDataAtoms.any (fun | .datatype t | .restriction t _ => t == owlReal | _ => false) ||
    p.allDataProps.any (fun dp => dp == topDataProperty || dp == bottomDataProperty)
  let simple :=
    if p.rules == w.roleRules && p.chains == w.chains then
      (p.simpleRoles.filter (!w.simpleRoles.contains ·)).all fun r =>
        (Sabrina.RoleChains.SimpleRoles.firstComposite w.closed w.chains r).isNone
    else p.checkSimple
  !hasRealOrBuiltIn && simple

/-- Whether the witness model also satisfies `extra`: the same checks the CEGAR loop used to
    accept it (`checkModel` on the normalized ontology, now with `extra`, simple roles, no
    `owl:real` or built-in data properties; every ground rule instance is satisfied by `rulesOk`). A `true`
    answer shows `ontology ++ extra` satisfiable with the rules, on the same basis as the fast
    check's own satisfiable verdict. `extra` may only name individuals the rules range over. -/
def FastWitness.satisfies (w : FastWitness) (extra : List Axiom) : Bool :=
  (extra.flatMap axiomNamedInds).all (w.namedInds.contains ·) &&
  match Normalize.normalizeWithDefs (w.ontology ++ extra) with
  | some (_, p) =>
    -- The rules need no new check: `model`, `namedInds` and `lazyRules` are unchanged (`rulesOk`).
    w.problemOk p && checkModel p w.model
  | none => false

/-- Whether `s` occurs as a class or property name anywhere in `c`. -/
private def classExprMentions (s : IRI) : ClassExpr → Bool
  | .named c => c == s
  | .complement c => classExprMentions s c
  | .intersection a b | .union a b => classExprMentions s a || classExprMentions s b
  | .oneOf _ => false
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    atomRoleIRI r == s || classExprMentions s c
  | .objectValue r _ | .objectSelf r => atomRoleIRI r == s
  | .dataSome p _ | .dataAll p _ | .dataValue p _ | .dataMin _ p _ | .dataMax _ p _
  | .dataExact _ p _ => p == s

private def atomMentions (s : IRI) : SWRLAtom → Bool
  | .classAtom c _ => classExprMentions s c
  | .objectPropertyAtom r _ _ => atomRoleIRI r == s
  | .dataPropertyAtom p _ _ => p == s
  | .dataRangeAtom .. | .sameIndividualAtom .. | .differentIndividualsAtom .. | .builtinAtom .. => false

private def ruleMentions (s : IRI) (r : SWRLRule) : Bool :=
  r.body.any (atomMentions s) || r.head.any (atomMentions s)

private def modelWithGraph (m : SROIQDModel) (atoms : List (String × m.graph.World))
    (edges : List (String × m.graph.World × m.graph.World))
    (dataEdges : List (String × m.graph.World × Value) := m.dataEdges) : SROIQDModel :=
  { graph := { additionalWorlds := m.graph.additionalWorlds, atoms, edges }
    nominals := m.nominals, anons := m.anons, dataEdges }

/-- Reflexive-transitive closure of told named `SubClassOf` / `EquivalentClasses` in `o`:
    when `up = true`, returns `c` and all told superclasses of `c`; when `up = false`,
    returns `c` and all told subclasses of `c` (excluding `owl:Thing` and `owl:Nothing`). -/
private def toldClassClosure (o : Ontology) (up : Bool) (c : IRI) : List IRI := Id.run do
  let mut adj : Std.HashMap IRI (Array IRI) := {}
  let addEdge (adj : Std.HashMap IRI (Array IRI)) (u v : IRI) : Std.HashMap IRI (Array IRI) :=
    if u == thing || u == nothing || v == thing || v == nothing then adj
    else adj.alter u fun prev => some ((prev.getD #[]).push v)
  for ax in o do
    match ax with
    | .subClassOf (.named a) (.named b) =>
      adj := if up then addEdge adj a b else addEdge adj b a
    | .equivalentClasses cs =>
      let named := cs.filterMap fun | .named x => some x | _ => none
      match named with
      | a :: rest =>
        for b in rest do
          adj := addEdge (addEdge adj a b) b a
      | [] => pure ()
    | _ => pure ()
  let mut visited : Std.HashSet IRI := ({} : Std.HashSet IRI).insert c
  let mut queue : Array IRI := #[c]
  let mut head : Nat := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for nxt in adj.getD cur #[] do
      if !visited.contains nxt then
        visited := visited.insert nxt
        queue := queue.push nxt
  return queue.toList

/-- Reflexive-transitive closure of told `SubDataPropertyOf` / `EquivalentDataProperties` in `o`:
    when `up = true`, returns `dp` and all told super-properties; when `up = false`,
    returns `dp` and all told sub-properties (excluding `topDataProperty` / `bottomDataProperty`). -/
private def toldDataPropClosure (o : Ontology) (up : Bool) (dp : IRI) : List IRI := Id.run do
  let mut adj : Std.HashMap IRI (Array IRI) := {}
  let addEdge (adj : Std.HashMap IRI (Array IRI)) (u v : IRI) : Std.HashMap IRI (Array IRI) :=
    if u == topDataProperty || u == bottomDataProperty ||
       v == topDataProperty || v == bottomDataProperty then adj
    else adj.alter u fun prev => some ((prev.getD #[]).push v)
  for ax in o do
    match ax with
    | .subDataProperty a b =>
      adj := if up then addEdge adj a b else addEdge adj b a
    | .equivalentDataProperties dps =>
      match dps with
      | a :: rest =>
        for b in rest do
          adj := addEdge (addEdge adj a b) b a
      | [] => pure ()
    | _ => pure ()
  let mut visited : Std.HashSet IRI := ({} : Std.HashSet IRI).insert dp
  let mut queue : Array IRI := #[dp]
  let mut head : Nat := 0
  while head < queue.size do
    let cur := queue[head]!
    head := head + 1
    for nxt in adj.getD cur #[] do
      if !visited.contains nxt then
        visited := visited.insert nxt
        queue := queue.push nxt
  return queue.toList

/-- The edges an object fact `r(a, b)` forces through the role hierarchy `closed`: one per
    super-role of `r` (for an addition) or sub-role (for a removal), oriented by inverses. -/
private def hierarchyEdges (m : SROIQDModel) (closed : Sabrina.ALC.RoleTheory) (up : Bool)
    (r : ObjectProperty) (a b : IRI) : List (String × m.graph.World × m.graph.World) :=
  let base : Sabrina.ALC.OrientedRole := match r with
    | .named n => (n, false)
    | .inverse n => (n, true)
  let related := base :: closed.filterMap fun (x, y) =>
    if up then (if x == base then some y else none) else (if y == base then some x else none)
  related.filterMap fun (n, inv) =>
    if n == topObjectProperty || n == bottomObjectProperty then none
    else some (if inv then (n, m.nomVal b, m.nomVal a) else (n, m.nomVal a, m.nomVal b))

/-- The model with one class assertion added with its told superclasses (or removed with its told
    subclasses), one object fact added/removed with its role-hierarchy closure, or one data
    assertion added/removed with its data-property hierarchy closure; and the names that changed. -/
private def patchModel (o : Ontology) (m : SROIQDModel) (closed : Sabrina.ALC.RoleTheory) :
    Axiom → Option (SROIQDModel × List IRI)
  | .classAssertion (.named c) (.named a) =>
    if c == thing || c == nothing then none
    else
      let cs := toldClassClosure o true c
      let added := cs.map fun d => (d, m.nomVal a)
      some (modelWithGraph m (added ++ m.graph.atoms) m.graph.edges m.dataEdges, cs)
  | .classAssertion (.complement (.named c)) (.named a) =>
    if c == thing || c == nothing then none
    else
      let cs := toldClassClosure o false c
      let removed := cs.map fun d => (d, m.nomVal a)
      some (modelWithGraph m (m.graph.atoms.filter (!removed.contains ·)) m.graph.edges m.dataEdges, cs)
  | .objectAssertion r (.named a) (.named b) =>
    if atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty then none
    else
      let es := hierarchyEdges m closed true r a b
      some (modelWithGraph m m.graph.atoms (es ++ m.graph.edges) m.dataEdges, es.map (·.1))
  | .negativeObjectAssertion r (.named a) (.named b) =>
    if atomRoleIRI r == topObjectProperty || atomRoleIRI r == bottomObjectProperty then none
    else
      let es := hierarchyEdges m closed false r a b
      some (modelWithGraph m m.graph.atoms (m.graph.edges.filter (!es.contains ·)) m.dataEdges, es.map (·.1))
  | .dataAssertion dp (.named a) lit =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else match decodeLiteral lit with
      | none => none
      | some v =>
        let ps := toldDataPropClosure o true dp
        let added := ps.map fun p => (p, m.nomVal a, v)
        some (modelWithGraph m m.graph.atoms m.graph.edges (added ++ m.dataEdges), ps)
  | .negativeDataAssertion dp (.named a) lit =>
    if dp == topDataProperty || dp == bottomDataProperty then none
    else match decodeLiteral lit with
      | none => none
      | some v =>
        let ps := toldDataPropClosure o false dp
        let removed := ps.map fun p => (p, m.nomVal a, v)
        some (modelWithGraph m m.graph.atoms m.graph.edges (m.dataEdges.filter (!removed.contains ·)), ps)
  | _ => none

/-- Whether a one-fact change of the witness model satisfies `ontology ++ [ax]`, for a class,
    object property, or data property assertion (or its negation) `ax` on named individuals: the
    changed model passes `checkModel` on the normalized ontology with `ax`, and every ground
    instance of the rules that mention a changed name holds in it. Instances of the other rules
    evaluate as in the original model, where `rulesOk` showed them all satisfied. A `true` answer
    shows `ontology ++ [ax]` satisfiable with the rules, on the same basis as `satisfies`. -/
def FastWitness.satisfiesPatched (w : FastWitness) (ax : Axiom) : Bool :=
  (axiomNamedInds ax).all (w.namedInds.contains ·) &&
  match patchModel w.ontology w.model w.closed ax with
  | none => false
  | some (m', changed) =>
    match Normalize.normalizeWithDefs (w.ontology ++ [ax]) with
    | none => false
    | some (_, p) =>
      w.problemOk p && checkModel p m' &&
        findViolatedGroundRules m' w.namedInds
          (w.lazyRules.filter fun r => changed.any (ruleMentions · r) || r.hasDVars || r.hasBuiltins) == some []

/-- `decideWithSWRLFastWitness?` without the model. -/
def decideWithSWRLFast? (o : Ontology) (namedInds : List IRI) (rules : List SWRLRule) :
    Except String (Option Bool) :=
  (·.1) <$> decideWithSWRLFastWitness? o namedInds rules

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

/-! ### 8a. Elimination of Inert Head-Object-Property DL-Safe Rules -/

def objPropMentions (s : IRI) : ObjectProperty → Bool
  | .named r | .inverse r => r == s

def classExprHasObjProp (s : IRI) : ClassExpr → Bool
  | .named _ | .oneOf _ | .dataSome .. | .dataAll .. | .dataValue ..
  | .dataMin .. | .dataMax .. | .dataExact .. => false
  | .complement c => classExprHasObjProp s c
  | .intersection a b | .union a b => classExprHasObjProp s a || classExprHasObjProp s b
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
    objPropMentions s r || classExprHasObjProp s c
  | .objectValue r _ | .objectSelf r => objPropMentions s r

def axiomHasObjProp (s : IRI) : Axiom → Bool
  | .subClassOf a b => classExprHasObjProp s a || classExprHasObjProp s b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.any (classExprHasObjProp s)
  | .subObjectProperty a b | .inverseObjectProperties a b => objPropMentions s a || objPropMentions s b
  | .subObjectPropertyChain bs sup => bs.any (objPropMentions s) || objPropMentions s sup
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.any (objPropMentions s)
  | .objectPropertyDomain r c | .objectPropertyRange r c => objPropMentions s r || classExprHasObjProp s c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r | .reflexiveObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => objPropMentions s r
  | .dataPropertyDomain _ c | .classAssertion c _ => classExprHasObjProp s c
  | .hasKey c rs _ => classExprHasObjProp s c || rs.any (objPropMentions s)
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => objPropMentions s r
  | .subDataProperty .. | .equivalentDataProperties .. | .disjointDataProperties ..
  | .dataPropertyRange .. | .functionalDataProperty .. | .datatypeDefinition ..
  | .sameIndividuals .. | .differentIndividuals .. | .dataAssertion .. | .negativeDataAssertion .. => false

def atomHasObjProp (s : IRI) : SWRLAtom → Bool
  | .classAtom c _ => classExprHasObjProp s c
  | .objectPropertyAtom r _ _ => objPropMentions s r
  | _ => false

def ruleHasObjProp (s : IRI) (r : SWRLRule) : Bool :=
  r.body.any (atomHasObjProp s) || r.head.any (atomHasObjProp s)

def bodyImpliesClass (o : Ontology) (body : List SWRLAtom) (v : IRI) (c : ClassExpr) : Bool :=
  body.any fun
    | .classAtom c' (.var v') => v' == v && c' == c
    | .objectPropertyAtom p a1 a2 =>
      (a1 == .var v && o.any (fun | .objectPropertyDomain p' c' => p' == p && c' == c | _ => false)) ||
      (a2 == .var v && o.any (fun | .objectPropertyRange p' c' => p' == p && c' == c | _ => false))
    | _ => false

/-- True when a DL-safe rule `body → s(vx, vz)` writes exclusively to a fresh/inert object
    property `s` that is never read by any rule or negatively constrained in `o` (allowing
    positive assertions and `ObjectPropertyDomain`/`ObjectPropertyRange` axioms already
    implied by `body`). Such rules can be eliminated without changing consistency or any
    class-expression entailment not mentioning `s`. -/
def isInertHeadObjPropRule (o : Ontology) (rules : List SWRLRule) (r : SWRLRule) : Bool :=
  match r.head with
  | [.objectPropertyAtom (.named s) (.var vx) (.var vz)] =>
    s != topObjectProperty && s != bottomObjectProperty &&
    !r.body.any (atomHasObjProp s) &&
    rules.all (fun r' => r' == r || !ruleHasObjProp s r') &&
    o.all fun ax =>
      !axiomHasObjProp s ax ||
      match ax with
      | .objectPropertyDomain (.named s') d =>
        s' == s && !classExprHasObjProp s d && bodyImpliesClass o r.body vx d
      | .objectPropertyRange (.named s') d =>
        s' == s && !classExprHasObjProp s d && bodyImpliesClass o r.body vz d
      | .objectAssertion (.named s') _ _ => s' == s
      | _ => false
  | _ => false

def extendObjProp {dm : DatatypeMap} (i : Interpretation dm) (s : IRI)
    (hsTop : s ≠ topObjectProperty) (hsBot : s ≠ bottomObjectProperty)
    (extra : i.Object → i.Object → Prop) : Interpretation dm where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes := i.classes
  objectProperties := fun p x y => if p = s then i.objectProperties s x y ∨ extra x y else i.objectProperties p x y
  dataProperties := i.dataProperties
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := i.thingExt
  nothingExt := i.nothingExt
  topObjectExt := fun x y => by simp [Ne.symm hsTop, i.topObjectExt]
  bottomObjectExt := fun x y => by simp [Ne.symm hsBot, i.bottomObjectExt]
  topDataExt := i.topDataExt
  bottomDataExt := i.bottomDataExt
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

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

/-- Eliminate all head-property-inert DL-safe rules from `rules`. -/
def dropInertHeadObjPropRules (o : Ontology) (rules : List SWRLRule) : List SWRLRule :=
  rules.filter fun r => !isInertHeadObjPropRule o rules r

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

/-- Split rules into eagerly encoded axioms and lazy rules: a rule whose individual roll-up keeps
    two or more variables on a larger ABox, or whose encoding exceeds `eagerBudget`, stays lazy. -/
def splitEagerLazy (namedInds : List IRI) (guardExpr : ClassExpr) (eagerBudget : Nat) :
    List SWRLRule → List Axiom × List SWRLRule
  | [] => ([], [])
  | r :: rs =>
    let (e, l) := splitEagerLazy namedInds guardExpr eagerBudget rs
    if (rollupLocalIndVarsWithGuard guardExpr r).iVars.length ≥ 2 && namedInds.length > 1 then
      (e, r :: l)
    else
      match encodeDLSafeRuleWithGuard namedInds guardExpr r eagerBudget with
      | some axs => (axs ++ e, l)
      | none => (e, r :: l)

/-- Partition DL-safe SWRL rules into eagerly lowered axioms (rules that encode compactly
    within `eagerBudget`) and remaining `lazyRules` to be instantiated on demand via CEGAR. -/
def partitionSWRLRulesForCEGAR (o : Ontology) (namedInds : List IRI)
    (rules : List SWRLRule) (extraForbidden : List IRI := [])
    (eagerBudget : Nat := 512) :
    Except String (Option IRI × List Axiom × List Axiom × List SWRLRule) := do
  if let some err := diagnoseDLSafeRules rules then throw err
  let activeRules := dropInertHeadObjPropRules o rules
  let rolled := activeRules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition (fun (_, r) => needsConcreteGrounding r)
  let useAuxGuard := namedInds.length > 1 && static.any (fun (_, r) => !r.iVars.isEmpty)
  let guardCls? : Option IRI :=
    if useAuxGuard then some (freshGuardClass o activeRules extraForbidden) else none
  let guardExpr : ClassExpr :=
    match guardCls? with
    | some g => .named g
    | none => .oneOf (namedInds.map Individual.named)
  let guardAxs : List Axiom :=
    match guardCls? with
    | some g => dlSafeGuardAssertions g namedInds
    | none => []
  let (eagerAxs, lazyRules) := splitEagerLazy namedInds guardExpr eagerBudget (static.map Prod.snd)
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
          | .refutation _ _ => .refuted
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

/-! ### 9. Soundness of the ground rule check

`findViolatedGroundRules m namedInds rules = some []` means every DL-safe rule in `rules` holds
in the interpretation of `m` (`findViolatedGroundRules_sound`). With `checkModel` on the
normalized ontology this gives satisfiability with the rules
(`satisfiableWithRules_of_checkModel`), which backs the verdicts of `FastWitness.satisfies`
and `FastWitness.satisfiesPatched`. The interpretation is `m.toInterpretation` with the defined
datatypes of the ontology reinterpreted (`Normalize.withExpandedDefs`), so that it also models
the ontology before datatype unfolding. -/

/-- The interpretation of a finite model, with the defined datatypes `defs` expanded. -/
private abbrev modelInterp (m : SROIQDModel) (defs : Normalize.DatatypeDefs)
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none) : Interpretation datatypeMap :=
  Normalize.withExpandedDefs m.toInterpretation defs hlit hbi

private theorem mem_dataValues_iff' (m : SROIQDModel) (dp : IRI) (x : m.graph.World) (v : Value) :
    v ∈ m.dataValues dp x ↔ m.hasDataEdge dp x v = true := by
  simp only [SROIQDModel.dataValues, SROIQDModel.hasDataEdge, List.mem_eraseDups,
    List.mem_filterMap, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨r, w, val⟩, hmem, hif⟩
    split at hif
    · rename_i hcond
      cases hif
      exact ⟨(r, w, val), hmem, hcond, rfl⟩
    · cases hif
  · rintro ⟨⟨r, w, val⟩, hmem, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨(r, w, val), hmem, by simp⟩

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
  simp only [List.mem_map, mem_dataValues_iff']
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
      simp only [classHolds, List.any_eq_true, mem_dataValues_iff', h1, h2, ↓reduceIte]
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
      simp only [classHolds, List.all_eq_true, mem_dataValues_iff', h1, h2, ↓reduceIte]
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
    ∀ body, groundBodyStatus m body = some false → ∃ b ∈ body, evalGroundAtomInModel m b = some false
  | [], h => by simp [groundBodyStatus] at h
  | b :: bs, h => by
    simp only [groundBodyStatus] at h
    cases he : evalGroundAtomInModel m b with
    | none =>
      simp only [he] at h
      by_cases hr : groundBodyStatus m bs = some false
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
    ∀ head, groundHeadStatus m head = .ok → ∀ h ∈ head, evalGroundAtomInModel m h = some true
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
    ∀ envs acc acc', scanInstances m maxBatch r envs acc = .full acc' → acc' ≠ []
  | [], _, _, h => by simp [scanInstances] at h
  | env :: envs, acc, acc', h => by
    simp only [scanInstances] at h
    cases hc : checkGroundRule m (groundInstance r env) with
    | ok => simp only [hc] at h; exact scanInstances_full_ne envs acc acc' h
    | unknown => simp [hc] at h
    | violated =>
      simp only [hc] at h
      split at h
      · cases h; simp
      · exact scanInstances_full_ne envs _ acc' h

private theorem scanInstances_cont_nil {maxBatch : Nat} {r : SWRLRule} :
    ∀ envs acc, scanInstances m maxBatch r envs acc = .cont [] →
      acc = [] ∧ ∀ env ∈ envs, checkGroundRule m (groundInstance r env) = .ok
  | [], acc, h => by simp [scanInstances] at h; exact ⟨h, by simp⟩
  | env :: envs, acc, h => by
    simp only [scanInstances] at h
    cases hc : checkGroundRule m (groundInstance r env) with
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

def ruleCheckedOk (m : SROIQDModel) (namedInds : List IRI) (r : SWRLRule) : Prop :=
  ∀ env ∈ filteredVarAssignments m namedInds r.body r.iVars,
    if r.hasDVars || r.hasBuiltins then
      ∃ envsD, DataModelCheck.enumDataEnvs m (groundInstance r env).body (groundInstance r env).dVars = some envsD ∧
        ∀ envD ∈ envsD,
          DataModelCheck.checkDataRule m (evalGroundAtomInModel m) (groundInstance r env) envD = .ok
    else
      checkGroundRule m (groundInstance r env) = .ok

theorem scanRules_nil {namedInds : List IRI} {maxBatch : Nat} :
    ∀ rules acc, scanRules m namedInds maxBatch rules acc = some [] →
      acc = [] ∧ ∀ r ∈ rules, ruleCheckedOk m namedInds r
  | [], acc, h => by
    simp only [scanRules, Option.some.injEq, List.reverse_eq_nil_iff] at h
    exact ⟨h, by simp⟩
  | r :: rs, acc, h => by
    simp only [scanRules] at h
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
      checkGroundRule m (groundInstance r env) = .ok) :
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
  cases hb : groundBodyStatus m (groundInstance r (r.iVars.map fun u => (u, f u))).body with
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
  satisfiesDLSafeRule_of_ruleCheckedOk m defs hlit hbi ((scanRules_nil m rules [] h).2 r hr)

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


/-! ### 10. Soundness of the patched witness

`patchModel` changes only atoms and edges of the names it reports as changed. A rule that
mentions none of them evaluates the same in the patched model as in the witness model, so the
witness's `rulesOk` covers it; `satisfiesPatched` re-checks the others. -/

section PatchSoundness

private theorem mem_iff_of_filter_eq {β : Type} {l l' : List β} {key : β → String} {s : String}
    (hf : l.filter (fun e => key e == s) = l'.filter (fun e => key e == s)) {e : β}
    (hk : key e = s) : e ∈ l ↔ e ∈ l' := by
  have h : ∀ k : List β, e ∈ k ↔ e ∈ k.filter (fun e => key e == s) := fun k => by
    simp [List.mem_filter, hk]
  rw [h l, h l', hf]

private theorem contains_filter_fst {α : Type} [BEq α] (s : String) (x : α) :
    ∀ k : List (String × α), k.contains (s, x) = (k.filter (fun e => e.1 == s)).contains (s, x)
  | [] => rfl
  | (k0, y) :: rest => by
    have ih := contains_filter_fst s x rest
    by_cases hk : k0 = s
    · subst hk
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.contains_cons, ih]
    · have hne : (k0 == s) = false := by simpa using hk
      have hb : ((s, x) == (k0, y)) = false := by
        show (s == k0 && x == y) = false
        have : (s == k0) = false := by
          cases h : s == k0
          · rfl
          · exact absurd (beq_iff_eq.mp h).symm hk
        simp [this]
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, List.contains_cons, hb,
        Bool.false_or, ih]

private theorem contains_eq_of_filter_eq {α : Type} [BEq α] {l l' : List (String × α)} {s : String}
    (hf : l.filter (fun e => e.1 == s) = l'.filter (fun e => e.1 == s)) (x : α) :
    l.contains (s, x) = l'.contains (s, x) := by
  rw [contains_filter_fst s x l, contains_filter_fst s x l', hf]

private theorem any_eq_of_filter_eq {β : Type} {l l' : List β} {key : β → String} {s : String}
    (hf : l.filter (fun e => key e == s) = l'.filter (fun e => key e == s)) {g : β → Bool}
    (hg : ∀ e, g e = true → key e = s) : l.any g = l'.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, hge⟩; exact ⟨e, (mem_iff_of_filter_eq hf (hg e hge)).mp he, hge⟩
  · rintro ⟨e, he, hge⟩; exact ⟨e, (mem_iff_of_filter_eq hf (hg e hge)).mpr he, hge⟩

private theorem filterMap_eq_of_filter_eq {β γ : Type} {l l' : List β} {key : β → String} {s : String}
    (hf : l.filter (fun e => key e == s) = l'.filter (fun e => key e == s)) {f : β → Option γ}
    (hnone : ∀ e, key e ≠ s → f e = none) : l.filterMap f = l'.filterMap f := by
  have h1 : ∀ xs : List β, xs.filterMap f = (xs.filter (fun e => key e == s)).filterMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hk : key x = s
      · simp only [List.filter_cons, List.filterMap_cons, hk, beq_self_eq_true, ↓reduceIte, ih]
      · have hbe : (key x == s) = false := by simpa using hk
        simp only [List.filter_cons, List.filterMap_cons, hbe, Bool.false_eq_true, ↓reduceIte, hnone x hk, ih]
  rw [h1 l, h1 l', hf]

variable {m : SROIQDModel} {atoms : List (String × m.graph.World)}
  {edges : List (String × m.graph.World × m.graph.World)}
  {dataEdges : List (String × m.graph.World × Value)} {changed : List IRI}
  (hA : ∀ s, s ∉ changed → atoms.filter (fun e => e.1 == s) = m.graph.atoms.filter (fun e => e.1 == s))
  (hE : ∀ s, s ∉ changed → edges.filter (fun e => e.1 == s) = m.graph.edges.filter (fun e => e.1 == s))
  (hD : ∀ s, s ∉ changed → dataEdges.filter (fun e => e.1 == s) = m.dataEdges.filter (fun e => e.1 == s))

private theorem indVal_patched (i : Individual) :
    (modelWithGraph m atoms edges dataEdges).indVal i = m.indVal i := rfl

include hA in
private theorem atom_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    (modelWithGraph m atoms edges dataEdges).graph.atom s x = m.graph.atom s x :=
  contains_eq_of_filter_eq (hA s hs) x

include hE in
private theorem edge_patched {s : IRI} (hs : s ∉ changed) (x y : m.graph.World) :
    (modelWithGraph m atoms edges dataEdges).graph.edge s x y = m.graph.edge s x y :=
  contains_eq_of_filter_eq (hE s hs) (x, y)

include hE in
private theorem out_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    ((modelWithGraph m atoms edges dataEdges).graph.edges.any fun (ep, src, _) => ep == s && src == x) =
      (m.graph.edges.any fun (ep, src, _) => ep == s && src == x) := by
  simp only [modelWithGraph]
  exact any_eq_of_filter_eq (key := fun e => e.1) (hE s hs) fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.1

include hE in
private theorem in_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    ((modelWithGraph m atoms edges dataEdges).graph.edges.any fun (ep, _, dst) => ep == s && dst == x) =
      (m.graph.edges.any fun (ep, _, dst) => ep == s && dst == x) := by
  simp only [modelWithGraph]
  exact any_eq_of_filter_eq (key := fun e => e.1) (hE s hs) fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.1

include hD in
private theorem hasDataEdge_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) (v : Value) :
    (modelWithGraph m atoms edges dataEdges).hasDataEdge s x v = m.hasDataEdge s x v := by
  simp only [SROIQDModel.hasDataEdge, modelWithGraph]
  exact any_eq_of_filter_eq (key := fun e => e.1) (hD s hs) fun e he => by
    simp only [Bool.and_eq_true, beq_iff_eq] at he; exact he.1.1

include hD in
private theorem dataValues_patched {s : IRI} (hs : s ∉ changed) (x : m.graph.World) :
    (modelWithGraph m atoms edges dataEdges).dataValues s x = m.dataValues s x := by
  simp only [SROIQDModel.dataValues, modelWithGraph]
  congr 1
  exact filterMap_eq_of_filter_eq (key := fun e => e.1) (hD s hs) fun e hne => by
    have hbe : (e.1 == s) = false := by simpa using hne
    simp [hbe]

include hE in
private theorem roleEdge_patched {r : ObjectProperty} (hr : atomRoleIRI r ∉ changed)
    (x y : m.graph.World) :
    roleEdge (modelWithGraph m atoms edges dataEdges) r x y = roleEdge m r x y := by
  cases r <;> exact edge_patched hE hr _ _

include hE in
private theorem succFlags_patched {r : ObjectProperty} (hr : atomRoleIRI r ∉ changed)
    (w : m.graph.World) {f g : m.graph.World → Option Bool} (hfg : ∀ y, f y = g y) (d : Bool) :
    succFlags (modelWithGraph m atoms edges dataEdges) r w f d = succFlags m r w g d := by
  obtain rfl : f = g := funext hfg
  have he : roleEdge (modelWithGraph m atoms edges dataEdges) r w = roleEdge m r w :=
    funext (roleEdge_patched hE hr w)
  unfold succFlags
  split
  · rfl
  · exact congrArg (fun e : m.graph.World → Bool =>
      m.graph.worlds.mapM fun y => if e y then f y else some d) he

include hD in
private theorem countValues_patched {dp : IRI} (hdp : dp ∉ changed) (w : m.graph.World)
    (dr : DataRange) :
    countValues (modelWithGraph m atoms edges dataEdges) w dp dr = countValues m w dp dr := by
  simp only [countValues, dataValues_patched hD hdp]

private theorem notMem_restriction {changed : List IRI} {r : ObjectProperty} {c : ClassExpr}
    (h : ∀ t ∈ changed, (atomRoleIRI r == t || classExprMentions t c) = false) :
    atomRoleIRI r ∉ changed ∧ ∀ t ∈ changed, classExprMentions t c = false :=
  ⟨fun hc => by have := h _ hc; simp at this, fun t ht => (Bool.or_eq_false_iff.mp (h t ht)).2⟩

private theorem notMem_data {changed : List IRI} {dp : IRI}
    (h : ∀ t ∈ changed, (dp == t) = false) : dp ∉ changed := fun hc => by
  have := h _ hc; simp at this

private theorem notMem_named {changed : List IRI} {c : IRI}
    (h : ∀ t ∈ changed, classExprMentions t (.named c) = false) : c ∉ changed := by
  intro hc; have := h c hc; simp [classExprMentions] at this

include hA hE hD in
private theorem evalClassExprInModel_patched :
    ∀ (c : ClassExpr) (w : m.graph.World), (∀ t ∈ changed, classExprMentions t c = false) →
      evalClassExprInModel (modelWithGraph m atoms edges dataEdges) w c = evalClassExprInModel m w c
  | .named c, w, h => by
    simp only [evalClassExprInModel, atom_patched hA (notMem_named h)]
  | .complement c, w, h => by
    simp only [evalClassExprInModel]
    rw [evalClassExprInModel_patched c w (fun t ht => by simpa [classExprMentions] using h t ht)]
  | .intersection c d, w, h => by
    have hc : ∀ t ∈ changed, classExprMentions t c = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.1
    have hd : ∀ t ∈ changed, classExprMentions t d = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.2
    simp only [evalClassExprInModel]
    rw [evalClassExprInModel_patched c w hc, evalClassExprInModel_patched d w hd]
  | .union c d, w, h => by
    have hc : ∀ t ∈ changed, classExprMentions t c = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.1
    have hd : ∀ t ∈ changed, classExprMentions t d = false := fun t ht => by
      have := h t ht; simp only [classExprMentions, Bool.or_eq_false_iff] at this; exact this.2
    simp only [evalClassExprInModel]
    rw [evalClassExprInModel_patched c w hc, evalClassExprInModel_patched d w hd]
  | .oneOf _, _, _ => rfl
  | .objectValue (.named r) ind, w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, indVal_patched, edge_patched hE hr]
  | .objectValue (.inverse r) ind, w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, indVal_patched, edge_patched hE hr]
  | .objectSelf (.named r), w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, edge_patched hE hr]
  | .objectSelf (.inverse r), w, h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [classExprMentions, atomRoleIRI] at this
    simp only [evalClassExprInModel, edge_patched hE hr]
  | .dataValue dp l, w, h => by
    have hdp : dp ∉ changed := by
      intro hm; have := h dp hm; simp [classExprMentions] at this
    simp only [evalClassExprInModel, hasDataEdge_patched hD hdp]
  | .dataSome dp dr, w, h => by
    have hdp : dp ∉ changed := by
      intro hm; have := h dp hm; simp [classExprMentions] at this
    simp only [evalClassExprInModel, dataValues_patched hD hdp]
  | .objectSome r c, w, h | .objectAll r c, w, h | .objectMin _ r c, w, h
  | .objectMax _ r c, w, h | .objectExact _ r c, w, h => by
    obtain ⟨hr, hc⟩ := notMem_restriction h
    simp only [evalClassExprInModel]
    exact congrArg (Option.map _)
      (succFlags_patched hE hr w (fun y => evalClassExprInModel_patched c y hc) _)
  | .dataAll dp dr, w, h => by
    simp only [evalClassExprInModel, dataValues_patched hD (notMem_data h)]
  | .dataMin _ dp dr, w, h | .dataMax _ dp dr, w, h | .dataExact _ dp dr, w, h => by
    simp only [evalClassExprInModel, countValues_patched hD (notMem_data h)]

include hA hE hD in
private theorem evalGroundAtomInModel_patched :
    ∀ (a : SWRLAtom), (∀ t ∈ changed, atomMentions t a = false) →
      evalGroundAtomInModel (modelWithGraph m atoms edges dataEdges) a = evalGroundAtomInModel m a
  | .classAtom c (.ind x), h => by
    simp only [evalGroundAtomInModel]
    exact evalClassExprInModel_patched hA hE hD c _ (fun t ht => by simpa [atomMentions] using h t ht)
  | .objectPropertyAtom (.named r) (.ind x) (.ind y), h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [atomMentions, atomRoleIRI] at this
    simp only [evalGroundAtomInModel, indVal_patched, edge_patched hE hr]
  | .objectPropertyAtom (.inverse r) (.ind x) (.ind y), h => by
    have hr : r ∉ changed := by
      intro hm; have := h r hm; simp [atomMentions, atomRoleIRI] at this
    simp only [evalGroundAtomInModel, indVal_patched, edge_patched hE hr]
  | .dataPropertyAtom dp (.ind x) (.lit l), h => by
    have hdp : dp ∉ changed := by
      intro hm; have := h dp hm; simp [atomMentions] at this
    simp only [evalGroundAtomInModel, indVal_patched, hasDataEdge_patched hD hdp]
  | .sameIndividualAtom (.ind _) (.ind _), _ => rfl
  | .differentIndividualsAtom (.ind _) (.ind _), _ => rfl
  | .classAtom _ (.var _), _ | .dataRangeAtom .., _
  | .objectPropertyAtom (.named _) (.var _) _, _
  | .objectPropertyAtom (.named _) (.ind _) (.var _), _
  | .objectPropertyAtom (.inverse _) (.var _) _, _
  | .objectPropertyAtom (.inverse _) (.ind _) (.var _), _
  | .dataPropertyAtom _ (.var _) _, _ | .dataPropertyAtom _ (.ind _) (.var _), _
  | .sameIndividualAtom (.var _) _, _ | .sameIndividualAtom (.ind _) (.var _), _
  | .differentIndividualsAtom (.var _) _, _
  | .differentIndividualsAtom (.ind _) (.var _), _ | .builtinAtom .., _ => rfl

private theorem list_all_congr {β : Type} {P Q : β → Bool} :
    ∀ (l : List β), (∀ x ∈ l, P x = Q x) → l.all P = l.all Q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      list_all_congr xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

include hA hE hD in
private theorem candidateIndsForVar_patched {namedInds : List IRI} {body : List SWRLAtom} {v : IRI}
    (hb : ∀ t ∈ changed, ∀ a ∈ body, atomMentions t a = false) :
    candidateIndsForVar (modelWithGraph m atoms edges dataEdges) namedInds body v =
      candidateIndsForVar m namedInds body v := by
  unfold candidateIndsForVar
  apply List.filter_congr
  intro a _
  apply list_all_congr
  intro atom hat
  have hm : ∀ t ∈ changed, atomMentions t atom = false := fun t ht => hb t ht atom hat
  have hrole : ∀ (r : ObjectProperty) x y, atom = .objectPropertyAtom r x y → atomRoleIRI r ∉ changed :=
    fun r x y he hc => by have := hm _ hc; subst he; simp [atomMentions] at this
  rcases atom with ⟨c, x⟩ | ⟨_, _⟩ | ⟨r, x, y⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · cases x with
    | ind _ => rfl
    | var u =>
      simp only [indVal_patched,
        evalClassExprInModel_patched hA hE hD c _ (fun t ht => by simpa [atomMentions] using hm t ht)]
  · rfl
  · have hr := hrole r x y rfl
    cases r with
    | named p =>
      simp only [atomRoleIRI] at hr
      cases x <;> cases y <;> simp only [indVal_patched, out_patched hE hr, in_patched hE hr, edge_patched hE hr]
    | inverse p =>
      simp only [atomRoleIRI] at hr
      cases x <;> cases y <;> simp only [indVal_patched, out_patched hE hr, in_patched hE hr, edge_patched hE hr]
  all_goals rfl

include hA hE hD in
private theorem filteredVarAssignments_patched {namedInds : List IRI} {body : List SWRLAtom}
    (hb : ∀ t ∈ changed, ∀ a ∈ body, atomMentions t a = false) : ∀ vars : List IRI,
    filteredVarAssignments (modelWithGraph m atoms edges dataEdges) namedInds body vars =
      filteredVarAssignments m namedInds body vars
  | [] => rfl
  | v :: vs => by
    simp only [filteredVarAssignments, candidateIndsForVar_patched hA hE hD hb,
      filteredVarAssignments_patched hb vs]

include hA hE hD in
private theorem groundBodyStatus_patched :
    ∀ (body : List SWRLAtom), (∀ t ∈ changed, ∀ a ∈ body, atomMentions t a = false) →
      groundBodyStatus (modelWithGraph m atoms edges dataEdges) body = groundBodyStatus m body
  | [], _ => rfl
  | b :: bs, h => by
    have hrest := groundBodyStatus_patched bs (fun t ht a ha => h t ht a (List.mem_cons_of_mem _ ha))
    simp only [groundBodyStatus, hrest,
      evalGroundAtomInModel_patched hA hE hD b (fun t ht => h t ht b (List.mem_cons_self ..))]

include hA hE hD in
private theorem groundHeadStatus_patched :
    ∀ (head : List SWRLAtom), (∀ t ∈ changed, ∀ a ∈ head, atomMentions t a = false) →
      groundHeadStatus (modelWithGraph m atoms edges dataEdges) head = groundHeadStatus m head
  | [], _ => rfl
  | b :: bs, h => by
    have hrest := groundHeadStatus_patched bs (fun t ht a ha => h t ht a (List.mem_cons_of_mem _ ha))
    simp only [groundHeadStatus, hrest,
      evalGroundAtomInModel_patched hA hE hD b (fun t ht => h t ht b (List.mem_cons_self ..))]

end PatchSoundness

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
        have hok := (scanRules_nil w.model w.lazyRules [] w.rulesOk).2 r hr env henv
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
