import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Calculi.Tableau.SROIQD.Search
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision
import Sabrina.Procedures.Classification.Hierarchy

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-! ### 1. Exact Ground-Atom and Ground-Rule Encoding into OWL 2 DL -/

/-- Encode a ground non-builtin SWRL atom as a global OWL 2 `ClassExpr` via
    `owl:topObjectProperty` (`U`) and nominals `{a}`:
    for any interpretation `i` and any `w : i.Object`, `classHolds i w ce ↔ atomHolds ... a`. -/
def encodeGroundAtom : SWRLAtom → Option ClassExpr
  | .classAtom c (.ind x) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) c))
  | .objectPropertyAtom r (.ind x) (.ind y) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.objectValue r y)))
  | .dataPropertyAtom p (.ind x) (.lit l) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.dataValue p l)))
  | .sameIndividualAtom (.ind x) (.ind y) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.oneOf [y])))
  | .differentIndividualsAtom (.ind x) (.ind y) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.complement (.oneOf [y]))))
  | _ => none

theorem encodeGroundAtom_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (σI : IRI → i.Object) (σD : IRI → i.Data)
    (w : i.Object) {a : SWRLAtom} {ce : ClassExpr}
    (h : encodeGroundAtom a = some ce) :
    classHolds i w ce ↔ atomHolds bSem i σI σD a := by
  cases a with
  | classAtom c arg =>
    cases arg with
    | var _ => simp [encodeGroundAtom] at h
    | ind x =>
      simp only [encodeGroundAtom, Option.some.injEq] at h; subst h
      simp only [classHolds, objectHolds, i.topObjectExt, true_and, List.mem_singleton, exists_eq_left,
        atomHolds, evalIArg]
      exact ⟨fun ⟨y, hy, hc⟩ => hy ▸ hc, fun hc => ⟨i.individuals x, rfl, hc⟩⟩
  | objectPropertyAtom r a1 a2 =>
    cases a1 with
    | var _ => simp [encodeGroundAtom] at h
    | ind x =>
      cases a2 with
      | var _ => simp [encodeGroundAtom] at h
      | ind y =>
        simp only [encodeGroundAtom, Option.some.injEq] at h; subst h
        simp only [classHolds, objectHolds, i.topObjectExt, true_and, List.mem_singleton, exists_eq_left,
          atomHolds, evalIArg]
        exact ⟨fun ⟨z, hz, hr⟩ => hz ▸ hr, fun hr => ⟨i.individuals x, rfl, hr⟩⟩
  | dataPropertyAtom p a1 a2 =>
    cases a1 with
    | var _ => simp [encodeGroundAtom] at h
    | ind x =>
      cases a2 with
      | var _ => simp [encodeGroundAtom] at h
      | lit l =>
        simp only [encodeGroundAtom, Option.some.injEq] at h; subst h
        simp only [classHolds, objectHolds, i.topObjectExt, true_and, List.mem_singleton, exists_eq_left,
          atomHolds, evalIArg, evalDArg]
        exact ⟨fun ⟨z, hz, hp⟩ => hz ▸ hp, fun hp => ⟨i.individuals x, rfl, hp⟩⟩
  | sameIndividualAtom a1 a2 =>
    cases a1 with
    | var _ => simp [encodeGroundAtom] at h
    | ind x =>
      cases a2 with
      | var _ => simp [encodeGroundAtom] at h
      | ind y =>
        simp only [encodeGroundAtom, Option.some.injEq] at h; subst h
        simp only [classHolds, objectHolds, i.topObjectExt, true_and, List.mem_singleton, exists_eq_left,
          atomHolds, evalIArg]
        exact ⟨fun ⟨z, hz1, hz2⟩ => hz1.trans hz2.symm, fun heq => ⟨i.individuals x, rfl, heq.symm⟩⟩
  | differentIndividualsAtom a1 a2 =>
    cases a1 with
    | var _ => simp [encodeGroundAtom] at h
    | ind x =>
      cases a2 with
      | var _ => simp [encodeGroundAtom] at h
      | ind y =>
        simp only [encodeGroundAtom, Option.some.injEq] at h; subst h
        simp only [classHolds, objectHolds, i.topObjectExt, true_and, List.mem_singleton, exists_eq_left,
          atomHolds, evalIArg]
        exact ⟨fun ⟨z, hz1, hz2⟩ hxy => hz2 (hxy.symm.trans hz1),
               fun hne => ⟨i.individuals x, rfl, fun hyx => hne hyx.symm⟩⟩
  | dataRangeAtom _ _ => simp [encodeGroundAtom] at h
  | builtinAtom _ _ => simp [encodeGroundAtom] at h

/-- Encode a ground SWRL rule `B₁ ∧ … ∧ Bₘ → H₁ ∧ … ∧ Hₖ` as `k` OWL 2 `SubClassOf` axioms
    `owl:Thing ⊑ (¬enc(B₁) ⊔ … ⊔ ¬enc(Bₘ) ⊔ enc(Hⱼ))`. -/
def encodeGroundRule (gr : SWRLRule) : Option (List Axiom) := do
  let bodyCEs ← gr.body.mapM encodeGroundAtom
  let headCEs ← gr.head.mapM encodeGroundAtom
  let negBody := bodyCEs.map ClassExpr.complement
  return headCEs.map fun hce =>
    .subClassOf (.named thing) (ClassExpr.unite (negBody ++ [hce]))

theorem mem_mapM_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hx => nomatch hx), (fun _ hy => nomatch hy)⟩
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some y =>
      rw [hfx] at h
      cases hrest : rest.mapM f with
      | none => rw [hrest] at h; cases h
      | some ys' =>
        rw [hrest] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        obtain ⟨hfwd, hbwd⟩ := ih hrest
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨y, List.mem_cons_self .., hfx⟩
          · obtain ⟨b, hb, hfb⟩ := hfwd a ha'
            exact ⟨b, List.mem_cons_of_mem _ hb, hfb⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨x, List.mem_cons_self .., hfx⟩
          · obtain ⟨a, ha, hfa⟩ := hbwd b hb'
            exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

theorem encodeGroundRule_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {gr : SWRLRule} {axs : List Axiom} (h : encodeGroundRule gr = some axs) :
    satisfies i axs ↔
      ((∀ b ∈ gr.body, atomHolds bSem i σI σD b) →
       (∀ a ∈ gr.head, atomHolds bSem i σI σD a)) := by
  classical
  unfold encodeGroundRule at h
  simp only [bind, Option.bind, pure] at h
  cases hbM : gr.body.mapM encodeGroundAtom with
  | none => rw [hbM] at h; cases h
  | some bodyCEs =>
    rw [hbM] at h
    cases hhM : gr.head.mapM encodeGroundAtom with
    | none => rw [hhM] at h; cases h
    | some headCEs =>
      rw [hhM] at h
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hbFwd, hbBwd⟩ := mem_mapM_some hbM
      obtain ⟨hhFwd, hhBwd⟩ := mem_mapM_some hhM
      constructor
      · intro hsat hbody a ha
        obtain ⟨hce, hhceMem, hEncA⟩ := hhFwd a ha
        obtain ⟨w0⟩ := i.objectNonempty
        have hax := hsat (.subClassOf (.named thing) (ClassExpr.unite (bodyCEs.map ClassExpr.complement ++ [hce])))
          (List.mem_map_of_mem hhceMem)
        have hholds : classHolds i w0 (ClassExpr.unite (bodyCEs.map ClassExpr.complement ++ [hce])) :=
          hax w0 (i.thingExt w0)
        rw [classHolds_unite] at hholds
        obtain ⟨c, hcMem, hcHolds⟩ := hholds
        rcases List.mem_append.mp hcMem with hneg | hpos
        · obtain ⟨bce, hbceMem, rfl⟩ := List.mem_map.mp hneg
          obtain ⟨b, hbMem, hEncB⟩ := hbBwd bce hbceMem
          have hbTrue : classHolds i w0 bce :=
            (encodeGroundAtom_holds_iff bSem i σI σD w0 hEncB).mpr (hbody b hbMem)
          exact (hcHolds hbTrue).elim
        · have hEq : c = hce := List.mem_singleton.mp hpos
          subst hEq
          exact (encodeGroundAtom_holds_iff bSem i σI σD w0 hEncA).mp hcHolds
      · intro himp ax hax
        obtain ⟨hce, hhceMem, rfl⟩ := List.mem_map.mp hax
        intro w _
        rw [classHolds_unite]
        by_cases hAllBody : ∀ b ∈ gr.body, atomHolds bSem i σI σD b
        · obtain ⟨a, haMem, hEncA⟩ := hhBwd hce hhceMem
          refine ⟨hce, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          exact (encodeGroundAtom_holds_iff bSem i σI σD w hEncA).mpr (himp hAllBody a haMem)
        · have hExists : ∃ b ∈ gr.body, ¬ atomHolds bSem i σI σD b :=
            Classical.byContradiction fun hno =>
              hAllBody fun b hb => Classical.byContradiction fun hbf => hno ⟨b, hb, hbf⟩
          obtain ⟨b, hbMem, hbFalse⟩ := hExists
          obtain ⟨bce, hbceMem, hEncB⟩ := hbFwd b hbMem
          refine ⟨.complement bce, List.mem_append_left _ (List.mem_map_of_mem hbceMem), ?_⟩
          intro hc
          exact hbFalse ((encodeGroundAtom_holds_iff bSem i σI σD w hEncB).mp hc)

/-! ### 2. Exhaustive Named-Individual Grounding (Exact Completeness) -/

/-- Enumerate all total assignments from `vars` to `namedInds`. -/
def allVarAssignments (namedInds : List IRI) : List IRI → List (List (IRI × IRI))
  | [] => [[]]
  | v :: rest =>
    let tail := allVarAssignments namedInds rest
    namedInds.flatMap fun a => tail.map fun env => (v, a) :: env

private theorem allVarAssignments_mem_bound {namedInds vars : List IRI}
    {env : List (IRI × IRI)} (h : env ∈ allVarAssignments namedInds vars) :
    ∀ v ∈ vars, ∃ a ∈ namedInds, env.lookup v = some a := by
  induction vars generalizing env with
  | nil => intro _ hv; cases hv
  | cons v rest ih =>
    simp only [allVarAssignments, List.mem_flatMap] at h
    obtain ⟨a, ha, h2⟩ := h
    obtain ⟨env', henv', rfl⟩ := List.mem_map.mp h2
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨a, ha, by simp [List.lookup]⟩
    · by_cases hwv : w = v
      · subst hwv; exact ⟨a, ha, by simp [List.lookup]⟩
      · have hne : (w == v) = false := beq_false_of_ne hwv
        obtain ⟨b, hb, hlk⟩ := ih henv' w hw'
        exact ⟨b, hb, by simp [List.lookup, hne, hlk]⟩

private theorem allVarAssignments_complete {dm : DatatypeMap} (i : Interpretation dm)
    {namedInds vars : List IRI} (hnd : vars.Nodup)
    (σI : IRI → i.Object)
    (hBound : ∀ v ∈ vars, ∃ a ∈ namedInds, σI v = i.individuals (.named a)) :
    ∃ env ∈ allVarAssignments namedInds vars,
      ∀ v ∈ vars, ∃ a ∈ namedInds, env.lookup v = some a ∧ σI v = i.individuals (.named a) := by
  induction vars with
  | nil => exact ⟨[], List.mem_singleton_self _, fun _ hv => by cases hv⟩
  | cons v rest ih =>
    obtain ⟨hvNot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨a, ha, hσv⟩ := hBound v (List.mem_cons_self ..)
    obtain ⟨env', henv', hrest⟩ := ih hnd' (fun w hw => hBound w (List.mem_cons_of_mem _ hw))
    refine ⟨(v, a) :: env', List.mem_flatMap.mpr ⟨a, ha, List.mem_map_of_mem henv'⟩, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨a, ha, by simp [List.lookup], hσv⟩
    · have hne : w ≠ v := fun heq => hvNot (heq ▸ hw')
      have hbeq : (w == v) = false := beq_false_of_ne hne
      obtain ⟨b, hb, hlk, hσw⟩ := hrest w hw'
      exact ⟨b, hb, by simp [List.lookup, hbeq, hlk], hσw⟩

private theorem evalIArg_eq_of_agree {dm : DatatypeMap} (i : Interpretation dm)
    {σ₁ σ₂ : IRI → i.Object} {a : IArg}
    (h : ∀ v ∈ a.vars, σ₁ v = σ₂ v) :
    evalIArg i σ₁ a = evalIArg i σ₂ a := by
  cases a with
  | ind _ => rfl
  | var v => exact h v (List.mem_cons_self ..)

theorem atomHolds_iVars_congr {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) {σI₁ σI₂ : IRI → i.Object} {σD : IRI → i.Data} {a : SWRLAtom}
    (h : ∀ v ∈ a.iVars, σI₁ v = σI₂ v) :
    atomHolds bSem i σI₁ σD a ↔ atomHolds bSem i σI₂ σD a := by
  cases a with
  | classAtom c x =>
    simp only [atomHolds]
    rw [evalIArg_eq_of_agree i h]
  | dataRangeAtom d x => rfl
  | objectPropertyAtom r x y =>
    simp only [atomHolds]
    rw [evalIArg_eq_of_agree i (fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_left _ hv))),
        evalIArg_eq_of_agree i (fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_right _ hv)))]
  | dataPropertyAtom p x y =>
    simp only [atomHolds]
    rw [evalIArg_eq_of_agree i h]
  | sameIndividualAtom x y =>
    simp only [atomHolds]
    rw [evalIArg_eq_of_agree i (fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_left _ hv))),
        evalIArg_eq_of_agree i (fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_right _ hv)))]
  | differentIndividualsAtom x y =>
    simp only [atomHolds]
    rw [evalIArg_eq_of_agree i (fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_left _ hv))),
        evalIArg_eq_of_agree i (fun v hv => h v (List.mem_eraseDups.mpr (List.mem_append_right _ hv)))]
  | builtinAtom b args => rfl

private theorem lookup_map_named' (envI : List (IRI × IRI)) (v x : IRI)
    (h : envI.lookup v = some x) :
    (envI.map fun (w, a) => (w, Individual.named a)).lookup v = some (.named x) := by
  induction envI with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hvk : (v == k) with
    | true => simp only [hvk] at h ⊢; cases h; rfl
    | false => simp only [hvk] at h ⊢; exact ih h

theorem iVars_mem_of_body {r : SWRLRule} {a : SWRLAtom} (ha : a ∈ r.body)
    {v : IRI} (hv : v ∈ a.iVars) : v ∈ r.iVars :=
  List.mem_eraseDups.mpr (List.mem_append_left _
    (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, ha, hv⟩)))

private theorem iVars_mem_of_head {r : SWRLRule} {a : SWRLAtom} (ha : a ∈ r.head)
    {v : IRI} (hv : v ∈ a.iVars) : v ∈ r.iVars :=
  List.mem_eraseDups.mpr (List.mem_append_right _
    (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, ha, hv⟩)))

/-- Ground a single data-variable-free DL-safe rule over all assignments to `namedInds`
    and encode each ground instance into OWL 2 DL axioms. -/
def groundRuleAllUsing (encode : SWRLRule → Option (List Axiom)) (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) := do
  let envs := allVarAssignments namedInds r.iVars
  let axLists ← envs.mapM fun env =>
    encode (r.subst (env.map fun (v, a) => (v, .named a)) [])
  return axLists.flatten

theorem groundRuleAllUsing_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r : SWRLRule} {axs : List Axiom}
    {encode : SWRLRule → Option (List Axiom)}
    (sound : ∀ {r axs} (σI : IRI → i.Object) (σD : IRI → i.Data),
      encode r = some axs →
        (satisfies i axs ↔
          (∀ a ∈ r.body, atomHolds bSem i σI σD a) →
          ∀ a ∈ r.head, atomHolds bSem i σI σD a))
    (h : groundRuleAllUsing encode namedInds r = some axs) :
    satisfies i axs ↔ satisfiesDLSafeRule bSem namedInds i r := by
  unfold groundRuleAllUsing at h
  simp only [bind, Option.bind, pure] at h
  cases hM : (allVarAssignments namedInds r.iVars).mapM
      (fun env => encode (r.subst (env.map fun (v, a) => (v, .named a)) [])) with
  | none => rw [hM] at h; cases h
  | some axLists =>
    rw [hM] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨hFwd, hBwd⟩ := mem_mapM_some hM
    constructor
    · intro hsat σI σD hBound hbody a ha
      have hnd : r.iVars.Nodup := nodup_eraseDups_list _
      obtain ⟨env, henvMem, hEnvSpec⟩ := allVarAssignments_complete i hnd σI hBound
      obtain ⟨gAxs, hgAxsMem, hEnc⟩ := hFwd env henvMem
      have hgsat : satisfies i gAxs := fun ax hax =>
        hsat ax (List.mem_flatten.mpr ⟨gAxs, hgAxsMem, hax⟩)
      let envI' := env.map fun (v, x) => (v, Individual.named x)
      have hAgree : ∀ v ∈ r.iVars, applyEnvI i envI' σI v = σI v := by
        intro v hv
        obtain ⟨x, _, hlk, hσ⟩ := hEnvSpec v hv
        simp [applyEnvI, envI', lookup_map_named' env v x hlk, hσ]
      have hSubBody : ∀ b ∈ (r.subst envI' []).body, atomHolds bSem i σI σD b := by
        intro b hb
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
        rw [atomHolds_subst_iff]
        have hEqD : applyEnvD i [] σD = σD := by funext v; rfl
        rw [hEqD]
        exact (atomHolds_iVars_congr bSem i fun v hv => hAgree v (iVars_mem_of_body hb₀ hv)).mpr (hbody b₀ hb₀)
      have hSubHead := (sound σI σD hEnc).mp hgsat hSubBody
      have haSub := hSubHead (a.subst envI' []) (List.mem_map_of_mem ha)
      rw [atomHolds_subst_iff] at haSub
      have hEqD : applyEnvD i [] σD = σD := by funext v; rfl
      rw [hEqD] at haSub
      exact (atomHolds_iVars_congr bSem i fun v hv => hAgree v (iVars_mem_of_head ha hv)).mp haSub
    · intro hr ax hax
      obtain ⟨gAxs, hgAxsMem, haxIn⟩ := List.mem_flatten.mp hax
      obtain ⟨env, henvMem, hEnc⟩ := hBwd gAxs hgAxsMem
      obtain ⟨w0⟩ := i.objectNonempty
      -- Any dummy `σD` works since `encodeGroundRule` succeeded (so `gr` has no data vars)
      have hEmptyD : ∃ y0 : i.Data, True := by
        -- Use literalValue of an arbitrary literal to witness `i.Data`
        exact ⟨i.literalValue ⟨"0", xsd "integer"⟩, trivial⟩
      obtain ⟨y0, _⟩ := hEmptyD
      have hImp := satisfiesDLSafeRule_ground_instance bSem hr env []
        (allVarAssignments_mem_bound henvMem) (fun _ => w0) (fun _ => y0)
      exact (sound (fun _ => w0) (fun _ => y0) hEnc).mpr hImp ax haxIn

/-- Ground all individual assignments through the universal-role encoder. -/
def groundRuleAll (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) :=
  groundRuleAllUsing encodeGroundRule namedInds r

theorem groundRuleAll_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r : SWRLRule} {axs : List Axiom}
    (h : groundRuleAll namedInds r = some axs) :
    satisfies i axs ↔ satisfiesDLSafeRule bSem namedInds i r :=
  groundRuleAllUsing_holds_iff bSem (fun {_ _} σ δ he => encodeGroundRule_holds_iff bSem i σ δ he) h

/-! ### 3. Nominal-Guarded Single-Variable Fast Encoding (Zero Grounding Blowup) -/

/-- Encode a unary SWRL atom whose only individual variable is `v` directly as a `ClassExpr`. -/
def encodeUnaryAtom (v : IRI) : SWRLAtom → Option ClassExpr
  | .classAtom c (.var w) => if w == v then some c else none
  | .classAtom c (.ind x) => encodeGroundAtom (.classAtom c (.ind x))
  | .objectPropertyAtom r (.var w) (.ind y) =>
    if w == v then some (.objectValue r y) else none
  | .objectPropertyAtom r (.ind x) (.var w) =>
    if w == v then some (.objectValue r.converse x) else none
  | .objectPropertyAtom r (.var w1) (.var w2) =>
    if w1 == v && w2 == v then some (.objectSelf r) else none
  | .objectPropertyAtom r (.ind x) (.ind y) =>
    encodeGroundAtom (.objectPropertyAtom r (.ind x) (.ind y))
  | .dataPropertyAtom p (.var w) (.lit l) =>
    if w == v then some (.dataValue p l) else none
  | .dataPropertyAtom p (.ind x) (.lit l) =>
    encodeGroundAtom (.dataPropertyAtom p (.ind x) (.lit l))
  | .sameIndividualAtom (.var w) (.ind y) =>
    if w == v then some (.oneOf [y]) else none
  | .sameIndividualAtom (.ind x) (.var w) =>
    if w == v then some (.oneOf [x]) else none
  | .sameIndividualAtom (.var w1) (.var w2) =>
    if w1 == v && w2 == v then some (.named thing) else none
  | .sameIndividualAtom (.ind x) (.ind y) =>
    encodeGroundAtom (.sameIndividualAtom (.ind x) (.ind y))
  | .differentIndividualsAtom (.var w) (.ind y) =>
    if w == v then some (.complement (.oneOf [y])) else none
  | .differentIndividualsAtom (.ind x) (.var w) =>
    if w == v then some (.complement (.oneOf [x])) else none
  | .differentIndividualsAtom (.var w1) (.var w2) =>
    if w1 == v && w2 == v then some (.named nothing) else none
  | .differentIndividualsAtom (.ind x) (.ind y) =>
    encodeGroundAtom (.differentIndividualsAtom (.ind x) (.ind y))
  | _ => none

theorem objectHolds_converse {dm : DatatypeMap} (i : Interpretation dm)
    (r : ObjectProperty) (x y : i.Object) :
    objectHolds i r.converse x y ↔ objectHolds i r y x := by
  cases r <;> rfl

theorem encodeUnaryAtom_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (v : IRI) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {a : SWRLAtom} {ce : ClassExpr} (h : encodeUnaryAtom v a = some ce) :
    classHolds i (σI v) ce ↔ atomHolds bSem i σI σD a := by
  cases a with
  | classAtom c arg =>
    cases arg with
    | var w =>
      simp only [encodeUnaryAtom] at h
      split at h
      · rename_i hw; have hEq := beq_iff_eq.mp hw; subst hEq
        cases h; rfl
      · cases h
    | ind x => exact encodeGroundAtom_holds_iff bSem i σI σD (σI v) h
  | objectPropertyAtom r a1 a2 =>
    cases a1 with
    | var w1 =>
      cases a2 with
      | var w2 =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hw
          have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
          subst e1; subst e2; cases h; rfl
        · cases h
      | ind y =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e1 := beq_iff_eq.mp hw; subst e1; cases h; rfl
        · cases h
    | ind x =>
      cases a2 with
      | var w2 =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e2 := beq_iff_eq.mp hw; subst e2; cases h
          exact objectHolds_converse i r (σI w2) (i.individuals x)
        · cases h
      | ind y => exact encodeGroundAtom_holds_iff bSem i σI σD (σI v) h
  | dataPropertyAtom p a1 a2 =>
    cases a1 with
    | var w =>
      cases a2 with
      | var _ => simp [encodeUnaryAtom] at h
      | lit l =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e1 := beq_iff_eq.mp hw; subst e1; cases h; rfl
        · cases h
    | ind x =>
      cases a2 with
      | var _ => simp [encodeUnaryAtom] at h
      | lit l => exact encodeGroundAtom_holds_iff bSem i σI σD (σI v) h
  | sameIndividualAtom a1 a2 =>
    cases a1 with
    | var w1 =>
      cases a2 with
      | var w2 =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hw
          have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
          subst e1; subst e2; cases h; simp [classHolds, i.thingExt, atomHolds, evalIArg]
        · cases h
      | ind y =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e1 := beq_iff_eq.mp hw; subst e1; cases h
          simp [classHolds, atomHolds, evalIArg, eq_comm]
        · cases h
    | ind x =>
      cases a2 with
      | var w2 =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e2 := beq_iff_eq.mp hw; subst e2; cases h
          simp [classHolds, atomHolds, evalIArg]
        · cases h
      | ind y => exact encodeGroundAtom_holds_iff bSem i σI σD (σI v) h
  | differentIndividualsAtom a1 a2 =>
    cases a1 with
    | var w1 =>
      cases a2 with
      | var w2 =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hw
          have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
          subst e1; subst e2; cases h; simp [classHolds, i.nothingExt, atomHolds, evalIArg]
        · cases h
      | ind y =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e1 := beq_iff_eq.mp hw; subst e1; cases h
          simp [classHolds, atomHolds, evalIArg, ne_comm]
        · cases h
    | ind x =>
      cases a2 with
      | var w2 =>
        simp only [encodeUnaryAtom] at h
        split at h
        · rename_i hw; have e2 := beq_iff_eq.mp hw; subst e2; cases h
          simp [classHolds, atomHolds, evalIArg]
        · cases h
      | ind y => exact encodeGroundAtom_holds_iff bSem i σI σD (σI v) h
  | dataRangeAtom _ _ => simp [encodeUnaryAtom] at h
  | builtinAtom _ _ => simp [encodeUnaryAtom] at h

/-- Encode a single-variable DL-safe rule `r` (with `r.iVars = [v]`) as ONE nominal-guarded
    `SubClassOf` axiom per head atom: `(oneOf(namedInds) ⊓ B₁ ⊓ … ⊓ Bₘ) ⊑ Hⱼ`. -/
def encodeUnaryRule (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) :=
  match r.iVars with
  | [v] => do
    let bodyCEs ← r.body.mapM (encodeUnaryAtom v)
    let headCEs ← r.head.mapM (encodeUnaryAtom v)
    let guard := ClassExpr.oneOf (namedInds.map Individual.named)
    let lhs := ClassExpr.intersect (guard :: bodyCEs)
    return headCEs.map fun hce => .subClassOf lhs hce
  | _ => none

theorem encodeUnaryRule_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r : SWRLRule} {axs : List Axiom}
    (h : encodeUnaryRule namedInds r = some axs) :
    satisfies i axs ↔ satisfiesDLSafeRule bSem namedInds i r := by
  unfold encodeUnaryRule at h
  cases hvars : r.iVars with
  | nil => rw [hvars] at h; cases h
  | cons v rest =>
    cases rest with
    | cons _ _ => rw [hvars] at h; cases h
    | nil =>
      rw [hvars] at h
      simp only [bind, Option.bind, pure] at h
      cases hbM : r.body.mapM (encodeUnaryAtom v) with
      | none => rw [hbM] at h; cases h
      | some bodyCEs =>
        rw [hbM] at h
        cases hhM : r.head.mapM (encodeUnaryAtom v) with
        | none => rw [hhM] at h; cases h
        | some headCEs =>
          rw [hhM] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hbFwd, hbBwd⟩ := mem_mapM_some hbM
          obtain ⟨hhFwd, hhBwd⟩ := mem_mapM_some hhM
          constructor
          · intro hsat σI σD hBound hbody a ha
            obtain ⟨hce, hhceMem, hEncA⟩ := hhFwd a ha
            have hax := hsat (.subClassOf (ClassExpr.intersect (.oneOf (namedInds.map Individual.named) :: bodyCEs)) hce)
              (List.mem_map_of_mem hhceMem)
            have hLhs : classHolds i (σI v) (ClassExpr.intersect (.oneOf (namedInds.map Individual.named) :: bodyCEs)) := by
              rw [classHolds_intersect]
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · obtain ⟨ind, hindMem, hσv⟩ := hBound v (by rw [hvars]; exact List.mem_cons_self ..)
                exact ⟨.named ind, List.mem_map_of_mem hindMem, hσv.symm⟩
              · obtain ⟨b, hbMem, hEncB⟩ := hbBwd c hc'
                exact (encodeUnaryAtom_holds_iff bSem i v σI σD hEncB).mpr (hbody b hbMem)
            exact (encodeUnaryAtom_holds_iff bSem i v σI σD hEncA).mp (hax (σI v) hLhs)
          · intro hr ax hax
            obtain ⟨hce, hhceMem, rfl⟩ := List.mem_map.mp hax
            intro x hx
            rw [classHolds_intersect] at hx
            have hGuard := hx (.oneOf (namedInds.map Individual.named)) (List.mem_cons_self ..)
            obtain ⟨ind', hind'Mem, hind'Eq⟩ := hGuard
            obtain ⟨aName, haNameMem, rfl⟩ := List.mem_map.mp hind'Mem
            let σI : IRI → i.Object := fun _ => x
            let σD : IRI → i.Data := fun _ => i.literalValue ⟨"0", xsd "integer"⟩
            obtain ⟨aHead, haHeadMem, hEncA⟩ := hhBwd hce hhceMem
            have hHeadHolds := hr σI σD
              (fun w hw => by
                rw [hvars] at hw
                have := List.mem_singleton.mp hw; subst this
                exact ⟨aName, haNameMem, hind'Eq.symm⟩)
              (fun b hb => by
                obtain ⟨bce, hbceMem, hEncB⟩ := hbFwd b hb
                exact (encodeUnaryAtom_holds_iff bSem i v σI σD hEncB).mp
                  (hx bce (List.mem_cons_of_mem _ hbceMem)))
              aHead haHeadMem
            exact (encodeUnaryAtom_holds_iff bSem i v σI σD hEncA).mpr hHeadHolds

/-! ### 3.5 Direct Single-Individual Ground Encoding & Tree-Shaped Individual Roll-Up -/

/-- Encode a ground SWRL atom directly relative to a single anchor individual `x`
    without introducing `owl:topObjectProperty`. -/
def encodeAtomAt (x : Individual) : SWRLAtom → Option ClassExpr
  | .classAtom c (.ind y) => if y == x then some c else none
  | .objectPropertyAtom r (.ind y) (.ind z) =>
    if y == x then some (.objectValue r z)
    else if z == x then some (.objectValue r.converse y)
    else none
  | .dataPropertyAtom p (.ind y) (.lit l) =>
    if y == x then some (.dataValue p l) else none
  | .sameIndividualAtom (.ind y) (.ind z) =>
    if y == x && z == x then some (.named thing)
    else if y == x then some (.oneOf [z])
    else if z == x then some (.oneOf [y])
    else none
  | .differentIndividualsAtom (.ind y) (.ind z) =>
    if y == x && z == x then some (.named nothing)
    else if y == x then some (.complement (.oneOf [z]))
    else if z == x then some (.complement (.oneOf [y]))
    else none
  | _ => none

theorem encodeAtomAt_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (x : Individual) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {a : SWRLAtom} {ce : ClassExpr} (h : encodeAtomAt x a = some ce) :
    classHolds i (i.individuals x) ce ↔ atomHolds bSem i σI σD a := by
  cases a with
  | classAtom c arg =>
    cases arg with
    | var _ => simp [encodeAtomAt] at h
    | ind y =>
      simp only [encodeAtomAt] at h
      split at h
      · rename_i hy; have e := beq_iff_eq.mp hy; subst e; cases h; rfl
      · cases h
  | objectPropertyAtom r a1 a2 =>
    cases a1 with
    | var _ => simp [encodeAtomAt] at h
    | ind y =>
      cases a2 with
      | var _ => simp [encodeAtomAt] at h
      | ind z =>
        simp only [encodeAtomAt] at h
        split at h
        · rename_i hy; have e := beq_iff_eq.mp hy; subst e; cases h; rfl
        · split at h
          · rename_i hz; have e := beq_iff_eq.mp hz; subst e; cases h
            exact objectHolds_converse i r (i.individuals z) (i.individuals y)
          · cases h
  | dataPropertyAtom p a1 a2 =>
    cases a1 with
    | var _ => simp [encodeAtomAt] at h
    | ind y =>
      cases a2 with
      | var _ => simp [encodeAtomAt] at h
      | lit l =>
        simp only [encodeAtomAt] at h
        split at h
        · rename_i hy; have e := beq_iff_eq.mp hy; subst e; cases h; rfl
        · cases h
  | sameIndividualAtom a1 a2 =>
    cases a1 with
    | var _ => simp [encodeAtomAt] at h
    | ind y =>
      cases a2 with
      | var _ => simp [encodeAtomAt] at h
      | ind z =>
        simp only [encodeAtomAt] at h
        split at h
        · rename_i hyz
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hyz
          have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
          subst e1; subst e2; cases h; simp [classHolds, i.thingExt, atomHolds, evalIArg]
        · split at h
          · rename_i hy; have e := beq_iff_eq.mp hy; subst e; cases h
            simp [classHolds, atomHolds, evalIArg, eq_comm]
          · split at h
            · rename_i hz; have e := beq_iff_eq.mp hz; subst e; cases h
              simp [classHolds, atomHolds, evalIArg]
            · cases h
  | differentIndividualsAtom a1 a2 =>
    cases a1 with
    | var _ => simp [encodeAtomAt] at h
    | ind y =>
      cases a2 with
      | var _ => simp [encodeAtomAt] at h
      | ind z =>
        simp only [encodeAtomAt] at h
        split at h
        · rename_i hyz
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hyz
          have e1 := beq_iff_eq.mp h1; have e2 := beq_iff_eq.mp h2
          subst e1; subst e2; cases h; simp [classHolds, i.nothingExt, atomHolds, evalIArg]
        · split at h
          · rename_i hy; have e := beq_iff_eq.mp hy; subst e; cases h
            simp [classHolds, atomHolds, evalIArg, ne_comm]
          · split at h
            · rename_i hz; have e := beq_iff_eq.mp hz; subst e; cases h
              simp [classHolds, atomHolds, evalIArg]
            · cases h
  | dataRangeAtom _ _ => simp [encodeAtomAt] at h
  | builtinAtom _ _ => simp [encodeAtomAt] at h

private def firstGroundInd? : List SWRLAtom → Option Individual
  | [] => none
  | .classAtom _ (.ind x) :: _ => some x
  | .objectPropertyAtom _ (.ind x) _ :: _ => some x
  | .dataPropertyAtom _ (.ind x) _ :: _ => some x
  | .sameIndividualAtom (.ind x) _ :: _ => some x
  | .differentIndividualsAtom (.ind x) _ :: _ => some x
  | _ :: rest => firstGroundInd? rest

/-- Encode a ground SWRL rule whose atoms all touch a single anchor individual `x`
    directly as `SubClassOf({x} ⊓ B₁ ⊓ … ⊓ Bₘ, Hⱼ)` without `owl:topObjectProperty`. -/
def encodeSingleIndGroundRule (gr : SWRLRule) : Option (List Axiom) := do
  let x ← firstGroundInd? (gr.body ++ gr.head)
  let bodyCEs ← gr.body.mapM (encodeAtomAt x)
  let headCEs ← gr.head.mapM (encodeAtomAt x)
  let lhs := ClassExpr.intersect (.oneOf [x] :: bodyCEs)
  return headCEs.map fun hce => .subClassOf lhs hce

theorem encodeSingleIndGroundRule_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {gr : SWRLRule} {axs : List Axiom} (h : encodeSingleIndGroundRule gr = some axs) :
    satisfies i axs ↔
      ((∀ b ∈ gr.body, atomHolds bSem i σI σD b) →
       (∀ a ∈ gr.head, atomHolds bSem i σI σD a)) := by
  unfold encodeSingleIndGroundRule at h
  simp only [bind, Option.bind, pure] at h
  cases hx : firstGroundInd? (gr.body ++ gr.head) with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h; dsimp only at h
    cases hbM : gr.body.mapM (encodeAtomAt x) with
    | none => rw [hbM] at h; cases h
    | some bodyCEs =>
      rw [hbM] at h; dsimp only at h
      cases hhM : gr.head.mapM (encodeAtomAt x) with
      | none => rw [hhM] at h; cases h
      | some headCEs =>
        rw [hhM] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hbFwd, hbBwd⟩ := mem_mapM_some hbM
        obtain ⟨hhFwd, hhBwd⟩ := mem_mapM_some hhM
        constructor
        · intro hsat hbody a ha
          obtain ⟨hce, hhceMem, hEncA⟩ := hhFwd a ha
          have hax := hsat (.subClassOf (ClassExpr.intersect (.oneOf [x] :: bodyCEs)) hce)
            (List.mem_map_of_mem hhceMem)
          have hLhs : classHolds i (i.individuals x) (ClassExpr.intersect (.oneOf [x] :: bodyCEs)) := by
            rw [classHolds_intersect]
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨x, List.mem_singleton_self _, rfl⟩
            · obtain ⟨b, hbMem, hEncB⟩ := hbBwd c hc'
              exact (encodeAtomAt_holds_iff bSem i x σI σD hEncB).mpr (hbody b hbMem)
          exact (encodeAtomAt_holds_iff bSem i x σI σD hEncA).mp (hax (i.individuals x) hLhs)
        · intro himp ax hax
          obtain ⟨hce, hhceMem, rfl⟩ := List.mem_map.mp hax
          intro w hw
          rw [classHolds_intersect] at hw
          have hGuard := hw (.oneOf [x]) (List.mem_cons_self ..)
          obtain ⟨y, hyMem, hyEq⟩ := hGuard
          rw [List.mem_singleton.mp hyMem] at hyEq
          have hwx : w = i.individuals x := hyEq.symm
          subst hwx
          obtain ⟨aHead, haHeadMem, hEncA⟩ := hhBwd hce hhceMem
          have hBody : ∀ b ∈ gr.body, atomHolds bSem i σI σD b := fun b hb => by
            obtain ⟨bce, hbceMem, hEncB⟩ := hbFwd b hb
            exact (encodeAtomAt_holds_iff bSem i x σI σD hEncB).mp (hw bce (List.mem_cons_of_mem _ hbceMem))
          exact (encodeAtomAt_holds_iff bSem i x σI σD hEncA).mpr (himp hBody aHead haHeadMem)

/-- Extract the first linking `objectPropertyAtom` connecting `iv` to a distinct `IArg`,
    returning `(rel, anchor, remainingAtoms)`. -/
def extractFirstIndLink (iv : IRI) :
    List SWRLAtom → Option (ObjectProperty × IArg × List SWRLAtom)
  | [] => none
  | a :: rest =>
    match a with
    | .objectPropertyAtom rel anchor (.var w) =>
      if w == iv && anchor != .var iv then some (rel, anchor, rest)
      else (extractFirstIndLink iv rest).map fun (r', anc, tl) => (r', anc, a :: tl)
    | .objectPropertyAtom rel (.var w) anchor =>
      if w == iv && anchor != .var iv then some (rel.converse, anchor, rest)
      else (extractFirstIndLink iv rest).map fun (r', anc, tl) => (r', anc, a :: tl)
    | _ => (extractFirstIndLink iv rest).map fun (r', anc, tl) => (r', anc, a :: tl)

theorem extractFirstIndLink_spec {iv : IRI} {xs rest : List SWRLAtom}
    {rel : ObjectProperty} {anchor : IArg}
    (h : extractFirstIndLink iv xs = some (rel, anchor, rest)) :
    anchor ≠ .var iv ∧
    (∃ linkAtom ∈ xs,
      (linkAtom = .objectPropertyAtom rel anchor (.var iv) ∨
       ∃ rel0, rel = rel0.converse ∧ linkAtom = .objectPropertyAtom rel0 (.var iv) anchor) ∧
      (∀ a ∈ rest, a ∈ xs) ∧
      (∀ a ∈ xs, a = linkAtom ∨ a ∈ rest)) := by
  induction xs generalizing rest with
  | nil => simp [extractFirstIndLink] at h
  | cons a tl ih =>
    simp only [extractFirstIndLink] at h
    cases a with
    | objectPropertyAtom r0 a1 a2 =>
      cases a2 with
      | var w2 =>
        dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨hw, hne⟩ := Bool.and_eq_true_iff.mp hc
          have ew := beq_iff_eq.mp hw; subst ew
          cases h
          refine ⟨by intro heq; simp [heq] at hne,
            .objectPropertyAtom rel anchor (.var w2), List.mem_cons_self .., Or.inl rfl,
            fun b hb => List.mem_cons_of_mem _ hb,
            fun b hb => (List.mem_cons.mp hb).imp id id⟩
        · cases htl : extractFirstIndLink iv tl with
          | none => rw [htl] at h; cases h
          | some res =>
            rcases res with ⟨r', anc, tl'⟩
            rw [htl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hane, lk, hlkMem, hlkForm, hsub, hcov⟩ := ih htl
            refine ⟨hane, lk, List.mem_cons_of_mem _ hlkMem, hlkForm,
              fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ List.mem_cons_self ..) (fun h2 => List.mem_cons_of_mem _ (hsub b h2)),
              fun b hb => (List.mem_cons.mp hb).elim (fun e => Or.inr (e ▸ List.mem_cons_self ..))
                (fun h2 => (hcov b h2).elim Or.inl (fun h3 => Or.inr (List.mem_cons_of_mem _ h3)))⟩
      | ind y2 =>
        cases a1 with
        | var w1 =>
          dsimp only at h
          split at h
          · rename_i hc
            obtain ⟨hw, hne⟩ := Bool.and_eq_true_iff.mp hc
            have ew := beq_iff_eq.mp hw; subst ew
            cases h
            refine ⟨by intro heq; simp [heq] at hne,
              .objectPropertyAtom r0 (.var w1) (.ind y2), List.mem_cons_self ..,
              Or.inr ⟨r0, rfl, rfl⟩,
              fun b hb => List.mem_cons_of_mem _ hb,
              fun b hb => (List.mem_cons.mp hb).imp id id⟩
          · cases htl : extractFirstIndLink iv tl with
            | none => rw [htl] at h; cases h
            | some res =>
              rcases res with ⟨r', anc, tl'⟩
              rw [htl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hane, lk, hlkMem, hlkForm, hsub, hcov⟩ := ih htl
              refine ⟨hane, lk, List.mem_cons_of_mem _ hlkMem, hlkForm,
                fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ List.mem_cons_self ..) (fun h2 => List.mem_cons_of_mem _ (hsub b h2)),
                fun b hb => (List.mem_cons.mp hb).elim (fun e => Or.inr (e ▸ List.mem_cons_self ..))
                  (fun h2 => (hcov b h2).elim Or.inl (fun h3 => Or.inr (List.mem_cons_of_mem _ h3)))⟩
        | ind _ =>
          cases htl : extractFirstIndLink iv tl with
          | none => rw [htl] at h; cases h
          | some res =>
            rcases res with ⟨r', anc, tl'⟩
            rw [htl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hane, lk, hlkMem, hlkForm, hsub, hcov⟩ := ih htl
            refine ⟨hane, lk, List.mem_cons_of_mem _ hlkMem, hlkForm,
              fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ List.mem_cons_self ..) (fun h2 => List.mem_cons_of_mem _ (hsub b h2)),
              fun b hb => (List.mem_cons.mp hb).elim (fun e => Or.inr (e ▸ List.mem_cons_self ..))
                (fun h2 => (hcov b h2).elim Or.inl (fun h3 => Or.inr (List.mem_cons_of_mem _ h3)))⟩
    | _ =>
      cases htl : extractFirstIndLink iv tl with
      | none => rw [htl] at h; cases h
      | some res =>
        rcases res with ⟨r', anc, tl'⟩
        rw [htl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hane, lk, hlkMem, hlkForm, hsub, hcov⟩ := ih htl
        refine ⟨hane, lk, List.mem_cons_of_mem _ hlkMem, hlkForm,
          fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ List.mem_cons_self ..) (fun h2 => List.mem_cons_of_mem _ (hsub b h2)),
          fun b hb => (List.mem_cons.mp hb).elim (fun e => Or.inr (e ▸ List.mem_cons_self ..))
            (fun h2 => (hcov b h2).elim Or.inl (fun h3 => Or.inr (List.mem_cons_of_mem _ h3)))⟩

theorem encodeUnaryAtom_iVars_sub {v : IRI} {a : SWRLAtom} {ce : ClassExpr}
    (h : encodeUnaryAtom v a = some ce) : ∀ w ∈ a.iVars, w = v := by
  cases a with
  | classAtom c arg =>
    cases arg with
    | ind _ => intro _ hw; cases hw
    | var w =>
      simp only [encodeUnaryAtom] at h; split at h
      · rename_i hEq; intro u hu
        have := List.mem_singleton.mp hu; subst this; exact beq_iff_eq.mp hEq
      · cases h
  | objectPropertyAtom r a1 a2 =>
    cases a1 <;> cases a2
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i hc; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
        intro u hu
        simp only [SWRLAtom.iVars, IArg.vars, List.mem_eraseDups, List.mem_append, List.mem_singleton] at hu
        exact hu.elim (fun e => e ▸ beq_iff_eq.mp h1) (fun e => e ▸ beq_iff_eq.mp h2)
      · cases h
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i h1; intro u hu
        simp only [SWRLAtom.iVars, IArg.vars, List.append_nil, List.mem_eraseDups, List.mem_singleton] at hu
        exact hu ▸ beq_iff_eq.mp h1
      · cases h
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i h2; intro u hu
        simp only [SWRLAtom.iVars, IArg.vars, List.nil_append, List.mem_eraseDups, List.mem_singleton] at hu
        exact hu ▸ beq_iff_eq.mp h2
      · cases h
    · intro _ hw; simp [SWRLAtom.iVars, IArg.vars] at hw
  | dataPropertyAtom p a1 a2 =>
    cases a1 <;> cases a2
    · simp [encodeUnaryAtom] at h
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i h1; intro u hu
        have := List.mem_singleton.mp hu; subst this; exact beq_iff_eq.mp h1
      · cases h
    · simp [encodeUnaryAtom] at h
    · intro _ hw; cases hw
  | sameIndividualAtom a1 a2 | differentIndividualsAtom a1 a2 =>
    cases a1 <;> cases a2
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i hc; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
        intro u hu
        simp only [SWRLAtom.iVars, IArg.vars, List.mem_eraseDups, List.mem_append, List.mem_singleton] at hu
        exact hu.elim (fun e => e ▸ beq_iff_eq.mp h1) (fun e => e ▸ beq_iff_eq.mp h2)
      · cases h
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i h1; intro u hu
        simp only [SWRLAtom.iVars, IArg.vars, List.append_nil, List.mem_eraseDups, List.mem_singleton] at hu
        exact hu ▸ beq_iff_eq.mp h1
      · cases h
    · simp only [encodeUnaryAtom] at h; split at h
      · rename_i h2; intro u hu
        simp only [SWRLAtom.iVars, IArg.vars, List.nil_append, List.mem_eraseDups, List.mem_singleton] at hu
        exact hu ▸ beq_iff_eq.mp h2
      · cases h
    · intro _ hw; simp [SWRLAtom.iVars, IArg.vars] at hw
  | dataRangeAtom _ _ => simp [encodeUnaryAtom] at h
  | builtinAtom _ _ => simp [encodeUnaryAtom] at h

/-- Roll up a body-only individual variable `iv` linked via an `objectPropertyAtom` into a
    nominal-guarded existential restriction `∃rel.(oneOf(namedInds) ⊓ C₁ ⊓ … ⊓ Cₖ)` on the
    anchor argument, eliminating `iv` without grounding blowup. -/
def rollupOneIndVar (namedInds : List IRI) (r : SWRLRule) (iv : IRI) : Option SWRLRule :=
  if r.headIVars.contains iv then none
  else
    let mentioning := r.body.filter fun a => a.iVars.contains iv
    let others := r.body.filter fun a => !a.iVars.contains iv
    match extractFirstIndLink iv mentioning with
    | none => none
    | some (rel, anchor, restMent) =>
      match restMent.mapM (encodeUnaryAtom iv) with
      | none => none
      | some ces =>
        let guard := ClassExpr.oneOf (namedInds.map Individual.named)
        let filler := ClassExpr.intersect (guard :: ces)
        some { r with body := .classAtom (.objectSome rel filler) anchor :: others }

/-- Kernel-verified equivalence of DL-safe body-only individual-variable roll-up. -/
theorem rollupOneIndVar_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r r' : SWRLRule} {iv : IRI}
    (h : rollupOneIndVar namedInds r iv = some r') :
    satisfiesDLSafeRule bSem namedInds i r' ↔ satisfiesDLSafeRule bSem namedInds i r := by
  unfold rollupOneIndVar at h
  split at h
  · cases h
  · rename_i hNotHead
    dsimp only at h
    let mentioning := r.body.filter (fun a => a.iVars.contains iv)
    let others := r.body.filter (fun a => !a.iVars.contains iv)
    change (match extractFirstIndLink iv mentioning with
      | none => none
      | some (rel, anchor, restMent) =>
        match restMent.mapM (encodeUnaryAtom iv) with
        | none => none
        | some ces =>
          some { r with body := .classAtom (.objectSome rel (ClassExpr.intersect (.oneOf (namedInds.map Individual.named) :: ces))) anchor :: others }) = some r' at h
    cases hlk : extractFirstIndLink iv mentioning with
    | none => rw [hlk] at h; cases h
    | some res =>
      rcases res with ⟨rel, anchor, restMent⟩
      rw [hlk] at h; dsimp only at h
      cases hces : restMent.mapM (encodeUnaryAtom iv) with
      | none => rw [hces] at h; cases h
      | some ces =>
        rw [hces] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hAncNe, linkAtom, hLinkMent, hLinkForm, hRestSub, hMentCov⟩ := extractFirstIndLink_spec hlk
        have hLinkBody : linkAtom ∈ r.body := (List.mem_filter.mp hLinkMent).1
        obtain ⟨hCeFwd, hCeBwd⟩ := mem_mapM_some hces
        have hIVarsSub : ∀ v, v ∈ ({ body := SWRLAtom.classAtom (.objectSome rel (ClassExpr.intersect (.oneOf (namedInds.map Individual.named) :: ces))) anchor :: others, head := r.head } : SWRLRule).iVars → v ∈ r.iVars := by
          intro v hv
          simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars,
            List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_cons] at hv ⊢
          rcases hv with ⟨a, rfl | haOth, hva⟩ | hhd
          · left
            refine ⟨linkAtom, hLinkBody, ?_⟩
            rcases hLinkForm with rfl | ⟨rel0, rfl, rfl⟩
            · exact List.mem_eraseDups.mpr (List.mem_append_left _ hva)
            · exact List.mem_eraseDups.mpr (List.mem_append_right _ hva)
          · left; exact ⟨a, (List.mem_filter.mp haOth).1, hva⟩
          · right; exact hhd
        have hIVarsBack : ∀ v ∈ r.iVars, v = iv ∨ v ∈ ({ body := SWRLAtom.classAtom (.objectSome rel (ClassExpr.intersect (.oneOf (namedInds.map Individual.named) :: ces))) anchor :: others, head := r.head } : SWRLRule).iVars := by
          intro v hv
          by_cases hviv : v = iv
          · exact Or.inl hviv
          · right
            simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars,
              List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_cons] at hv ⊢
            rcases hv with ⟨a, haBody, hva⟩ | hhd
            · by_cases hcont : a.iVars.contains iv
              · have haMent : a ∈ mentioning := List.mem_filter.mpr ⟨haBody, hcont⟩
                rcases hMentCov a haMent with rfl | haRest
                · left
                  refine ⟨_, Or.inl rfl, ?_⟩
                  rcases hLinkForm with rfl | ⟨rel0, rfl, rfl⟩
                  · simp only [SWRLAtom.iVars, List.mem_eraseDups, List.mem_append, IArg.vars, List.mem_singleton] at hva
                    exact hva.elim id (fun e => absurd e hviv)
                  · simp only [SWRLAtom.iVars, List.mem_eraseDups, List.mem_append, IArg.vars, List.mem_singleton] at hva
                    exact hva.elim (fun e => absurd e hviv) id
                · obtain ⟨ce, _, hEnc⟩ := hCeFwd a haRest
                  exact absurd (encodeUnaryAtom_iVars_sub hEnc v hva) hviv
              · left
                have hnotb : (!a.iVars.contains iv) = true := by
                  cases hc : a.iVars.contains iv
                  · rfl
                  · exact absurd hc hcont
                exact ⟨a, Or.inr (List.mem_filter.mpr ⟨haBody, hnotb⟩), hva⟩
            · right; exact hhd
        have hIvInR : iv ∈ r.iVars := by
          refine iVars_mem_of_body hLinkBody ?_
          rcases hLinkForm with rfl | ⟨rel0, rfl, rfl⟩
          · exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_singleton_self _))
          · exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_singleton_self _))
        constructor
        · intro hr' σI σD hBound hbody a ha
          refine hr' σI σD (fun v hv => hBound v (hIVarsSub v hv)) ?_ a ha
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hbOth
          · simp only [atomHolds, classHolds]
            refine ⟨σI iv, ?_, ?_⟩
            · have hLkH := hbody linkAtom hLinkBody
              rcases hLinkForm with rfl | ⟨rel0, rfl, rfl⟩
              · exact hLkH
              · exact (objectHolds_converse i rel0 (evalIArg i σI anchor) (σI iv)).mpr hLkH
            · rw [classHolds_intersect]
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · obtain ⟨ind, hindMem, hσiv⟩ := hBound iv hIvInR
                exact ⟨.named ind, List.mem_map_of_mem hindMem, hσiv.symm⟩
              · obtain ⟨a0, ha0Rest, hEnc⟩ := hCeBwd c hc'
                have ha0Body : a0 ∈ r.body := (List.mem_filter.mp (hRestSub a0 ha0Rest)).1
                exact (encodeUnaryAtom_holds_iff bSem i iv σI σD hEnc).mpr (hbody a0 ha0Body)
          · exact hbody b (List.mem_filter.mp hbOth).1
        · intro hr σI σD hBound' hbody' a ha
          have hEx := hbody' _ (List.mem_cons_self ..)
          simp only [atomHolds, classHolds] at hEx
          obtain ⟨y, hrel, hyFill⟩ := hEx
          rw [classHolds_intersect] at hyFill
          have hGuard := hyFill (.oneOf (namedInds.map Individual.named)) (List.mem_cons_self ..)
          obtain ⟨ind', hind'Mem, hind'Eq⟩ := hGuard
          obtain ⟨aName, haNameMem, rfl⟩ := List.mem_map.mp hind'Mem
          let σI' : IRI → i.Object := fun w => if w == iv then y else σI w
          have hσI'iv : σI' iv = y := by simp [σI']
          have hAncEq : evalIArg i σI' anchor = evalIArg i σI anchor := by
            cases anchor with
            | ind _ => rfl
            | var u =>
              have hne : u ≠ iv := fun e => hAncNe (e ▸ rfl)
              simp [evalIArg, σI', hne]
          have hBound : ∀ v ∈ r.iVars, ∃ x ∈ namedInds, σI' v = i.individuals (.named x) := by
            intro v hv
            rcases hIVarsBack v hv with rfl | hv'
            · exact ⟨aName, haNameMem, hσI'iv.trans hind'Eq.symm⟩
            · by_cases hviv : v = iv
              · subst hviv; exact ⟨aName, haNameMem, hσI'iv.trans hind'Eq.symm⟩
              · obtain ⟨x, hxMem, hxEq⟩ := hBound' v hv'
                exact ⟨x, hxMem, by simp [σI', hviv, hxEq]⟩
          have hHeadAgree : ∀ v ∈ a.iVars, σI' v = σI v := fun v hv => by
            have hne : v ≠ iv := by
              intro heq; subst heq
              have hmem : v ∈ r.headIVars :=
                List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a, ha, hv⟩)
              exact hNotHead (List.contains_iff_mem.mpr hmem)
            simp [σI', hne]
          have hBody' : ∀ b ∈ r.body, atomHolds bSem i σI' σD b := by
            intro b hb
            by_cases hcont : b.iVars.contains iv
            · have hbMent : b ∈ mentioning := List.mem_filter.mpr ⟨hb, hcont⟩
              rcases hMentCov b hbMent with rfl | hbRest
              · rcases hLinkForm with rfl | ⟨rel0, rfl, rfl⟩
                · simp only [atomHolds]; rw [hAncEq]; simp only [evalIArg, hσI'iv]; exact hrel
                · simp only [atomHolds]; rw [hAncEq]; simp only [evalIArg, hσI'iv]
                  exact (objectHolds_converse i rel0 (evalIArg i σI anchor) y).mp hrel
              · obtain ⟨ce, hceMem, hEnc⟩ := hCeFwd b hbRest
                exact (encodeUnaryAtom_holds_iff bSem i iv σI' σD hEnc).mp
                  (hσI'iv.symm ▸ hyFill ce (List.mem_cons_of_mem _ hceMem))
            · have hnotb : (!b.iVars.contains iv) = true := by
                cases hc : b.iVars.contains iv
                · rfl
                · exact absurd hc hcont
              have hbOth : b ∈ others := List.mem_filter.mpr ⟨hb, hnotb⟩
              have hAgreeB : ∀ v ∈ b.iVars, σI' v = σI v := fun v hv => by
                have hne : v ≠ iv := fun heq => hcont (List.contains_iff_mem.mpr (heq ▸ hv))
                simp [σI', hne]
              exact (atomHolds_iVars_congr bSem i hAgreeB).mpr (hbody' b (List.mem_cons_of_mem _ hbOth))
          exact (atomHolds_iVars_congr bSem i hHeadAgree).mp (hr σI' σD hBound hBody' a ha)

/-- Iteratively roll up all eliminable body-only individual variables in `r`. -/
def rollupLocalIndVars (namedInds : List IRI) (r : SWRLRule) : SWRLRule :=
  r.bodyIVars.foldl (fun cur iv => (rollupOneIndVar namedInds cur iv).getD cur) r

theorem rollupLocalIndVars_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} (r : SWRLRule) :
    satisfiesDLSafeRule bSem namedInds i (rollupLocalIndVars namedInds r) ↔
      satisfiesDLSafeRule bSem namedInds i r := by
  unfold rollupLocalIndVars
  have hfold : ∀ (vars : List IRI) (cur : SWRLRule),
      satisfiesDLSafeRule bSem namedInds i
        (vars.foldl (fun c iv => (rollupOneIndVar namedInds c iv).getD c) cur) ↔
      satisfiesDLSafeRule bSem namedInds i cur := by
    intro vars
    induction vars with
    | nil => intro cur; exact Iff.rfl
    | cons v rest ih =>
      intro cur
      simp only [List.foldl_cons]
      refine (ih _).trans ?_
      cases hstep : rollupOneIndVar namedInds cur v with
      | none => exact Iff.rfl
      | some cur' => exact rollupOneIndVar_holds_iff bSem hstep
  exact hfold r.bodyIVars r

theorem satisfiesDLSafeRule_subst_one_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {namedInds : List IRI} {i : Interpretation dm} {r : SWRLRule} {v : IRI} (hv : v ∈ r.iVars) :
    (∀ a ∈ namedInds, satisfiesDLSafeRule bSem namedInds i (r.subst [(v, .named a)] [])) ↔
      satisfiesDLSafeRule bSem namedInds i r := by
  have hEqD : ∀ σD : IRI → i.Data, applyEnvD i [] σD = σD := fun _ => by funext w; rfl
  constructor
  · intro hall σI σD hBound hbody hAtom hMem
    obtain ⟨a, haMem, hσv⟩ := hBound v hv
    have hAgree : ∀ w, applyEnvI i [(v, .named a)] σI w = σI w := fun w => by
      simp only [applyEnvI, List.lookup]
      cases hwk : (w == v) with
      | true => have e := beq_iff_eq.mp hwk; subst e; exact hσv.symm
      | false => rfl
    have hSubVars : ∀ w ∈ (r.subst [(v, .named a)] []).iVars, w ∈ r.iVars := by
      intro w hw
      simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, SWRLRule.subst,
        List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hw ⊢
      have hAtomVar : ∀ (at0 : SWRLAtom), w ∈ (at0.subst [(v, .named a)] []).iVars → w ∈ at0.iVars := by
        intro at0 hat
        have hIArg : ∀ (x : IArg), w ∈ (x.subst [(v, .named a)]).vars → w ∈ x.vars := fun x hx => by
          cases x with
          | ind _ => cases hx
          | var u =>
            simp only [IArg.subst, List.lookup] at hx
            cases huv : (u == v)
            · simp [huv] at hx; exact hx
            · simp [huv, IArg.vars] at hx
        cases at0 with
        | classAtom _ x => exact hIArg x hat
        | dataRangeAtom _ _ => cases hat
        | objectPropertyAtom _ x y | sameIndividualAtom x y | differentIndividualsAtom x y =>
          simp only [SWRLAtom.subst, SWRLAtom.iVars, List.mem_eraseDups, List.mem_append] at hat ⊢
          exact hat.elim (fun h1 => Or.inl (hIArg x h1)) (fun h2 => Or.inr (hIArg y h2))
        | dataPropertyAtom _ x _ => exact hIArg x hat
        | builtinAtom _ _ => cases hat
      rcases hw with ⟨_, ⟨b0, hb0, rfl⟩, hwb⟩ | ⟨_, ⟨a0, ha0, rfl⟩, hwa⟩
      · exact Or.inl ⟨b0, hb0, hAtomVar b0 hwb⟩
      · exact Or.inr ⟨a0, ha0, hAtomVar a0 hwa⟩
    have hSubBody : ∀ b ∈ (r.subst [(v, .named a)] []).body, atomHolds bSem i σI σD b := by
      intro b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      rw [atomHolds_subst_iff, hEqD]
      exact (atomHolds_iVars_congr bSem i fun w _ => hAgree w).mpr (hbody b0 hb0)
    have hRes := hall a haMem σI σD (fun w hw => hBound w (hSubVars w hw)) hSubBody
      (hAtom.subst [(v, .named a)] []) (List.mem_map_of_mem hMem)
    rw [atomHolds_subst_iff, hEqD] at hRes
    exact (atomHolds_iVars_congr bSem i fun w _ => hAgree w).mp hRes
  · intro hr a haMem σI σD hBound hbody hAtom hMem
    obtain ⟨a0, ha0Mem, rfl⟩ := List.mem_map.mp hMem
    rw [atomHolds_subst_iff, hEqD]
    let σI' := applyEnvI i [(v, .named a)] σI
    have hBound' : ∀ w ∈ r.iVars, ∃ x ∈ namedInds, σI' w = i.individuals (.named x) := by
      intro w hw
      by_cases hwv : w = v
      · subst hwv; exact ⟨a, haMem, by simp [σI', applyEnvI, List.lookup]⟩
      · have hwSub : w ∈ (r.subst [(v, .named a)] []).iVars := by
          have hIArg : ∀ (x : IArg), w ∈ x.vars → w ∈ (x.subst [(v, .named a)]).vars := fun x hx => by
            cases x with
            | ind _ => cases hx
            | var u =>
              have huw : w = u := List.mem_singleton.mp hx; subst huw
              simp [IArg.subst, List.lookup, beq_false_of_ne hwv, IArg.vars]
          have hAtomVar : ∀ (at0 : SWRLAtom), w ∈ at0.iVars → w ∈ (at0.subst [(v, .named a)] []).iVars := by
            intro at0 hat
            cases at0 with
            | classAtom _ x => exact hIArg x hat
            | dataRangeAtom _ _ => cases hat
            | objectPropertyAtom _ x y | sameIndividualAtom x y | differentIndividualsAtom x y =>
              simp only [SWRLAtom.subst, SWRLAtom.iVars, List.mem_eraseDups, List.mem_append] at hat ⊢
              exact hat.elim (fun h1 => Or.inl (hIArg x h1)) (fun h2 => Or.inr (hIArg y h2))
            | dataPropertyAtom _ x _ => exact hIArg x hat
            | builtinAtom _ _ => cases hat
          simp only [SWRLRule.iVars, SWRLRule.bodyIVars, SWRLRule.headIVars, SWRLRule.subst,
            List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hw ⊢
          rcases hw with ⟨b0, hb0, hwb⟩ | ⟨a0', ha0', hwa⟩
          · exact Or.inl ⟨b0.subst [(v, .named a)] [], ⟨b0, hb0, rfl⟩, hAtomVar b0 hwb⟩
          · exact Or.inr ⟨a0'.subst [(v, .named a)] [], ⟨a0', ha0', rfl⟩, hAtomVar a0' hwa⟩
        obtain ⟨x, hxMem, hxEq⟩ := hBound w hwSub
        exact ⟨x, hxMem, by simp [σI', applyEnvI, List.lookup, beq_false_of_ne hwv, hxEq]⟩
    have hBody' : ∀ b ∈ r.body, atomHolds bSem i σI' σD b := fun b hb => by
      have h1 := hbody (b.subst [(v, .named a)] []) (List.mem_map_of_mem hb)
      rw [atomHolds_subst_iff, hEqD] at h1
      exact h1
    exact hr σI' σD hBound' hBody' a0 ha0Mem


end Sabrina.OWL2.SWRL
