import Sabrina.Services.Rules.SWRLReduction.FastCheckSound

/-!
# Range lemmas for violated data rules

A violated rule instance speaks about the data values one model chose. Refuting it value by value
does not end when a value is only bounded (`age ≥ 18`): the next model picks the next value. The
rules built here follow from the instance and speak about whole ranges instead.

* `cutRule`: `v > w` follows from `v ≥ c` and `c > w`, so a rule that compares two data values
  gives rules that compare each with the constant `c` (`realBuiltinSem_cut`).
* `widenHead`: a head atom `q(y, v)` with `v` in a range `D` gives `y : ∃q.D`. `D` is the region of
  the chosen value: the ranges of the ontology that contain it and the complements of those that
  do not.
* `rollGround` and `tightenRule`: the compared variables then occur in one data atom each and roll
  up into restrictions, over integers when the chosen values are integers.

Every step weakens the rule (`GHolds`), so the lemmas hold wherever the rules do
(`mem_openLemmas_holds`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-! ## 1. Cutting comparisons -/

/-- Replace a comparison of two data variables by two comparisons with the value of one of them. -/
def cutAtom (lit : IRI → Option Literal) (first : Bool) : SWRLAtom → List SWRLAtom
  | .builtinAtom b [.var v, .var w] =>
    match weakOrderBuiltin? b, lit (if first then v else w) with
    | some wk, some l =>
      match decodeLiteral l with
      | some (.number _) =>
        if first then [.builtinAtom wk [.var v, .lit l], .builtinAtom b [.lit l, .var w]]
        else [.builtinAtom b [.var v, .lit l], .builtinAtom wk [.lit l, .var w]]
      | _ => [.builtinAtom b [.var v, .var w]]
    | _, _ => [.builtinAtom b [.var v, .var w]]
  | a => [a]

def cutRule (lit : IRI → Option Literal) (first : Bool) (r : SWRLRule) : SWRLRule :=
  { r with body := r.body.flatMap (cutAtom lit first) }

theorem cutAtom_holds {i : Interpretation realDatatypeMap} {σI : IRI → i.Object}
    {σD : IRI → i.Data} {lit : IRI → Option Literal} {first : Bool} {a : SWRLAtom}
    (h : ∀ a' ∈ cutAtom lit first a, atomHolds realBuiltinSem i σI σD a') :
    atomHolds realBuiltinSem i σI σD a := by
  unfold cutAtom at h
  split at h
  · rename_i b v w
    split at h
    · rename_i wk l hwk _
      split at h
      · rename_i c hl
        split at h <;>
          (have h1 := h _ (List.mem_cons_self ..)
           have h2 := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        · exact realBuiltinSem_cut i hwk hl (.inr ⟨h1, h2⟩)
        · exact realBuiltinSem_cut i hwk hl (.inl ⟨h1, h2⟩)
      · exact h _ (List.mem_singleton_self _)
    · exact h _ (List.mem_singleton_self _)
  · exact h _ (List.mem_singleton_self _)

theorem cutRule_holds {i : Interpretation realDatatypeMap} {lit : IRI → Option Literal}
    {first : Bool} {r : SWRLRule} (h : GHolds realBuiltinSem i r) :
    GHolds realBuiltinSem i (cutRule lit first r) := fun σI σD hb =>
  h σI σD fun _ ha => cutAtom_holds fun a' ha' => hb a' (List.mem_flatMap.mpr ⟨_, ha, ha'⟩)

/-! ## 2. Widening head values to their region -/

def widenAtom (region : IRI → Option DataRange) : SWRLAtom → SWRLAtom
  | .dataPropertyAtom q y (.var v) =>
    match region v with
    | some d => .classAtom (.dataSome q d) y
    | none => .dataPropertyAtom q y (.var v)
  | a => a

def widenHead (region : IRI → Option DataRange) (r : SWRLRule) : SWRLRule :=
  { body := r.body ++ r.headDVars.filterMap fun v => (region v).map fun d => .dataRangeAtom d (.var v)
    head := r.head.map (widenAtom region) }

theorem widenHead_holds {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {i : Interpretation dm}
    {region : IRI → Option DataRange} {r : SWRLRule} (h : GHolds bSem i r) :
    GHolds bSem i (widenHead region r) := by
  intro σI σD hb a ha
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  have h0 := h σI σD (fun b hb' => hb b (List.mem_append_left _ hb')) a0 ha0
  unfold widenAtom
  split
  · rename_i q y v
    split
    · rename_i d hd
      refine ⟨σD v, h0, hb (.dataRangeAtom d (.var v)) (List.mem_append_right _ ?_)⟩
      refine List.mem_filterMap.mpr ⟨v, ?_, by rw [hd]; rfl⟩
      simp only [SWRLRule.headDVars, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨_, ha0, by simp [SWRLAtom.dVars, DArg.vars]⟩
    · exact h0
  · exact h0

/-! ## 3. Rolling up, over integers -/

theorem gHolds_iff_dlSafe {dm : DatatypeMap} (bSem : BuiltinSemantics dm) (i : Interpretation dm)
    {r : SWRLRule} (h : r.iVars = []) : satisfiesDLSafeRule bSem [] i r ↔ GHolds bSem i r := by
  unfold satisfiesDLSafeRule GHolds
  simp [h]

/-- Drop repeated body atoms: grounding two variables to one individual repeats its atoms, and
    only a data variable in a single data atom rolls up. -/
def dedupBody (r : SWRLRule) : SWRLRule := { r with body := r.body.eraseDups }

theorem dedupBody_holds {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {i : Interpretation dm}
    {r : SWRLRule} (h : GHolds bSem i r) : GHolds bSem i (dedupBody r) := fun σI σD hb =>
  h σI σD fun a ha => hb a (List.mem_eraseDups.mpr ha)

def rollGround (r : SWRLRule) : SWRLRule :=
  let r' := rollupLocalDataVars r
  if r.iVars.isEmpty && r'.iVars.isEmpty then r' else r

theorem rollGround_holds {i : Interpretation realDatatypeMap} {r : SWRLRule}
    (h : GHolds realBuiltinSem i r) : GHolds realBuiltinSem i (rollGround r) := by
  unfold rollGround
  dsimp only
  split
  · rename_i he
    simp only [Bool.and_eq_true, List.isEmpty_iff] at he
    exact (gHolds_iff_dlSafe _ i he.2).mp ((rollupLocalDataVars_real_holds_iff [] i r).mpr
      ((gHolds_iff_dlSafe _ i he.1).mpr h))
  · exact h

def tightenAtom : SWRLAtom → SWRLAtom
  | .classAtom (.dataSome p d) x => .classAtom (.dataSome p (DataModelCheck.tightenRealToInt d)) x
  | a => a

def tightenRule (r : SWRLRule) : SWRLRule := { r with body := r.body.map tightenAtom }

theorem tightenRule_holds {i : Interpretation realDatatypeMap} {r : SWRLRule}
    (h : GHolds realBuiltinSem i r) : GHolds realBuiltinSem i (tightenRule r) := by
  intro σI σD hb
  refine h σI σD fun a ha => ?_
  have ht := hb _ (List.mem_map_of_mem ha)
  unfold tightenAtom at ht
  split at ht
  · obtain ⟨y, hy, hd⟩ := ht
    exact ⟨y, hy, DataModelCheck.tightenRealToInt_imp i _ y hd⟩
  · exact ht

/-! ## 4. The ranges of the ontology -/

def classRanges : ClassExpr → List DataRange
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => classRanges c
  | .intersection a b | .union a b => classRanges a ++ classRanges b
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d | .dataExact _ _ d => [d]
  | .dataValue _ l => [.oneOf [l]]
  | .named _ | .oneOf _ | .objectValue .. | .objectSelf _ => []

def axiomRanges : Axiom → List DataRange
  | .subClassOf a b => classRanges a ++ classRanges b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classRanges
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => classRanges c
  | .dataPropertyRange _ d => [d]
  | .negativeDataAssertion _ _ l => [.oneOf [l]]
  | _ => []

/-- Up to `cap` data ranges of the ontology that the range solver decides. -/
def ontologyRanges (o : Ontology) (cap : Nat := 32) : List DataRange :=
  ((o.flatMap axiomRanges).filter fun d => d.realFree && d.isSROIQD).eraseDups.take cap

/-- The region of `v`: the ranges that contain it and the complements of the others. -/
def regionOf (rs : List DataRange) (v : Value) : DataRange :=
  DataModelCheck.combineRanges (rs.map fun d =>
    if SROIQD.Termination.evalDataRange d v then d else .complement d)

/-! ## 5. The lemmas of a violated instance -/

/-- Range lemmas of the ground instance `r1` for the violating data values `envD`. A candidate is
    used only when its body holds in the model, which `buildViolatedDataRules` needs. -/
def instanceLemmas (m : SROIQDModel) (rs : List DataRange) (r1 : SWRLRule)
    (envD : List (IRI × Value)) : List SWRLRule :=
  let lit := fun v => (envD.lookup v).bind DataModelCheck.valueToLiteralChecked?
  let region := fun v => (envD.lookup v).map (regionOf rs)
  let ints := envD.all fun p => DataModelCheck.isIntVal p.2
  let finish := fun r =>
    let r' := rollGround (widenHead region (dedupBody r))
    if ints then tightenRule r' else r'
  ([cutRule lit true r1, cutRule lit false r1].map finish).eraseDups.flatMap fun r' =>
    if DataModelCheck.dataBodyStatus m (evalGroundAtomInModel m) envD r'.body == some true then
      (DataModelCheck.buildViolatedDataRules r' envD).getD []
    else []

theorem mem_instanceLemmas_holds {m : SROIQDModel} {rs : List DataRange} {r1 gr : SWRLRule}
    {envD : List (IRI × Value)} (hm : gr ∈ instanceLemmas m rs r1 envD)
    {i : Interpretation realDatatypeMap} (h : GHolds realBuiltinSem i r1) :
    GHolds realBuiltinSem i gr := by
  unfold instanceLemmas at hm
  dsimp only at hm
  obtain ⟨r', hr', hm⟩ := List.mem_flatMap.mp hm
  rw [List.mem_eraseDups] at hr'
  have hr1 : GHolds realBuiltinSem i r' := by
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hr'
    have h2 : GHolds realBuiltinSem i r2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr2
      rcases hr2 with rfl | rfl <;> exact cutRule_holds h
    split
    · exact tightenRule_holds (rollGround_holds (widenHead_holds (dedupBody_holds h2)))
    · exact rollGround_holds (widenHead_holds (dedupBody_holds h2))
  split at hm
  · rename_i hb
    cases hv : DataModelCheck.buildViolatedDataRules r' envD with
    | none => simp [hv] at hm
    | some grs =>
      rw [hv] at hm
      exact DataModelCheck.buildViolatedDataRules_sound (beq_iff_eq.mp hb) hv hm i hr1
  · cases hm

/-- Range lemmas of every violated data-rule instance of `m`, those with fewer conditions first: a
    case that one of them refutes is then closed before the others split it. -/
def openLemmas (m : SROIQDModel) (rs : List DataRange) (N : List IRI) (rules : List SWRLRule) :
    List SWRLRule :=
  (((rules.filter SWRLRule.hasDVars).flatMap fun r =>
    (filteredVarAssignments m N r.body r.iVars).flatMap fun env =>
      let r1 := groundInstance r env
      ((DataModelCheck.enumDataEnvs m r1.body r1.dVars).getD []).flatMap fun envD =>
        if DataModelCheck.checkDataRule m (evalGroundAtomInModel m) r1 envD == .violated then
          instanceLemmas m rs r1 envD
        else []).eraseDups).mergeSort fun a b => a.body.length ≤ b.body.length

theorem mem_openLemmas_holds {m : SROIQDModel} {rs : List DataRange} {N : List IRI}
    {rules : List SWRLRule} {gr : SWRLRule} (hm : gr ∈ openLemmas m rs N rules)
    {i : Interpretation realDatatypeMap}
    (hr : ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r) : GHolds realBuiltinSem i gr := by
  unfold openLemmas at hm
  rw [List.mem_mergeSort, List.mem_eraseDups] at hm
  obtain ⟨r, hrm, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨env, henv, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨envD, -, hm⟩ := List.mem_flatMap.mp hm
  split at hm
  · exact mem_instanceLemmas_holds hm (groundInstance_gHolds realBuiltinSem
      (hr r (List.mem_filter.mp hrm).1) (filteredVarAssignments_bound henv))
  · cases hm

end Sabrina.OWL2.SWRL
