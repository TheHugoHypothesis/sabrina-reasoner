import Sabrina.Kernel.SaturationCompleteness.CertifyCore

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-- Sub-checker 4a: basic label-expansion fields (noBottom, noComplement, conj, disj, some, min,
    local all, self, atomValid), reading duals from a verified `dualArr` instead of recomputing
    and hashing `(c.concept j).dual` on every label of every active node. -/
def certLabelsBasicD (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (dualArr : Array (Option Nat)) : Bool :=
  let t := c.table
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      (st.labelList.getD v #[]).all fun j =>
        let notBot := match c.concept j with | .bottom => false | _ => true
        let noComp := match dualArr.getD j none with
          | some k => !lab.contains k
          | none => true
        let nodeOk := match t.nodes.getD j .top with
          | .conj l r => lab.contains l && lab.contains r
          | .disj l r =>
            labeledAlternative t lab t.nodes.size l || labeledAlternative t lab t.nodes.size r
          | .some ρ f => someOldB c ix st v ρ f || predSomeB c ix st crit v ρ f
          | .min cnt ρ f =>
            if cnt == 0 then true
            else minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f ||
              predMinB c ix st crit v cnt ρ f
          | .all ρ' g =>
            (!loops.contains ρ' || lab.contains g) &&
            edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains ρ' ||
              labeledAlternative t (st.labels.getD e.target {}) t.nodes.size g) &&
            inc.all (fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ' || (st.labels.getD p.2 {}).contains g)
          | .atom (.self r true) =>
            match t.lookupRole r with | some ρ => loops.contains ρ | none => true
          | .atom (.self r false) =>
            match t.lookupRole r with | some ρ => !affSet.contains ρ && !loops.contains ρ | none => false
          | .atom (.nom ..) | .atom (.dataSome ..) | .atom (.dataAll ..)
          | .atom (.dataValue ..) | .atom (.dataMin ..) | .atom (.dataMax ..) => true
          | .atom _ => false
          | _ => true
        notBot && noComp && nodeOk

/-- Sub-checker 4a: basic label-expansion fields (noBottom, noComplement, conj, disj, some, min,
    local all, self, atomValid). -/
def certLabelsBasic (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  certLabelsBasicD c ix st crit affSet
    (Array.ofFn (n := t.concepts.size) fun i => t.lookup (c.concept i.1).dual)

/-- Diagnostic only (no proof uses it): the active `(node, label, reason)` triples that make
    `certLabelsBasic` fail, at most `limit` of them. -/
def certLabelsBasicFailures (c : CoreTBox p) (st : State) (crit : Array Bool)
    (limit : Nat := 20) : Array (Nat × Nat × String) := Id.run do
  let t := c.table
  let ix := c.index
  let affSet := chainRoles c ix
  let mut out : Array (Nat × Nat × String) := #[]
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let edges := st.out.getD v #[]
    let inc := st.inn.getD v #[]
    let loops := st.loops.getD v {}
    for j in st.labelList.getD v #[] do
      let why : Option String :=
        if (match c.concept j with | .bottom => true | _ => false) then some "bottom"
        else if (match t.lookup (c.concept j).dual with | some k => lab.contains k | none => false) then
          some "complement"
        else match t.nodes.getD j .top with
          | .conj l r => if lab.contains l && lab.contains r then none else some "conj"
          | .disj l r =>
            if labeledAlternative t lab t.nodes.size l || labeledAlternative t lab t.nodes.size r then none
            else some "disj"
          | .some ρ f => if someOldB c ix st v ρ f || predSomeB c ix st crit v ρ f then none
            else some s!"some role={ρ} filler={f}"
          | .min cnt ρ f => if cnt == 0 || minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f ||
              predMinB c ix st crit v cnt ρ f then none
            else some s!"min {cnt} role={ρ} filler={f}"
          | .all ρ' g =>
            if !((!loops.contains ρ' || lab.contains g) &&
              edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains ρ' ||
                labeledAlternative t (st.labels.getD e.target {}) t.nodes.size g)) then
              some s!"all role={ρ'} filler={g} (out)"
            else if !(inc.all fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ' ||
                (st.labels.getD p.2 {}).contains g) then
              some s!"all role={ρ'} filler={g} (in)"
            else none
          | .atom (.self r true) =>
            if (match t.lookupRole r with | some ρ => loops.contains ρ | none => true) then none else some "self"
          | .atom (.self r false) =>
            if (match t.lookupRole r with | some ρ => !affSet.contains ρ && !loops.contains ρ | none => false) then none
            else some "not self"
          | .atom (.nom ..) | .atom (.dataSome ..) | .atom (.dataAll ..)
          | .atom (.dataValue ..) | .atom (.dataMin ..) | .atom (.dataMax ..) => none
          | .atom _ => some "atom"
          | _ => none
      if let some w := why then
        if out.size < limit then out := out.push (v, j, w)
  return out

/-- Semantic soundness property of a precomputed chain-all visibility map `visMap`. -/
def ChainAllVisSound (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Prop :=
  ∀ (ρ' g : Nat) (vis : Std.HashSet (Nat × Nat)), visMap[(ρ', g)]? = some vis →
    ∀ u q, (u, q) ∈ vis →
      (auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
      (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
        CanonGraphStep c st crit u a u' →
        ∀ q', (auto.step.getD q {})[a]? = some q' → (u', q') ∈ vis)

/-- Parallel verifier for `ChainAllVisSound`. -/
def certLabelsChainMaxVisOk (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Bool :=
  match auto? with
  | none => true
  | some auto =>
    parAllHashMap visByPair fun pg vis =>
      let g := pg.2
      parAllHashSet vis fun uq =>
        let (u, q) := uq
        (!auto.nullable.getD q false || (st.labels.getD u {}).contains g) &&
        allCanonGraphSteps ix st crit nomTbl u fun a u' =>
          !(isActive st crit u' && nomTbl.canonArr.getD u' u' == u') ||
          match (auto.step.getD q {})[a]? with
          | some q' => vis.contains (u', q')
          | none => true

theorem certLabelsChainMaxVisOk_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto? : Option RoleAuto} {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (h : certLabelsChainMaxVisOk c.index st crit auto? nomTbl visMap = true) :
    ∀ auto, auto? = some auto → ChainAllVisSound c st crit auto visMap := by
  intro auto hautoEq ρ' g vis hvisGet u q huqS
  unfold certLabelsChainMaxVisOk at h
  rw [hautoEq] at h; dsimp only at h
  have htbl := hnomTbl auto hautoEq
  have hcan := (checkNomCanonTable_sound c htbl).1
  have hEntry := parAllHashSet_sound (parAllHashMap_sound h (ρ', g) vis hvisGet) (u, q) huqS
  simp only [Bool.and_eq_true] at hEntry
  refine ⟨?_, ?_⟩
  · intro hnull
    have h1 := hEntry.1
    rw [hnull] at h1; simp only [Bool.not_true, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro a u' hu'Act hu'Can hcgs q' hstq
    have h1 := allCanonGraphSteps_sound c htbl hEntry.2 hcgs
    rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
      Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
    exact Std.HashSet.contains_iff_mem.mp h1

/-- Per-node checker of `certLabelsChainMax`, reading duals from a verified `dualArr` instead of
    rebuilding and hashing `(c.concept d).dual` on every `.max` check. -/
def certLabelsChainMaxNodesD (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
    (dualArr : Array (Option Nat)) : Bool :=
  let t := c.table
  let n := st.rep.size
  let nonComp := if auto?.isSome then true else checkNonComposedChains c ix affSet
  let tightList : Array (Array (Nat × Nat)) := Id.run do
    let mut out : Array (Array (Nat × Nat)) := Array.replicate n #[]
    for w in [0:n] do
      if isActive st crit w then
        let mut ts : Array (Nat × Nat) := #[]
        for j in st.labelList.getD w #[] do
          if let .max m s d := t.nodes.getD j .top then
            if mergeCandidates c ix st w s d == m then
              ts := ts.push (s, d)
        if !ts.isEmpty then out := out.set! w ts
    return out
  let decidedAt (w d : Nat) : Bool :=
    let lw := st.labels.getD w {}
    lw.contains d || match dualArr.getD d none with
      | some nd => lw.contains nd
      | none => false
  parAllRangeC n fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let labelsOk := (st.labelList.getD v #[]).all fun j =>
        match t.nodes.getD j .top with
        | .all ρ' g =>
          !affSet.contains ρ' ||
          (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
          match auto? with
          | some auto =>
            let cv := nomTbl.canonArr.getD v v
            let q0 := auto.init.getD ρ' 0
            let vis := visByPair.getD (ρ', g) {}
            (!auto.nullable.getD q0 false || (st.labels.getD cv {}).contains g) &&
            allCanonGraphSteps ix st crit nomTbl cv fun a u' =>
              !(isActive st crit u' && nomTbl.canonArr.getD u' u' == u') ||
              match (auto.step.getD q0 {})[a]? with
              | some q' => vis.contains (u', q')
              | none => true
          | none =>
            !hasPosNomArr c st v && nonComp && checkChainAll c ix st v ρ' g
        | .max m s d =>
          decide (s < t.roles.size) &&
          !affSet.contains s &&
          decide (mergeCandidates c ix st v s d ≤ m) &&
          (!loops.contains s || decidedAt v d) &&
          edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains s || decidedAt e.target d) &&
          (mergeCandidates c ix st v s d != m || (tightList.getD v #[]).contains (s, d))
        | _ => true
      let tightParentOk := edges.all fun e =>
        let tl := tightList.getD e.target #[]
        tl.isEmpty || hasPosNomArr c st e.target ||
        tl.all fun (s, d) =>
          !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD s s) ||
          (!lab.contains d && match dualArr.getD d none with
            | some nd => lab.contains nd
            | none => false)
      labelsOk && tightParentOk

/-- Per-node checker of `certLabelsChainMax`, assuming `visByPair` satisfies `ChainAllVisSound`. -/
def certLabelsChainMaxNodes (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Bool :=
  let t := c.table
  certLabelsChainMaxNodesD c ix st crit affSet auto? nomTbl visByPair
    (Array.ofFn (n := t.concepts.size) fun i => t.lookup (c.concept i.1).dual)

/-- Core of `certLabelsChainMax`, parameterized by a precomputed `visByPair` map. -/
def certLabelsChainMaxWithVis (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) : Bool :=
  certLabelsChainMaxVisOk ix st crit auto? nomTbl visByPair &&
  certLabelsChainMaxNodes c ix st crit affSet auto? nomTbl visByPair

/-- Sub-checker 4b: nonlocal chain universals and at-most cardinality bounds (`allChainClosed`,
    `maxNotAffected`, `maxBound`, `maxLoopDecided`, `maxOutDecided`, `maxTightParent`). -/
def certLabelsChainMax (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable)
    (visByPair? : Option (Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))) := none) : Bool :=
  let visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) :=
    match visByPair? with
    | some vp => vp
    | none =>
      match auto? with
      | some auto => buildChainAllVis c ix st crit affSet auto nomTbl
      | none => {}
  certLabelsChainMaxWithVis c ix st crit affSet auto? nomTbl visByPair

theorem certLabelsBasicD_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ k, k < c.table.concepts.size → dualArr.getD k none = c.table.lookup (c.concept k).dual)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsBasicD c c.index st crit affSet dualArr = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, c.concept j ≠ .bottom) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ k ∈ st.labels.getD v {},
      c.concept k ≠ (c.concept j).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .conj l r → l ∈ st.labels.getD v {} ∧ r ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .disj l r →
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size l = true ∨
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size r = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ f,
      c.table.nodes.getD j .top = .some ρ f →
      (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
      (∃ e ∈ (st.out.getD v #[]).toList,
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
      PredSome c st crit v ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ n ρ f,
      c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
      MinOld c st crit v n ρ f ∨ PredMin c st crit v n ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → ρ' ∈ st.loops.getD v {} → g ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ e ∈ (st.out.getD v #[]).toList,
        ρ' ∈ (c.index.superRoles.getD e.role #[]).toList →
        labeledAlternative c.table (st.labels.getD e.target {}) c.table.nodes.size g = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
        ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList → g ∈ st.labels.getD u {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r false) →
      ¬ AffectedRole p r ∧ ∀ ρ, c.table.lookupRole r = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ c',
      c.table.nodes.getD j .top = .atom c' →
      match c' with
      | .self .. | .nom .. | .dataSome .. | .dataAll ..
      | .dataValue .. | .dataMin .. | .dataMax .. => True
      | _ => False) := by
  unfold certLabelsBasicD at h
  dsimp only at h
  have hjEntry : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, _ := fun v hv j hj => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 j ((hll v hv j).mpr hj)
    simp only [Bool.and_eq_true] at h2
    exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv j hj hbot
    have h1 := (hjEntry v hv j hj).1.1
    rw [hbot] at h1; cases h1
  · intro v hv j hj k hk hdualEq
    have h1 := (hjEntry v hv j hj).1.2
    have hjlt := hlb v hv j hj
    have hklt := hlb v hv k hk
    have hlk : c.table.lookup (c.concept j).dual = some k := by
      have hlc := hcore.canon.lookupComplete k hklt
      have hck : c.table.concepts[k]'hklt = c.concept k := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
      rw [hck, hdualEq] at hlc
      exact hlc
    rw [hdual j hjlt, hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hk] at h1; cases h1
  · intro v hv j hj l r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨Std.HashSet.contains_iff_mem.mp hl, Std.HashSet.contains_iff_mem.mp hr⟩
  · intro v hv j hj l r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    exact Bool.or_eq_true_iff.mp h1
  · intro v hv j hj ρ f hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    rcases Bool.or_eq_true_iff.mp h1 with hold | hpred
    · exact (someOldB_sound hold).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr (predSomeB_sound (hll v hv) hpred))
  · intro v hv j hj cnt ρ f hnd hge
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    have hnz : (cnt == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by rw [hnz]; decide)] at h1
    rcases Bool.or_eq_true_iff.mp h1 with hold | hpred
    · rcases Bool.or_eq_true_iff.mp hold with hold | hnom
      · exact .inl (minOldB_sound hll hactOut hv hold)
      · exact .inl (minOldNomB_sound hll hactOut hv hnom)
    · exact .inr (predMinB_sound hll hactOut hv hpred)
  · intro v hv j hj ρ' g hnd hlo
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · intro v hv j hj ρ' g hnd e he hsup
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact h2
  · intro v hv j hj ρ' g hnd ρ u hin hsup
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.2 (ρ, u) hin
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · intro v hv j hj r hnd ρ hlk
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    rw [hlk] at h1; dsimp only at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro v hv j hj r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    cases hlk : c.table.lookupRole r with
    | none => rw [hlk] at h1; cases h1
    | some ρ₀ =>
      rw [hlk] at h1; dsimp only at h1
      obtain ⟨hnaff, hnlo⟩ := Bool.and_eq_true_iff.mp h1
      have hspec := Table.lookupRole_spec hlk
      have hlt : ρ₀ < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role ρ₀ = r := c.role_eq_of_getElem? hspec
      refine ⟨heq ▸ not_affected_of_not_mem_affSet c hcore haff hlt (by simpa using hnaff),
        fun ρ hlk' hmem => ?_⟩
      have hEq : ρ = ρ₀ := (Option.some.inj hlk').symm
      subst hEq
      rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnlo; cases hnlo
  · intro v hv j hj c' hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1
    cases c' <;> first | trivial | cases h1

theorem certLabelsBasic_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsBasic c c.index st crit affSet = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, c.concept j ≠ .bottom) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ k ∈ st.labels.getD v {},
      c.concept k ≠ (c.concept j).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .conj l r → l ∈ st.labels.getD v {} ∧ r ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .disj l r →
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size l = true ∨
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size r = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ f,
      c.table.nodes.getD j .top = .some ρ f →
      (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
      (∃ e ∈ (st.out.getD v #[]).toList,
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
      PredSome c st crit v ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ n ρ f,
      c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
      MinOld c st crit v n ρ f ∨ PredMin c st crit v n ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → ρ' ∈ st.loops.getD v {} → g ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ e ∈ (st.out.getD v #[]).toList,
        ρ' ∈ (c.index.superRoles.getD e.role #[]).toList →
        labeledAlternative c.table (st.labels.getD e.target {}) c.table.nodes.size g = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
        ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList → g ∈ st.labels.getD u {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r false) →
      ¬ AffectedRole p r ∧ ∀ ρ, c.table.lookupRole r = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ c',
      c.table.nodes.getD j .top = .atom c' →
      match c' with
      | .self .. | .nom .. | .dataSome .. | .dataAll ..
      | .dataValue .. | .dataMin .. | .dataMax .. => True
      | _ => False) :=
  certLabelsBasicD_sound c hcore (fun k hk => by
    simp [Array.getD_eq_getD_getElem?, hk]) haff hlb hll hactOut h

theorem certLabelsChainMaxNodesD_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    {dualArr : Array (Option Nat)}
    (hdual : ∀ d, dualArr.getD d none = c.table.lookup (c.concept d).dual ∨ dualArr.getD d none = none)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : ∀ a, auto? = some a → ChainAllVisSound c st crit a visMap)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMaxNodesD c c.index st crit affSet auto? nomTbl visMap dualArr = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) := by
  unfold certLabelsChainMaxNodesD at h
  dsimp only at h
  have hvBoth : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  have hdecSound : ∀ {w d : Nat},
      ((st.labels.getD w {}).contains d ||
        match dualArr.getD d none with
        | some nd => (st.labels.getD w {}).contains nd
        | none => false) = true →
      d ∈ st.labels.getD w {} ∨ ∃ nd ∈ st.labels.getD w {}, c.concept nd = (c.concept d).dual := by
    intro w d hd
    rcases Bool.or_eq_true_iff.mp hd with h1 | h2
    · exact .inl (Std.HashSet.contains_iff_mem.mp h1)
    · cases hlk : dualArr.getD d none with
      | none => rw [hlk] at h2; cases h2
      | some nd =>
        rw [hlk] at h2; dsimp only at h2
        have hlk' : c.table.lookup (c.concept d).dual = some nd := by
          rcases hdual d with heq | hnone
          · exact heq.symm.trans hlk
          · rw [hnone] at hlk; cases hlk
        exact .inr ⟨nd, Std.HashSet.contains_iff_mem.mp h2, c.concept_eq_of_getElem? (Table.lookup_spec hlk')⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- allChainClosed
    intro v hv j hj ρ' g hnd haffR
    have hjlt := hlb v hv j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    have hget : c.table.nodes[j]? = some (.all ρ' g) := by
      have h1 := Array.getElem?_eq_getElem hjN
      have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
      exact h1.trans (congrArg some (h2.symm.trans hnd))
    unfold Table.NodeOK at hok
    rw [hget] at hok
    cases hcj : c.table.concepts[j]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, rr, _, hrrGet, _, _⟩ := hok
      have hρ'lt : ρ' < c.table.roles.size := Table.lt_of_getElem? hrrGet
      have hρ'Aff : affSet.contains ρ' = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hρ'lt haffR)
      have h2 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
      rw [hnd] at h2; dsimp only at h2
      rw [hρ'Aff] at h2; simp only [Bool.not_true, Bool.false_or] at h2
      rcases Bool.or_eq_true_iff.mp h2 with hemp | hrest
      · simp only [Bool.and_eq_true] at hemp
        exact .inl ⟨Array.isEmpty_iff.mp hemp.1.1, Array.isEmpty_iff.mp hemp.1.2,
          not_mem_of_hashSet_isEmpty hemp.2⟩
      · cases hautoEq : auto? with
        | some auto =>
          have htbl := hnomTbl auto hautoEq
          have hcan := (checkNomCanonTable_sound c htbl).1
          rw [hautoEq] at hrest
          dsimp only at hrest
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨hnull0, hstep0⟩ := hrest
          let vis := visMap.getD (ρ', g) {}
          have hvisMem : ∀ u q, (u, q) ∈ vis →
              (auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
              (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
                CanonGraphStep c st crit u a u' →
                ∀ q', (auto.step.getD q {})[a]? = some q' → (u', q') ∈ vis) := by
            intro u q huq
            obtain ⟨visS, hvisGet, huqS⟩ := mem_getD_hashMap_hashSet huq
            have hvisEq : vis = visS := by
              change visMap.getD (ρ', g) {} = visS
              rw [Std.HashMap.getD_eq_getD_getElem?, hvisGet]; rfl
            have hS := hvisSound auto hautoEq ρ' g visS hvisGet u q huqS
            exact ⟨hS.1, fun a u' ha hc hstep q' hstq => hvisEq ▸ hS.2 a u' ha hc hstep q' hstq⟩
          have hcvEq : nomTbl.canonArr.getD v v = canonNom c st crit v := hcan v hv
          rw [hcvEq] at hnull0 hstep0
          refine .inr (.inl ⟨auto, hauto auto hautoEq,
            fun u q => (u = canonNom c st crit v ∧ q = auto.init.getD ρ' 0) ∨ (u, q) ∈ vis,
            .inl ⟨rfl, rfl⟩, ?_, ?_⟩)
          · intro u q hR hnull
            rcases hR with ⟨rfl, rfl⟩ | huq
            · rw [hnull] at hnull0; simp only [Bool.not_true, Bool.false_or] at hnull0
              exact Std.HashSet.contains_iff_mem.mp hnull0
            · exact (hvisMem u q huq).1 hnull
          · intro u q hR a u' hu'Act hu'Can hcgs q' hstq
            rcases hR with ⟨rfl, rfl⟩ | huq
            · have h1 := allCanonGraphSteps_sound c htbl hstep0 hcgs
              rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
                Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
              exact .inr (Std.HashSet.contains_iff_mem.mp h1)
            · exact .inr ((hvisMem u q huq).2 a u' hu'Act hu'Can hcgs q' hstq)
        | none =>
          rw [hautoEq] at hrest
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
          obtain ⟨⟨hnoNomV, hnc⟩, hchk⟩ := hrest
          refine .inr (.inr ⟨(fun hnom => by
            have hb := (hasPosNomArr_iff c (hll v hv)).mpr hnom
            rw [hb] at hnoNomV; cases hnoNomV),
            checkNonComposedChains_sound c hcore haff hnc, ?_⟩)
          intro ch hch b hsub word r₁ r₂ rest hword
          have hch1 := List.all_eq_true.mp hchk ch hch
          have hb1 := List.all_eq_true.mp hch1 b (by cases b <;> simp)
          cases hlk : c.table.lookupRole (ch.head, false) with
          | none => rw [hlk] at hb1; simp at hb1
          | some hid =>
            rw [hlk] at hb1; dsimp only at hb1
            have hspec := Table.lookupRole_spec hlk
            have hlt : hid < c.table.roles.size := Table.lt_of_getElem? hspec
            have heq : c.role hid = (ch.head, false) := c.role_eq_of_getElem? hspec
            have hhb : (if b then c.index.inverse.getD hid hid else hid) < c.table.roles.size ∧
                c.role (if b then c.index.inverse.getD hid hid else hid) = (ch.head, b) := by
              cases b with
              | false => exact ⟨hlt, heq⟩
              | true =>
                have hinv := c.index_inverse_sound hlt
                have h2' := hinv.2
                change c.role (c.index.inverse.getD hid hid) = flipRole (c.role hid) at h2'
                exact ⟨hinv.1, by simp only [↓reduceIte]; rw [h2', heq]; rfl⟩
            have hsupB := superRoles_of_roleSubStar c hcore.canon hhb.1 hρ'lt (by rw [hhb.2]; exact hsub)
            have hsupC : (c.index.superRoles.getD (if b then c.index.inverse.getD hid hid else hid) #[]).contains ρ' = true :=
              Array.contains_iff_mem.mpr (Array.mem_def.mpr hsupB)
            simp only [hsupC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1
            dsimp only [word] at hword
            rw [hword] at hb1; dsimp only at hb1
            cases hlk1 : c.table.lookupRole r₁ with
            | none => rw [hlk1] at hb1; simp at hb1
            | some id₁ =>
              cases hlk2 : c.table.lookupRole r₂ with
              | none => rw [hlk1, hlk2] at hb1; simp at hb1
              | some id₂ =>
                rw [hlk1, hlk2] at hb1; dsimp only at hb1
                have hspec1 := Table.lookupRole_spec hlk1
                have hlt1 : id₁ < c.table.roles.size := Table.lt_of_getElem? hspec1
                have heq1 : c.role id₁ = r₁ := c.role_eq_of_getElem? hspec1
                have hspec2 := Table.lookupRole_spec hlk2
                have hlt2 : id₂ < c.table.roles.size := Table.lt_of_getElem? hspec2
                have heq2 : c.role id₂ = r₂ := c.role_eq_of_getElem? hspec2
                have hstep1Ok : ∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
                    noPosNomHashSet c st u₁ = true ∧
                    allGraphSteps c c.index st u₁ (fun fwd₂ ρ₂ u₂ =>
                      !(c.index.superRoles.getD ρ₂ #[]).contains id₂ ||
                      (!(ch.body == [(ch.head, false), (ch.head, false)]) && rest.isEmpty &&
                       !fwd₁ && !fwd₂ && (st.labels.getD u₂ {}).contains g)) = true := by
                  intro fwd₁ ρ₁ u₁ hst1 hsub1
                  obtain ⟨hρ₁lt, hf1⟩ := allGraphSteps_sound c hb1 hst1
                  have hsup1 := superRoles_of_roleSubStar c hcore.canon hρ₁lt hlt1 (by rw [heq1]; exact hsub1)
                  have hc1 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup1)
                  rw [hc1] at hf1; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hf1
                  exact hf1
                refine ⟨fun fwd₁ ρ₁ u₁ hst1 hsub1 => noPosNomHashSet_sound c (hstep1Ok fwd₁ ρ₁ u₁ hst1 hsub1).1,
                  fun fwd₁ ρ₁ u₁ hst1 hsub1 fwd₂ ρ₂ u₂ hst2 hsub2 => ?_⟩
                obtain ⟨hρ₂lt, hf2⟩ := allGraphSteps_sound c (hstep1Ok fwd₁ ρ₁ u₁ hst1 hsub1).2 hst2
                have hsup2 := superRoles_of_roleSubStar c hcore.canon hρ₂lt hlt2 (by rw [heq2]; exact hsub2)
                have hc2 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup2)
                rw [hc2] at hf2
                simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hf2
                exact ⟨fun heq => by rw [heq] at hf2; simp at hf2,
                  List.isEmpty_iff.mp hf2.1.1.1.2, hf2.1.1.2, hf2.1.2,
                  Std.HashSet.contains_iff_mem.mp hf2.2⟩
  · -- maxNotAffected
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact not_affected_of_not_mem_affSet c hcore haff h1.1.1.1.1.1 h1.1.1.1.1.2
  · -- maxBound
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.2
  · -- maxLoopDecided
    intro v hv j hj m s d hnd hlo
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1.2
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxOutDecided
    intro v hv j hj m s d hnd e he hsup
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxTightParent
    intro u hu e he hnoNom j hj m s d hnd htight hsup
    have hwAct := hactOut u hu e he
    have h1 := array_all_sound (hvBoth e.target hwAct).1 j ((hll e.target hwAct j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    have heqB : (mergeCandidates c c.index st e.target s d != m) = false := by
      simp [htight]
    rw [heqB, Bool.false_or] at h2
    have htp := array_all_sound (hvBoth u hu).2 e he
    have hnomF : hasPosNomArr c st e.target = false :=
      Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll e.target hwAct)).mp ht)
    rcases Bool.or_eq_true_iff.mp htp with h1 | htp
    · rcases Bool.or_eq_true_iff.mp h1 with hemp | hnomT
      · exfalso; have hmem := mem_of_contains_array h2; rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
      · rw [hnomF] at hnomT; cases hnomT
    have hpair := array_all_sound htp (s, d) (mem_of_contains_array h2)
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at hpair; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpair
    refine ⟨fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hpair; simp at hpair, ?_⟩
    cases hlk : dualArr.getD d none with
    | none => rw [hlk] at hpair; simp at hpair
    | some nd =>
      rw [hlk] at hpair; dsimp only at hpair
      have hlk' : c.table.lookup (c.concept d).dual = some nd := by
        rcases hdual d with heq | hnone
        · exact heq.symm.trans hlk
        · rw [hnone] at hlk; cases hlk
      exact ⟨nd, Std.HashSet.contains_iff_mem.mp hpair.2, c.concept_eq_of_getElem? (Table.lookup_spec hlk')⟩

theorem certLabelsChainMaxNodes_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    {visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hvisSound : ∀ a, auto? = some a → ChainAllVisSound c st crit a visMap)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMaxNodes c c.index st crit affSet auto? nomTbl visMap = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) :=
  certLabelsChainMaxNodesD_sound c hcore (fun d => by
    by_cases hd : d < c.table.concepts.size
    · exact .inl (by simp [Array.getD_eq_getD_getElem?, hd])
    · exact .inr (by simp [Array.getD_eq_getD_getElem?, hd])) haff hauto hnomTbl hvisSound hlb hll hactOut h

theorem certLabelsChainMax_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    {visByPair? : Option (Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMax c c.index st crit affSet auto? nomTbl visByPair? = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) := by
  unfold certLabelsChainMax at h
  unfold certLabelsChainMaxWithVis at h
  obtain ⟨hvisOk, hnodes⟩ := Bool.and_eq_true_iff.mp h
  exact certLabelsChainMaxNodes_sound c hcore haff hauto hnomTbl
    (certLabelsChainMaxVisOk_sound c hnomTbl hvisOk) hlb hll hactOut hnodes

/-- Sub-checker 5: nominal closure (`nomCoo`, `nomCoLe`, `nomNegHasNode`, `nomTargetCountOne`). -/
def certNominals (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) : Bool :=
  let t := c.table
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let hasNomV := hasPosNomArr c st v
      let labelsOk := ll.all fun j =>
        match t.nodes.getD j .top with
        | .atom (.nom _ true) =>
          match st.nodeOf[j]? with
          | none => false
          | some r =>
            isActive st crit r &&
            (r == v ||
              (ll.all (st.labels.getD r {}).contains &&
               (st.labelList.getD r #[]).all lab.contains))
        | .atom (.nom a false) =>
          match t.lookup (.nom a true) with
          | none => false
          | some jpos =>
            match st.nodeOf[jpos]? with
            | none => false
            | some r => isActive st crit r
        | .max _ s _ =>
          if !hasNomV then true
          else
            let selfCanon :=
              ll.any (fun j0 =>
                match t.nodes.getD j0 .top with
                | .atom (.nom _ true) => st.nodeOf[j0]? == some v
                | _ => false) &&
              ll.all (fun jn =>
                match t.nodes.getD jn .top with
                | .atom (.nom _ true) =>
                  match st.nodeOf[jn]? with
                  | some r => decide (v ≤ r)
                  | none => true
                | _ => true)
            inc.all (fun p =>
              !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (selfCanon && isActive st crit p.2 && hasPosNomArr c st p.2 &&
                edges.any (fun e' => (ix.superRoles.getD e'.role #[]).contains s &&
                  (e'.target == p.2 ||
                    (st.labelList.getD p.2 #[]).any fun jn =>
                      match t.nodes.getD jn .top with
                      | .atom (.nom _ true) => (st.labels.getD e'.target {}).contains jn
                      | _ => false))))
        | _ => true
      let countOneOk := edges.all fun e =>
        decide (e.count ≤ 1) || !hasPosNomArr c st e.target
      labelsOk && countOneOk

/-- Diagnostic only (no proof uses it): active nodes and labels that make `certNominals` fail. -/
def certNominalsFailures (c : CoreTBox p) (st : State) (crit : Array Bool) (limit : Nat := 20) :
    Array (Nat × Nat × String) := Id.run do
  let t := c.table
  let ix := c.index
  let mut out : Array (Nat × Nat × String) := #[]
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let ll := st.labelList.getD v #[]
    let edges := st.out.getD v #[]
    let inc := st.inn.getD v #[]
    let loops := st.loops.getD v {}
    let hasNomV := hasPosNomArr c st v
    for j in ll do
      let why : Option String := match t.nodes.getD j .top with
        | .atom (.nom _ true) =>
          match st.nodeOf[j]? with
          | none => some "nominal without node"
          | some r =>
            if !isActive st crit r then some s!"nominal node {r} inactive"
            else if r == v then none
            else if !(ll.all (st.labels.getD r {}).contains) then some s!"labels not in nominal node {r}"
            else if !((st.labelList.getD r #[]).all lab.contains) then some s!"nominal node {r} has extra labels"
            else none
        | .atom (.nom a false) =>
          match t.lookup (.nom a true) with
          | none => some "negated nominal not interned"
          | some jpos =>
            match st.nodeOf[jpos]? with
            | none => some "negated nominal without node"
            | some r => if isActive st crit r then none else s!"negated nominal node {r} inactive"
        | .max m s _ =>
          if !hasNomV then none
          else
            let selfCanon :=
              ll.any (fun j0 =>
                match t.nodes.getD j0 .top with
                | .atom (.nom _ true) => st.nodeOf[j0]? == some v
                | _ => false) &&
              ll.all (fun jn =>
                match t.nodes.getD jn .top with
                | .atom (.nom _ true) =>
                  match st.nodeOf[jn]? with
                  | some r => decide (v ≤ r)
                  | none => true
                | _ => true)
            let incOk := inc.all (fun p =>
              !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (selfCanon && isActive st crit p.2 && hasPosNomArr c st p.2 &&
                edges.any (fun e' => (ix.superRoles.getD e'.role #[]).contains s &&
                  (e'.target == p.2 ||
                    (st.labelList.getD p.2 #[]).any fun jn =>
                      match t.nodes.getD jn .top with
                      | .atom (.nom _ true) => (st.labels.getD e'.target {}).contains jn
                      | _ => false))))
            if !incOk then some s!"max {m} role={s}: incoming edge (selfCanon={selfCanon})"
            else none
        | _ => none
      if let some w := why then
        if out.size < limit then out := out.push (v, j, w)
    for e in edges do
      if hasPosNomArr c st e.target && e.count > 1 && out.size < limit then
        out := out.push (v, e.target, s!"nominal target with count {e.count}")
  return out

theorem certNominals_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certNominals c c.index st crit = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {})) ∧
    (∀ v, ActiveNode st crit v → hasPosNom c st v →
      ∀ j ∈ st.labels.getD v {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
          s ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList →
          hasPosNom c st u ∧
          (∃ j0 ∈ st.labels.getD v {}, ∃ a0, c.table.nodes.getD j0 .top = .atom (.nom a0 true) ∧
            st.nodeOf[j0]? = some v) ∧
          (∀ jn ∈ st.labels.getD v {}, ∀ a r, c.table.nodes.getD jn .top = .atom (.nom a true) →
            st.nodeOf[jn]? = some r → v ≤ r) ∧
          ∃ e' ∈ (st.out.getD v #[]).toList,
            s ∈ (c.index.superRoles.getD e'.role #[]).toList ∧
            (e'.target = u ∨
              ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
                jn ∈ st.labels.getD e'.target {})) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a false) →
      ∃ jpos r, c.table.lookup (.nom a true) = some jpos ∧ st.nodeOf[jpos]? = some r ∧ ActiveNode st crit r) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      hasPosNom c st e.target → e.count ≤ 1) := by
  unfold certNominals at h
  dsimp only at h
  have hvOk : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := parAllRangeC_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv j hj a hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1
    cases hno : st.nodeOf[j]? with
    | none => rw [hno] at h1; cases h1
    | some r =>
      rw [hno] at h1
      obtain ⟨hrActB, heqOr⟩ := Bool.and_eq_true_iff.mp h1
      have hrAct := isActive_iff.mp hrActB
      refine ⟨r, rfl, hrAct, fun k => ?_⟩
      rcases Bool.or_eq_true_iff.mp heqOr with hrv | hsub
      · have hEq : r = v := beq_iff_eq.mp hrv; subst hEq; exact Iff.rfl
      · obtain ⟨hvr, hrv⟩ := Bool.and_eq_true_iff.mp hsub
        exact ⟨fun hk => Std.HashSet.contains_iff_mem.mp (array_all_sound hvr k ((hll v hv k).mpr hk)),
               fun hk => Std.HashSet.contains_iff_mem.mp (array_all_sound hrv k ((hll r hrAct k).mpr hk))⟩
  · intro v hv hnom j hj m s d hnd ρ u hin hs
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    have hnomB := (hasPosNomArr_iff c (hll v hv)).mpr hnom
    rw [hnd] at h1
    simp only [hnomB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 (ρ, u) hin
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hs)
    rw [hc] at h2; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
    obtain ⟨⟨⟨⟨hselfAny, hselfAll⟩, huActB⟩, huNomB⟩, houtAny⟩ := h2
    have huAct := isActive_iff.mp huActB
    refine ⟨(hasPosNomArr_iff c (hll u huAct)).mp huNomB, ?_, ?_, ?_⟩
    · obtain ⟨i, hi, h0Ok⟩ := Array.any_eq_true.mp hselfAny
      let j0 := (st.labelList.getD v #[])[i]
      have hj0 : j0 ∈ st.labels.getD v {} := (hll v hv j0).mp (Array.getElem_mem_toList hi)
      cases hnd0 : c.table.nodes.getD j0 .top with
      | atom c0 =>
        rw [hnd0] at h0Ok
        cases c0 with
        | nom a0 pol =>
          cases pol with
          | true => exact ⟨j0, hj0, a0, hnd0, beq_iff_eq.mp h0Ok⟩
          | false => cases h0Ok
        | _ => cases h0Ok
      | _ => rw [hnd0] at h0Ok; cases h0Ok
    · intro jn hjn a r hndN hnoN
      have h3 := array_all_sound hselfAll jn ((hll v hv jn).mpr hjn)
      rw [hndN, hnoN] at h3
      exact decide_eq_true_eq.mp h3
    · obtain ⟨i, hi, he'Ok⟩ := Array.any_eq_true.mp houtAny
      obtain ⟨hs', ht'⟩ := Bool.and_eq_true_iff.mp he'Ok
      refine ⟨(st.out.getD v #[])[i], Array.getElem_mem_toList hi,
        Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hs'), ?_⟩
      rcases Bool.or_eq_true_iff.mp ht' with heq | hany
      · exact .inl (beq_iff_eq.mp heq)
      · obtain ⟨k, hk, hknOk⟩ := Array.any_eq_true.mp hany
        let jn := (st.labelList.getD u #[])[k]
        have hjnU : jn ∈ st.labels.getD u {} := (hll u huAct jn).mp (Array.getElem_mem_toList hk)
        cases hndN : c.table.nodes.getD jn .top with
        | atom c0 =>
          rw [hndN] at hknOk
          cases c0 with
          | nom a pol =>
            cases pol with
            | true => exact .inr ⟨jn, hjnU, a, hndN, Std.HashSet.contains_iff_mem.mp hknOk⟩
            | false => cases hknOk
          | _ => cases hknOk
        | _ => rw [hndN] at hknOk; cases hknOk
  · intro v hv j hj a hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    cases hlk : c.table.lookup (.nom a true) with
    | none => rw [hlk] at h1; cases h1
    | some jpos =>
      rw [hlk] at h1; dsimp only at h1
      cases hno : st.nodeOf[jpos]? with
      | none => rw [hno] at h1; cases h1
      | some r =>
        rw [hno] at h1; dsimp only at h1
        exact ⟨jpos, r, rfl, hno, isActive_iff.mp h1⟩
  · intro v hv e he hnom
    have h1 := array_all_sound (hvOk v hv).2 e he
    have hnomB := (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnom
    rw [hnomB] at h1; simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at h1
    exact h1

/-- Sub-checker 6: `dataCSPClosed` and `dataAnteClosed`. -/
def certData (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  let dataAnte : Array Nat := posSet.fold (init := #[]) fun acc k =>
    if decide (k < t.concepts.size) && isPosDataConcept (c.concept k) then acc.push k else acc
  let dataAnteSet := arrayContainsSetC dataAnte
  let dataAnteOk := allHashSet posSet fun k =>
    !(decide (k < t.concepts.size) && isPosDataConcept (c.concept k)) || dataAnteSet.contains k
  dataAnteOk &&
  parAllRangeC st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let ds := nodeData t st v
      if ds.isEmpty then true
      else
        let csp := mkSubjectsDataCSP p [(0, ds)] []
        let lab := st.labels.getD v {}
        let solO := solveDataCSP csp
        let sol := solO.getD []
        csp.isSROIQD && solO.isSome &&
        dataAnte.all fun k =>
          lab.contains k || dataSolRefutes (c.concept k) sol ||
          ds.all fun d =>
            match dataLower d with
            | none => true
            | some low => dataImplies p low (c.concept k) == some false

theorem certData_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {posSet : Std.HashSet Nat} (hpos : checkPosSetClosed c posSet = true)
    (h : certData c st crit posSet = true) :
    (∀ v, ActiveNode st crit v → nodeData c.table st v ≠ [] →
      (mkSubjectsDataCSP p [(0, nodeData c.table st v)] []).isSROIQD = true ∧
      (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).isSome = true) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.concepts.size →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      isPosDataConcept (c.concept k) = true → k ∉ st.labels.getD v {} →
      (∀ d ∈ nodeData c.table st v, ∀ low, dataLower d = some low →
        dataImplies p low (c.concept k) = some false) ∨
      dataSolRefutes (c.concept k)
        ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).getD []) = true) := by
  unfold certData at h
  dsimp only at h
  obtain ⟨hdaOk, hnodes⟩ := Bool.and_eq_true_iff.mp h
  have hvOk : ∀ v, ActiveNode st crit v → nodeData c.table st v ≠ [] → _ := fun v hv hne => by
    have h1 := parAllRangeC_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    have hneB : (nodeData c.table st v).isEmpty = false := by
      cases hds : nodeData c.table st v with
      | nil => exact absurd hds hne
      | cons _ _ => rfl
    rw [hact, Bool.not_true, ite_eq_right (by decide), hneB, ite_eq_right (by decide)] at h1
    exact Bool.and_eq_true_iff.mp h1
  refine ⟨fun v hv hne => Bool.and_eq_true_iff.mp (hvOk v hv hne).1,
    fun v hv k hklt hpt hdata hkNot => ?_⟩
  by_cases hne : nodeData c.table st v = []
  · exact .inl fun d hd => by rw [hne] at hd; simp at hd
  have hkPos : k ∈ posSet := mem_posSet_of_tbox_posSubterm c hpos hpt
  have hkIn := mem_of_arrayContainsSetC (by
    have h1 := allHashSet_sound hdaOk k hkPos
    simp only [hklt, decide_true, hdata, Bool.and_self, Bool.not_true, Bool.false_or] at h1
    exact h1)
  have h2 := array_all_sound (hvOk v hv hne).2 k hkIn
  have hnotB : (st.labels.getD v {}).contains k = false := by
    cases hc : (st.labels.getD v {}).contains k with
    | false => rfl
    | true => exact absurd (Std.HashSet.contains_iff_mem.mp hc) hkNot
  rw [hnotB, Bool.false_or] at h2
  rcases Bool.or_eq_true_iff.mp h2 with hsr | hall
  · exact .inr hsr
  · refine .inl fun d hd low hlow => ?_
    have h3 := List.all_eq_true.mp hall d hd
    rw [hlow] at h3; dsimp only at h3
    exact beq_iff_eq.mp h3

/-- Untrusted backward-BFS witness for verifying `AutoExistClosed` over chain-affected
    antecedent existentials using exact nominal-collapsed graph steps. -/
private structure ChainExistWitness where
  reachByRole : Std.HashMap Nat (Std.HashSet Nat)
  accStatesForFiller : Std.HashMap Nat (Array Nat)
  revStepMap : Array (Std.HashMap Nat (Array Nat))
  witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat)
  initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat)

private def buildChainExistWitness (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (chainExistTriples : Array (Nat × Nat × Nat)) :
    ChainExistWitness := Id.run do
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut reachByRole : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut accStatesForFiller : Std.HashMap Nat (Array Nat) := {}
  let mut initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for (k, r, f) in chainExistTriples do
    let q0 := auto.init.getD r 0
    initToChainAntesF := initToChainAntesF.alter (q0, f) fun o => some ((o.getD #[]).push k)
    let rset ← match reachByRole[r]? with
      | some s => pure s
      | none =>
        let reach := autoReachableStates auto q0
        let mut s : Std.HashSet Nat := {}
        for q in reach do
          s := s.insert q
        reachByRole := reachByRole.insert r s
        pure s
    for q in rset do
      if auto.nullable.getD q false then
        accStatesForFiller := accStatesForFiller.alter f fun o =>
          let arr := o.getD #[]
          some (if arr.contains q then arr else arr.push q)
  let revStepMap := buildAutoRevStepMap auto
  let mut witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut witQ : Array (Nat × Nat × Nat) := #[]
  for u in [0:n] do
    if !isActive st crit u || canonOf u != u then continue
    for f in st.labelList.getD u #[] do
      for q in accStatesForFiller.getD f #[] do
        if !(witnessedAt.getD (u, q) {}).contains f then
          witnessedAt := witnessedAt.alter (u, q) fun old => some ((old.getD {}).insert f)
          witQ := witQ.push (u, q, f)
  let mut wh := 0
  while wh < witQ.size do
    let (u', q', f) := witQ[wh]!
    wh := wh + 1
    let rmap := revStepMap.getD q' {}
    if rmap.isEmpty then continue
    for w in nomTbl.members.getD u' #[] do
      for (a, u) in st.inn.getD w #[] do
        if isActive st crit u && canonOf u == u then
          for q in rmap.getD a #[] do
            if !(witnessedAt.getD (u, q) {}).contains f then
              witnessedAt := witnessedAt.alter (u, q) fun old => some ((old.getD {}).insert f)
              witQ := witQ.push (u, q, f)
    for e in st.out.getD u' #[] do
      if isActive st crit e.target then
        let cu := canonOf e.target
        let a := ix.inverse.getD e.role e.role
        for q in rmap.getD a #[] do
          if !(witnessedAt.getD (cu, q) {}).contains f then
            witnessedAt := witnessedAt.alter (cu, q) fun old => some ((old.getD {}).insert f)
            witQ := witQ.push (cu, q, f)
    for a in st.loops.getD u' {} do
      for q in rmap.getD a #[] do
        if !(witnessedAt.getD (u', q) {}).contains f then
          witnessedAt := witnessedAt.alter (u', q) fun old => some ((old.getD {}).insert f)
          witQ := witQ.push (u', q, f)
  return { reachByRole, accStatesForFiller, revStepMap, witnessedAt, initToChainAntesF }

def checkChainExistAuto (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (chainExistTriples : Array (Nat × Nat × Nat)) : Bool :=
  if chainExistTriples.isEmpty then true
  else
    let n := st.rep.size
    let w := buildChainExistWitness ix st crit auto nomTbl chainExistTriples
    let reachOk := chainExistTriples.all fun krf =>
      let r := krf.2.1
      let q0 := auto.init.getD r 0
      let rset := w.reachByRole.getD r {}
      rset.contains q0 &&
      allHashSet rset fun q =>
        (auto.stepList.getD q #[]).all fun aq => rset.contains aq.2
    let accMapOk := chainExistTriples.all fun krf =>
      let r := krf.2.1
      let f := krf.2.2
      allHashSet (w.reachByRole.getD r {}) fun q =>
        !auto.nullable.getD q false || (w.accStatesForFiller.getD f #[]).contains q
    let initMapOk := chainExistTriples.all fun krf =>
      let q0 := auto.init.getD krf.2.1 0
      (w.initToChainAntesF.getD (q0, krf.2.2) #[]).contains krf.1
    let revStepOk := allRange auto.numStates fun q =>
      (auto.stepList.getD q #[]).all fun aq =>
        ((w.revStepMap.getD aq.2 {}).getD aq.1 #[]).contains q
    let witBaseOk := parAllRangeC n fun u =>
      if !isActive st crit u || nomTbl.canonArr.getD u u != u then true
      else
        (st.labelList.getD u #[]).all fun f =>
          (w.accStatesForFiller.getD f #[]).all fun q =>
            (w.witnessedAt.getD (u, q) {}).contains f
    let witStepOk := parAllHashMap w.witnessedAt fun uq fs =>
      allCanonRevGraphSteps ix st crit nomTbl uq.1 fun a u =>
        !(isActive st crit u && nomTbl.canonArr.getD u u == u) ||
        ((w.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
          let dst := w.witnessedAt.getD (u, q) {}
          allHashSet fs fun f => dst.contains f
    let witInitOk := parAllHashMap w.witnessedAt fun vq fs =>
      !isActive st crit vq.1 ||
      allHashSet fs fun f =>
        (w.initToChainAntesF.getD (vq.2, f) #[]).all (st.labels.getD vq.1 {}).contains
    reachOk && accMapOk && initMapOk && revStepOk && witBaseOk && witStepOk && witInitOk

theorem checkChainExistAuto_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} {nomTbl : NomCanonTable} {chainExistTriples : Array (Nat × Nat × Nat)}
    (hauto : RoleAutoCert c auto)
    (htbl : checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (h : checkChainExistAuto c.index st crit auto nomTbl chainExistTriples = true)
    {v k r f : Nat} (hv : ActiveNode st crit v) (hrlt : r < c.table.roles.size)
    (hmem : (k, r, f) ∈ chainExistTriples.toList)
    (hkNot : k ∉ st.labels.getD v {}) :
    AutoExistClosed c st crit auto v r f := by
  unfold checkChainExistAuto at h
  have hne : chainExistTriples.isEmpty = false := by
    cases hemp : chainExistTriples.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
  rw [hne, ite_eq_right (by decide)] at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hreachOk, haccMapOk⟩, hinitMapOk⟩, hrevStepOk⟩, hwitBaseOk⟩,
    hwitStepOk⟩, hwitInitOk⟩
  have hcan := (checkNomCanonTable_sound c htbl).1
  let w := buildChainExistWitness c.index st crit auto nomTbl chainExistTriples
  let q0 := auto.init.getD r 0
  have hrTriple := Bool.and_eq_true_iff.mp (array_all_sound hreachOk (k, r, f) hmem)
  have hreach : ∀ q, AutoReach auto q0 q →
      q < auto.numStates ∧ q ∈ w.reachByRole.getD r {} := by
    intro q hqr
    induction hqr with
    | refl =>
      exact ⟨hauto.wf.initLt r hrlt, Std.HashSet.contains_iff_mem.mp hrTriple.1⟩
    | step _ hst ih =>
      obtain ⟨hq1lt, hq1Mem⟩ := ih
      obtain ⟨haMem, hq2lt⟩ := hauto.wf.stepMemList _ hq1lt _ _ hst
      have hq1All := allHashSet_sound hrTriple.2 _ hq1Mem
      exact ⟨hq2lt, Std.HashSet.contains_iff_mem.mp (array_all_sound hq1All (_, _) haMem)⟩
  have hinitK := mem_of_contains_array (array_all_sound hinitMapOk (k, r, f) hmem)
  refine ⟨fun u q => f ∈ w.witnessedAt.getD (u, q) {}, ?_, ?_, ?_⟩
  · -- ¬ B (canonNom v) q0
    intro hwt
    have hcvSpec := canonNom_spec_of_nomCoo c hll hcoo hv
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := parAllHashMap_sound hwitInitOk (canonNom c st crit v, q0) fs hget
    rw [isActive_iff.mpr hcvSpec.1, Bool.not_true, Bool.false_or] at h1
    have h2 := allHashSet_sound h1 f hfFs
    have hk := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hinitK)
    exact hkNot ((hcvSpec.2.2.1 k).mpr hk)
  · -- nullable filler base
    intro u q hu huCan hqr hnull hfU
    have hqMem := (hreach q hqr).2
    have hacc1 := allHashSet_sound (array_all_sound haccMapOk (k, r, f) hmem) q hqMem
    rw [hnull, Bool.not_true, Bool.false_or] at hacc1
    have h1 := parAllRangeC_sound hwitBaseOk u hu.1
    rw [isActive_iff.mpr hu, hcan u hu, huCan] at h1
    simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 f ((hll u hu f).mpr hfU)
    have h3 := array_all_sound h2 q (mem_of_contains_array hacc1)
    exact Std.HashSet.contains_iff_mem.mp h3
  · -- backward step
    intro u u' a q q' hu huCan _ _ hqr hrev hst hwt
    have hqlt := (hreach q hqr).1
    have haMem := (hauto.wf.stepMemList q hqlt a q' hst).1
    have hqRev := mem_of_contains_array (array_all_sound (allRange_sound hrevStepOk q hqlt) (a, q') haMem)
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := allCanonRevGraphSteps_sound c htbl (parAllHashMap_sound hwitStepOk (u', q') fs hget) hrev
    rw [isActive_iff.mpr hu, hcan u hu, huCan, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_or] at h1
    have h2 := array_all_sound h1 q hqRev
    exact Std.HashSet.contains_iff_mem.mp (allHashSet_sound h2 f hfFs)


end Sabrina.OWL2.SatGraph.Verification
