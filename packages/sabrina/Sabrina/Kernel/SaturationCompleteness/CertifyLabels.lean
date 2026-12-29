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
        | .max _ s d =>
          if !hasNomV || inc.isEmpty then true
          else
            let dualD? := t.lookup (c.concept d).dual
            let rCanon? : Option Nat := ll.foldl (fun acc jn =>
              match t.nodes.getD jn .top with
              | .atom (.nom _ true) =>
                match st.nodeOf[jn]? with
                | some r => some (match acc with | none => r | some b => min b r)
                | none => acc
              | _ => acc) none
            inc.all (fun p =>
              !isActive st crit p.2 ||
              !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (match dualD? with
               | some nd => (st.labels.getD p.2 {}).contains nd
               | none => false) ||
              (hasPosNomArr c st p.2 &&
                match rCanon? with
                | none => false
                | some r =>
                  let rCanonOk :=
                    isActive st crit r &&
                    ll.any (fun j0 =>
                      match t.nodes.getD j0 .top with
                      | .atom (.nom _ true) => st.nodeOf[j0]? == some r
                      | _ => false) &&
                    ll.all (fun jn =>
                      match t.nodes.getD jn .top with
                      | .atom (.nom _ true) =>
                        match st.nodeOf[jn]? with
                        | some r' => decide (r ≤ r')
                        | none => true
                      | _ => true)
                  let rEdges := st.out.getD r #[]
                  let rLoops := st.loops.getD r {}
                  let rLab := st.labels.getD r {}
                  rCanonOk &&
                  ((rLoops.contains s &&
                      (p.2 == r ||
                        (st.labelList.getD p.2 #[]).any fun jn =>
                          match t.nodes.getD jn .top with
                          | .atom (.nom _ true) => rLab.contains jn
                          | _ => false)) ||
                    rEdges.any (fun e' => (ix.superRoles.getD e'.role #[]).contains s &&
                      (e'.target == p.2 ||
                        (st.labelList.getD p.2 #[]).any fun jn =>
                          match t.nodes.getD jn .top with
                          | .atom (.nom _ true) => (st.labels.getD e'.target {}).contains jn
                          | _ => false)))))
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
    let hasNomV := hasPosNomArr c st v
    let rCanon? : Option Nat := ll.foldl (fun acc jn =>
      match t.nodes.getD jn .top with
      | .atom (.nom _ true) =>
        match st.nodeOf[jn]? with
        | some r => some (match acc with | none => r | some b => min b r)
        | none => acc
      | _ => acc) none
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
        | .max m s d =>
          if !hasNomV then none
          else
            let dualD? := t.lookup (c.concept d).dual
            let incOk := inc.all (fun p =>
              !isActive st crit p.2 ||
              !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (match dualD? with
               | some nd => (st.labels.getD p.2 {}).contains nd
               | none => false) ||
              (hasPosNomArr c st p.2 &&
                match rCanon? with
                | none => false
                | some r =>
                  let rCanonOk :=
                    isActive st crit r &&
                    ll.any (fun j0 =>
                      match t.nodes.getD j0 .top with
                      | .atom (.nom _ true) => st.nodeOf[j0]? == some r
                      | _ => false) &&
                    ll.all (fun jn =>
                      match t.nodes.getD jn .top with
                      | .atom (.nom _ true) =>
                        match st.nodeOf[jn]? with
                        | some r' => decide (r ≤ r')
                        | none => true
                      | _ => true)
                  let rEdges := st.out.getD r #[]
                  let rLoops := st.loops.getD r {}
                  let rLab := st.labels.getD r {}
                  rCanonOk &&
                  ((rLoops.contains s &&
                      (p.2 == r ||
                        (st.labelList.getD p.2 #[]).any fun jn =>
                          match t.nodes.getD jn .top with
                          | .atom (.nom _ true) => rLab.contains jn
                          | _ => false)) ||
                    rEdges.any (fun e' => (ix.superRoles.getD e'.role #[]).contains s &&
                      (e'.target == p.2 ||
                        (st.labelList.getD p.2 #[]).any fun jn =>
                          match t.nodes.getD jn .top with
                          | .atom (.nom _ true) => (st.labels.getD e'.target {}).contains jn
                          | _ => false)))))
            if !incOk then some s!"max {m} role={s}: incoming edge (canon={rCanon?})"
            else none
        | _ => none
      if let some w := why then
        if out.size < limit then out := out.push (v, j, w)
    for e in edges do
      if hasPosNomArr c st e.target && e.count > 1 && out.size < limit then
        out := out.push (v, e.target, s!"nominal target with count {e.count}")
  return out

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

/-- Untrusted backward-BFS witness for verifying `AutoExistClosed` over chain-affected
    antecedent existentials using exact nominal-collapsed graph steps. -/
structure ChainExistWitness where
  reachByRole : Std.HashMap Nat (Std.HashSet Nat)
  accStatesForFiller : Std.HashMap Nat (Array Nat)
  revStepMap : Array (Std.HashMap Nat (Array Nat))
  witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat)
  initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat)

def buildChainExistWitness (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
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

/-- Whether role `ρ` has no active loops and no active edges (in either direction) anywhere in `st`. -/
def noRoleAnywhere (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (ρ : Nat) : Bool :=
  parAllRangeC st.rep.size fun w =>
    !isActive st crit w ||
    (!(st.loops.getD w {}).contains ρ &&
     (st.out.getD w #[]).all fun e =>
       !(ix.superRoles.getD e.role #[]).contains ρ &&
       !(ix.superRoles.getD (ix.inverse.getD e.role e.role) #[]).contains ρ)

/-- Whether solved data edge lists `su` and `sv` share no value on data property `dp` at subject `0`. -/
def dataEdgesDisjoint (dp : IRI) (su sv : List DataEdge) : Bool :=
  su.all fun e =>
    e.1 != dp || e.2.1 != 0 ||
    !sv.any fun e' => e'.1 == dp && e'.2.1 == 0 && e'.2.2 == e.2.2

/-- Sub-checker 9: `keysClosed`. O(1) when `p.keys.isEmpty`. -/
def certKeys (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  if p.keys.isEmpty then true
  else
    let t := c.table
    let n := st.rep.size
    p.keys.all fun k =>
      let objAbsent := k.objProps.any fun r =>
        match t.lookupRole r with
        | some ρ => !affSet.contains ρ && noRoleAnywhere ix st crit ρ
        | none => false
      if objAbsent then true
      else
        let clsDual? := t.lookup k.cls.dual
        let nodeRuledOut (v : Nat) : Bool :=
          (match clsDual? with
           | some nd => (st.labels.getD v {}).contains nd
           | none => false) ||
          k.dataProps.any fun dp =>
            (nodeData t st v).isEmpty ||
            !(nodeDataSol c st v).any fun e => e.1 == dp && e.2.1 == 0
        let cands : Array Nat := Id.run do
          let mut arr : Array Nat := #[]
          for v in [0:n] do
            if isActive st crit v && !nodeRuledOut v then
              arr := arr.push v
          return arr
        let candSet := arrayContainsSetC cands
        allRange n (fun v => !isActive st crit v || candSet.contains v || nodeRuledOut v) &&
        cands.all fun u =>
          cands.all fun v =>
            u == v || k.dataProps.any fun dp =>
              dataEdgesDisjoint dp (nodeDataSol c st u) (nodeDataSol c st v)

end Sabrina.OWL2.SatGraph.Verification
