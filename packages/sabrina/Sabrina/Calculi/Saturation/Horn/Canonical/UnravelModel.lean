import Sabrina.Calculi.Saturation.Horn.Canonical.Checker

/-! # Kernel-Verified Infinite Unravelled Canonical Model for Horn-$\mathcal{SHIQ}$

Constructs and verifies an **infinite tree-unravelled canonical model** directly
from a saturated `CBCert`, without copying nodes or materializing transitive
role closures:

1. **Infinite domain (`UnravelNode g`)**:
   Paths starting from any live context `h < g.numNodes`, following outgoing
   role-bundles `(rs, k)` of `g` while **reusing the parent** whenever an
   outgoing bundle shares a functional superrole with the converse of the
   incoming parent bundle (eliminating functional/inverse-functional conflicts
   without finite-model unravelling blowup).
2. **Propositional RBox closure (`RBoxClosure o (baseEdge g)`)**:
   All RBox axioms (`SubObjectPropertyOf`, `EquivalentObjectProperties`,
   `InverseObjectProperties`, `SymmetricObjectProperty`,
   `TransitiveObjectProperty`, `SubObjectPropertyChain`,
   `ReflexiveObjectProperty`) hold by construction in `Prop` with **zero
   runtime transitive-edge materialization**.
3. **Finite $O(|G| + |O|)$ kernel-verified checker (`checkUnravelModel`)**:
   - Verifies a sound and complete 1-step role hierarchy `RBoxInfo` against `o`.
   - Verifies `FunctionalObjectProperty` and `InverseFunctionalObjectProperty`
     on the entire infinite tree via an $O(|G|)$ local bundle degree check.
   - Verifies all Horn-$\mathcal{SHIQ}$ TBox axioms via sound `mustHold` /
     `mayHold` abstract evaluation with backward reachability verification for
     transitive roles.

Zero `sorry`, zero `admit`, strictly `[propext, Classical.choice, Quot.sound]`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.ParallelEL

local instance : Inhabited ObjectProperty := ⟨.named ""⟩

local instance : Hashable ObjectProperty where
  hash
    | .named p => mixHash 1 (hash p)
    | .inverse p => mixHash 2 (hash p)

/-! ### 1. Propositional RBox Closure (`RBoxClosure`) -/

/-- Exact propositional RBox closure of a base object-property relation `base` under `o`.
    Every RBox axiom of `o` holds by construction without materializing edges at runtime. -/
inductive RBoxClosure (o : Ontology) {α : Type} (base : ObjectProperty → α → α → Prop) :
    ObjectProperty → α → α → Prop where
  | base {r x y} : base r x y → RBoxClosure o base r x y
  | conv {r x y} : RBoxClosure o base r x y → RBoxClosure o base r.converse y x
  | top {x y} : RBoxClosure o base (.named topObjectProperty) x y
  | sub {r s x y} : Axiom.subObjectProperty r s ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base s x y
  | equiv {rs r0 r x y} : Axiom.equivalentObjectProperties rs ∈ o →
      r0 ∈ rs → r ∈ rs → RBoxClosure o base r0 x y → RBoxClosure o base r x y
  | inv_lr {r s x y} : Axiom.inverseObjectProperties r s ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base s y x
  | inv_rl {r s x y} : Axiom.inverseObjectProperties r s ∈ o →
      RBoxClosure o base s x y → RBoxClosure o base r y x
  | symm {r x y} : Axiom.symmetricObjectProperty r ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base r y x
  | trans {r x y z} : Axiom.transitiveObjectProperty r ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base r y z → RBoxClosure o base r x z
  | chain1 {r s x y} : Axiom.subObjectPropertyChain [r] s ∈ o →
      RBoxClosure o base r x y → RBoxClosure o base s x y
  | chain0 {s x} : Axiom.subObjectPropertyChain [] s ∈ o →
      RBoxClosure o base s x x
  | refl {r x} : Axiom.reflexiveObjectProperty r ∈ o →
      RBoxClosure o base r x x

/-! ### 2. Verified 1-Step Role Hierarchy (`RBoxInfo`) -/

/-- Justification for a single-step role inclusion `r ⊑*_1 s` entailed by `o`. -/
inductive RStepJust where
  | refl
  | sub (axIdx : Nat) (conv : Bool)
  | equiv (axIdx : Nat) (conv : Bool)
  | inv (axIdx : Nat) (swap : Bool) (conv : Bool)
  | symm (axIdx : Nat) (conv : Bool)
  | chain1 (axIdx : Nat) (conv : Bool)
  | trans (i1 i2 : Nat)
  deriving DecidableEq, Repr, Inhabited

structure RStepFact where
  r : ObjectProperty
  s : ObjectProperty
  just : RStepJust
  deriving DecidableEq, Repr, Inhabited

/-- Precomputed 1-step role hierarchy & transitivity/simplicity tables for `o`. -/
structure RBoxInfo where
  steps : Array RStepFact
  sups : Std.HashMap ObjectProperty (Array ObjectProperty)
  subs : Std.HashMap ObjectProperty (Array ObjectProperty)
  transRoles : Std.HashSet ObjectProperty
  reflRoles : Std.HashSet ObjectProperty
  deriving Inhabited

def RBoxInfo.hasSup (rb : RBoxInfo) (r s : ObjectProperty) : Bool :=
  r == s || (rb.sups.getD r #[]).contains s

def checkRStepFact (axArr : Array Axiom) (steps : Array RStepFact) (idx : Nat) : Bool :=
  match steps[idx]? with
  | none => false
  | some rf =>
    match rf.just with
    | .refl => rf.r == rf.s
    | .sub axIdx conv =>
      match axArr[axIdx]? with
      | some (.subObjectProperty a b) =>
        if conv then a.converse == rf.r && b.converse == rf.s
        else a == rf.r && b == rf.s
      | _ => false
    | .equiv axIdx conv =>
      match axArr[axIdx]? with
      | some (.equivalentObjectProperties rs) =>
        if conv then rs.contains rf.r.converse && rs.contains rf.s.converse
        else rs.contains rf.r && rs.contains rf.s
      | _ => false
    | .inv axIdx swap conv =>
      match axArr[axIdx]? with
      | some (.inverseObjectProperties a b) =>
        let (x, y) := if swap then (b, a.converse) else (a, b.converse)
        if conv then x.converse == rf.r && y.converse == rf.s
        else x == rf.r && y == rf.s
      | _ => false
    | .symm axIdx conv =>
      match axArr[axIdx]? with
      | some (.symmetricObjectProperty a) =>
        if conv then a.converse == rf.r && a == rf.s
        else a == rf.r && a.converse == rf.s
      | _ => false
    | .chain1 axIdx conv =>
      match axArr[axIdx]? with
      | some (.subObjectPropertyChain [a] b) =>
        if conv then a.converse == rf.r && b.converse == rf.s
        else a == rf.r && b == rf.s
      | _ => false
    | .trans i1 i2 =>
      i1 < idx && i2 < idx &&
      match steps[i1]?, steps[i2]? with
      | some f1, some f2 => f1.r == rf.r && f1.s == f2.r && f2.s == rf.s
      | _, _ => false

/-- Check `RBoxInfo` is:
    1. Sound (`steps` verified, every `s ∈ sups[r]` appears in `steps`),
    2. Complete for 1-step RBox axioms of `o` (transitive, converse-closed, covers `o`),
    3. Consistent with `subs` (`hasSup r s → r ∈ subs[s]` whenever `r ≠ s`),
    4. Sound/complete for `transRoles` (every `TransitiveObjectProperty t` in `o` has `t, t⁻ ∈ transRoles`),
    5. Free of non-unary chains (`|rs| ≥ 2`) and `bottomObjectProperty` RBox conclusions. -/
def checkRBoxInfo (o : Ontology) (rb : RBoxInfo) : Bool :=
  let axArr := o.toArray
  let stepsOk := allRangeSeq (checkRStepFact axArr rb.steps) 0 rb.steps.size
  let stepSet : Std.HashSet (ObjectProperty × ObjectProperty) :=
    rb.steps.foldl (fun acc f => acc.insert (f.r, f.s)) {}
  let supsSound := rb.sups.toList.all fun (r, ss) =>
    ss.all fun s => r == s || stepSet.contains (r, s)
  let supsTrans := rb.sups.toList.all fun (r, ss) =>
    ss.all fun s =>
      rb.hasSup r.converse s.converse &&
      (rb.sups.getD s #[]).all (fun t => rb.hasSup r t) &&
      (r == s || (rb.subs.getD s #[]).contains r)
  let axsOk := axArr.all fun ax =>
    match ax with
    | .subObjectProperty r s =>
      Profile.objPropIRI s != bottomObjectProperty &&
      rb.hasSup r s && rb.hasSup r.converse s.converse
    | .equivalentObjectProperties rs =>
      rs.all fun r =>
        Profile.objPropIRI r != bottomObjectProperty &&
        rs.all fun s => rb.hasSup r s && rb.hasSup r.converse s.converse
    | .inverseObjectProperties r s =>
      Profile.objPropIRI r != bottomObjectProperty &&
      Profile.objPropIRI s != bottomObjectProperty &&
      rb.hasSup r s.converse && rb.hasSup r.converse s &&
      rb.hasSup s r.converse && rb.hasSup s.converse r
    | .symmetricObjectProperty r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      rb.hasSup r r.converse && rb.hasSup r.converse r
    | .transitiveObjectProperty r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      rb.transRoles.contains r && rb.transRoles.contains r.converse
    | .subObjectPropertyChain rs s =>
      Profile.objPropIRI s != bottomObjectProperty &&
      match rs with
      | [] => rb.reflRoles.contains s && rb.reflRoles.contains s.converse
      | [r] => rb.hasSup r s && rb.hasSup r.converse s.converse
      | _ => false
    | .reflexiveObjectProperty r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      rb.reflRoles.contains r && rb.reflRoles.contains r.converse
    | _ => true
  stepsOk && supsSound && supsTrans && axsOk

/-- Simple role predicate in `o`: no transitive, reflexive, or 0-ary chain subrole,
    and neither `topObjectProperty` nor `bottomObjectProperty` (nor `top` as a subrole).
    Runs in $O(|\text{subs}(f)|)$ without scanning `o`. -/
def isSimpleRole (rb : RBoxInfo) (f : ObjectProperty) : Bool :=
  Profile.objPropIRI f != topObjectProperty &&
  Profile.objPropIRI f != bottomObjectProperty &&
  !rb.hasSup (.named topObjectProperty) f &&
  !rb.hasSup (.inverse topObjectProperty) f &&
  ((rb.subs.getD f #[]).push f).all fun r0 =>
    !rb.transRoles.contains r0 && !rb.reflRoles.contains r0

/-! ### 3. UnravelGraph & Infinite Tree Domain (`UnravelNode`) -/

/-- Finite context graph whose infinite tree unravelling is a Horn-$\mathcal{SHIQ}$ model. -/
structure UnravelGraph where
  numNodes : Nat
  nodeClasses : Array (Std.HashSet IRI)
  clsNodes : Std.HashMap IRI (Array Nat)
  bundles : Array (Array (Array ObjectProperty × Nat))
  selfLoops : Array (Array ObjectProperty)
  funcRoles : Array ObjectProperty
  funcRoleSet : Std.HashSet ObjectProperty
  rb : RBoxInfo
  /-- Precomputed projected 1-step symmetric adjacency: `k ∈ projOut[h][r]` and `h ∈ projIn[k][r]`. -/
  projOut : Array (Std.HashMap ObjectProperty (Array Nat))
  projIn : Array (Std.HashMap ObjectProperty (Array Nat))
  /-- Precomputed incoming bundles per node `h` whose converse hits some `f ∈ funcRoleSet`. -/
  inBundles : Array (Array (Nat × Array ObjectProperty))
  deriving Inhabited

def UnravelGraph.hasCls (g : UnravelGraph) (c : IRI) (x : Nat) : Bool :=
  if c == thing then true
  else if c == nothing then false
  else (g.nodeClasses.getD x {}).contains c

/-- Whether a bundle `rs` has any role with a functional superrole in `g.funcRoleSet`. -/
def bundleHitsAnyFunc (g : UnravelGraph) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => ((g.rb.sups.getD r #[]).push r).any fun f => g.funcRoleSet.contains f

/-- Whether a bundle `rs` has any role whose converse has a functional superrole in `g.funcRoleSet`. -/
def bundleHitsAnyInvFunc (g : UnravelGraph) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => ((g.rb.sups.getD r.converse #[]).push r.converse).any fun f => g.funcRoleSet.contains f

/-- Whether a child reached via `parentRs` reuses its parent for outgoing bundle `childRs`
    instead of spawning a fresh child (shared functional superrole `f ∈ funcRoleSet`).
    Runs in $O(|\text{parentRs}| \cdot |\text{sups}| \cdot |\text{childRs}|)$ instead of scanning all `funcRoles`. -/
def UnravelGraph.reusesParent (g : UnravelGraph) (parentRs childRs : Array ObjectProperty) : Bool :=
  parentRs.any fun r1 =>
    ((g.rb.sups.getD r1.converse #[]).push r1.converse).any fun f =>
      g.funcRoleSet.contains f && childRs.any (fun r2 => g.rb.hasSup r2 f)

/-- Raw tree path in `UnravelGraph`. -/
inductive RawUnravelNode (N : Nat) : Type where
  | root (h : Fin N) : RawUnravelNode N
  | child (parent : RawUnravelNode N) (pRs : Array ObjectProperty) (bIdx : Nat) (h : Fin N) : RawUnravelNode N

def RawUnravelNode.tip {N : Nat} : RawUnravelNode N → Fin N
  | .root h => h
  | .child _ _ _ h => h

/-- Validity of a tree path in `UnravelGraph g`: every step follows a bundle of `g`
    and never spawns a fresh child when functional parent-reuse applies. -/
def RawUnravelNode.Valid (g : UnravelGraph) : RawUnravelNode g.numNodes → Prop
  | .root _ => True
  | .child parent pRs bIdx h =>
    parent.Valid g ∧
    (g.bundles.getD parent.tip.val #[])[bIdx]? = some (pRs, h.val) ∧
    match parent with
    | .root _ => True
    | .child _ gpRs _ _ => g.reusesParent gpRs pRs = false

/-- Infinite unravelled tree domain for `g`. -/
abbrev UnravelNode (g : UnravelGraph) : Type :=
  { x : RawUnravelNode g.numNodes // x.Valid g }

def UnravelNode.tip {g : UnravelGraph} (x : UnravelNode g) : Fin g.numNodes :=
  x.val.tip

def UnravelNode.mkRoot {g : UnravelGraph} (h : Fin g.numNodes) : UnravelNode g :=
  ⟨.root h, trivial⟩

/-- Base single-step edge relation on the infinite unravelled tree `UnravelNode g`. -/
def UnravelGraph.baseEdge (g : UnravelGraph) (r : ObjectProperty) (x y : UnravelNode g) : Prop :=
  -- (1) Parent -> Child
  (∃ pRs bIdx h, y.val = .child x.val pRs bIdx h ∧ r ∈ pRs.toList) ∨
  -- (2) Child -> Parent functional reuse
  (∃ pRs bIdx h, x.val = .child y.val pRs bIdx h ∧
    ∃ rs k, (rs, k) ∈ (g.bundles.getD h.val #[]).toList ∧
      g.reusesParent pRs rs = true ∧ r ∈ rs.toList) ∨
  -- (3) Self-loop
  (x = y ∧ r ∈ (g.selfLoops.getD x.tip.val #[]).toList)

/-- Finite projected base edge relation on context IDs `Fin g.numNodes`. -/
def UnravelGraph.projBase (g : UnravelGraph) (r : ObjectProperty) (u v : Fin g.numNodes) : Prop :=
  (∃ rs, (rs, v.val) ∈ (g.bundles.getD u.val #[]).toList ∧ r ∈ rs.toList) ∨
  (∃ pRs, (pRs, u.val) ∈ (g.bundles.getD v.val #[]).toList ∧
    ∃ rs k, (rs, k) ∈ (g.bundles.getD u.val #[]).toList ∧
      g.reusesParent pRs rs = true ∧ r ∈ rs.toList) ∨
  (u = v ∧ r ∈ (g.selfLoops.getD u.val #[]).toList)

/-- Infinite `Interpretation dm` induced by `UnravelGraph g` under ontology `o`. -/
def UnravelGraph.toInterpretation (o : Ontology) (g : UnravelGraph) (dm : DatatypeMap)
    (hne : 0 < g.numNodes) : Interpretation dm where
  Object := UnravelNode g
  objectNonempty := ⟨UnravelNode.mkRoot ⟨0, hne⟩⟩
  Data := Option dm.Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := fun h => Option.some.inj h
  classes c x := g.hasCls c x.tip.val = true
  objectProperties p x y :=
    if p = topObjectProperty then True
    else if p = bottomObjectProperty then False
    else RBoxClosure o g.baseEdge (.named p) x y
  dataProperties p _ _ := p = topDataProperty
  individuals _ := UnravelNode.mkRoot ⟨0, hne⟩
  datatypes r y :=
    if r = literalDatatype then True
    else match y with
      | some v => dm.valueSpace r v
      | none => False
  literalValue l := dm.lexicalValue l
  lexicalAgreement _ _ h := h
  named _ := True
  namedIndividual _ := trivial
  thingExt _ := by simp [UnravelGraph.hasCls]
  nothingExt _ := by simp [UnravelGraph.hasCls, thing, nothing]
  topObjectExt _ _ := by simp
  bottomObjectExt _ _ := by simp [topObjectProperty, bottomObjectProperty]
  topDataExt _ _ := rfl
  bottomDataExt _ _ h := by simp [topDataProperty, bottomDataProperty] at h
  literalDatatypeExt _ := by simp
  datatypeAgreement r hr y := by
    have hne' : r ≠ literalDatatype := fun he => dm.literal_not_builtin (he ▸ hr)
    simp only [hne', ↓reduceIte]
    cases y with
    | none => simp
    | some v =>
      constructor
      · intro hv; exact ⟨v, hv, rfl⟩
      · rintro ⟨v', hv', heq⟩; cases Option.some.inj heq; exact hv'

/-! ### 4. Graph Consistency Checker (`checkUnravelConsistent`) -/

/-- Check structural consistency of `UnravelGraph g` and its inverted indices (`clsNodes`,
    `inBundles`, `projOut`, `projIn`) in parallel $O(|G| + |E|)$. -/
def checkUnravelConsistent (o : Ontology) (g : UnravelGraph) (numWorkers : Nat := 8) : Bool :=
  0 < g.numNodes &&
  g.nodeClasses.size == g.numNodes &&
  g.bundles.size == g.numNodes &&
  g.selfLoops.size == g.numNodes &&
  g.projOut.size == g.numNodes &&
  g.projIn.size == g.numNodes &&
  g.inBundles.size == g.numNodes &&
  checkRBoxInfo o g.rb &&
  allRangePar g.numNodes (fun h =>
    -- (1) Every class in `nodeClasses[h]` is indexed in `clsNodes`
    let clsOk := (g.nodeClasses.getD h {}).toList.all fun c =>
      c == thing || c == nothing || binSearchContains (g.clsNodes.getD c #[]) h
    -- (2) Every bundle `(rs, k)` of `h` has `k < numNodes`, no `bottomObjectProperty`,
    --     is indexed in `inBundles[k]` when `bundleHitsAnyInvFunc`, and is indexed in `projOut`/`projIn`
    let bndOk := (g.bundles.getD h #[]).all fun (rs, k) =>
      k < g.numNodes &&
      (!bundleHitsAnyInvFunc g rs || (g.inBundles.getD k #[]).contains (h, rs)) &&
      rs.all fun r =>
        Profile.objPropIRI r != bottomObjectProperty &&
        binSearchContains ((g.projOut.getD h {}).getD r #[]) k &&
        binSearchContains ((g.projIn.getD k {}).getD r #[]) h &&
        binSearchContains ((g.projOut.getD k {}).getD r.converse #[]) h &&
        binSearchContains ((g.projIn.getD h {}).getD r.converse #[]) k
    -- (3) Every functional reuse `(p, pRs) ∈ inBundles[h]` + `(rs, _) ∈ bundles[h]` is indexed
    let reuseOk := (g.bundles.getD h #[]).all fun (rs, _) =>
      !bundleHitsAnyFunc g rs ||
      (g.inBundles.getD h #[]).all fun (p, pRs) =>
        !g.reusesParent pRs rs ||
        rs.all fun r =>
          binSearchContains ((g.projOut.getD h {}).getD r #[]) p &&
          binSearchContains ((g.projIn.getD p {}).getD r #[]) h &&
          binSearchContains ((g.projOut.getD p {}).getD r.converse #[]) h &&
          binSearchContains ((g.projIn.getD h {}).getD r.converse #[]) p
    -- (4) Every self-loop `r ∈ selfLoops[h]` is non-bottom and indexed in `projOut`/`projIn`
    let selfOk := (g.selfLoops.getD h #[]).all fun r =>
      Profile.objPropIRI r != bottomObjectProperty &&
      binSearchContains ((g.projOut.getD h {}).getD r #[]) h &&
      binSearchContains ((g.projIn.getD h {}).getD r #[]) h &&
      binSearchContains ((g.projOut.getD h {}).getD r.converse #[]) h &&
      binSearchContains ((g.projIn.getD h {}).getD r.converse #[]) h
    clsOk && bndOk && reuseOk && selfOk) numWorkers

/-! ### 5. Infinite-Tree Functionality Checker (`checkFuncOnGraph`) -/

def bundleHitsFunc (rb : RBoxInfo) (f : ObjectProperty) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => rb.hasSup r f

def bundleHitsInvFunc (rb : RBoxInfo) (f : ObjectProperty) (rs : Array ObjectProperty) : Bool :=
  rs.any fun r => rb.hasSup r.converse f

/-- Whether child `k` reached via `pRs` could reuse its parent along a role whose converse hits `f`. -/
def childCanReuseInvFunc (g : UnravelGraph) (f : ObjectProperty) (fSubs : Array ObjectProperty)
    (pRs : Array ObjectProperty) (k : Nat) : Bool :=
  bundleHitsAnyInvFunc g pRs &&
  fSubs.any (fun r0 => !((g.projOut.getD k {}).getD r0.converse #[]).isEmpty) &&
  (g.bundles.getD k #[]).any fun (crs, _) =>
    g.reusesParent pRs crs && bundleHitsInvFunc g.rb f crs

/-- Whether a bundle `(rs, k)` of `h` can yield an `f`-edge from `x` (tip `h`) to its child `y`. -/
def bundleYieldsChildFunc (g : UnravelGraph) (f : ObjectProperty) (fSubs : Array ObjectProperty)
    (b : Array ObjectProperty × Nat) : Bool :=
  bundleHitsFunc g.rb f b.1 || childCanReuseInvFunc g f fSubs b.1 b.2

/-- Check `FunctionalObjectProperty f` on the entire infinite tree `UnravelNode g`.
    Skips all nodes `h` with no projected `f`-edge in $O(|\text{subs}(f)|)$. -/
def checkFuncOnGraph (g : UnravelGraph) (f : ObjectProperty) : Bool :=
  g.funcRoleSet.contains f &&
  isSimpleRole g.rb f &&
  let fSubs := (g.rb.subs.getD f #[]).push f
  allRangeSeq (fun h =>
    if !fSubs.any (fun r0 => !((g.projOut.getD h {}).getD r0 #[]).isEmpty) then true
    else
      ((g.selfLoops.getD h #[]).all fun r =>
        !g.rb.hasSup r f && !g.rb.hasSup r.converse f) &&
      ((g.bundles.getD h #[]).foldl (fun cnt b => if bundleYieldsChildFunc g f fSubs b then cnt + 1 else cnt) 0 ≤ 1) &&
      ((g.inBundles.getD h #[]).all fun (_, pRs) =>
        !(bundleHitsInvFunc g.rb f pRs ||
          (g.bundles.getD h #[]).any fun (crs, _) => g.reusesParent pRs crs && bundleHitsFunc g.rb f crs) ||
        (g.bundles.getD h #[]).all fun b =>
          g.reusesParent pRs b.1 || !bundleYieldsChildFunc g f fSubs b)) 0 g.numNodes

/-! ### 6. Verified Backward Reachability & `mustHold` / `mayHold` Abstract Evaluator -/

/-- Fast 1-set backward reachability for transitive roles `r ∈ g.rb.transRoles`
    (exact over `RBoxClosure o g.projBase`, avoiding per-subrole HashSet duplication). -/
def computeBackwardReachTrans (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) : Std.HashSet Nat := Id.run do
  let relRoles := (g.rb.subs.getD r #[]).push r
  let mut relSet : Std.HashSet ObjectProperty := {}
  for s in relRoles do relSet := relSet.insert s
  let mut reach : Std.HashSet Nat := {}
  let mut queue : Array Nat := #[]
  if relRoles.any (fun s => g.rb.reflRoles.contains s) then
    for k in targets do
      if !reach.contains k then
        reach := reach.insert k
        queue := queue.push k
  for k in targets do
    let kIn := g.projIn.getD k {}
    if kIn.size ≤ relRoles.size then
      for (s, hs) in kIn.toList do
        if relSet.contains s then
          for h in hs do
            if !reach.contains h then
              reach := reach.insert h
              queue := queue.push h
    else
      for s in relRoles do
        for h in kIn.getD s #[] do
          if !reach.contains h then
            reach := reach.insert h
            queue := queue.push h
  let mut head : Nat := 0
  while head < queue.size do
    let k := queue[head]!
    head := head + 1
    let kIn := g.projIn.getD k {}
    if kIn.size ≤ relRoles.size then
      for (s, hs) in kIn.toList do
        if relSet.contains s then
          for h in hs do
            if !reach.contains h then
              reach := reach.insert h
              queue := queue.push h
    else
      for s in relRoles do
        for h in kIn.getD s #[] do
          if !reach.contains h then
            reach := reach.insert h
            queue := queue.push h
  return reach

/-- Fast 1-set backward reachability closure checker for transitive `r` (adaptive `kIn.size ≤ relRoles.size`). -/
def checkReachClosedTrans (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) (reach : Std.HashSet Nat) : Bool :=
  let relRoles := (g.rb.subs.getD r #[]).push r
  let relSet : Std.HashSet ObjectProperty := relRoles.foldl (fun s x => s.insert x) {}
  let checkNode (k : Nat) : Bool :=
    let kIn := g.projIn.getD k {}
    if kIn.size ≤ relRoles.size then
      kIn.toList.all fun (s, hs) =>
        !relSet.contains s || hs.all fun h => reach.contains h
    else
      relRoles.all fun s =>
        (kIn.getD s #[]).all fun h => reach.contains h
  let baseOk := targets.all checkNode
  let stepOk := reach.toList.all checkNode
  let reflOk :=
    !(relRoles.any fun s0 => g.rb.reflRoles.contains s0) ||
    targets.all fun k => reach.contains k
  !g.rb.hasSup (.named topObjectProperty) r &&
  !g.rb.hasSup (.inverse topObjectProperty) r &&
  baseOk && stepOk && reflOk

/-- Compute backward reachability sets `reach[s]` for all roles `s` feeding `r` from `targets`,
    returning a map `s ↦ HashSet Nat` whose closure is independently verified by `checkReachClosed`. -/
def computeBackwardReach (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) : Std.HashMap ObjectProperty (Std.HashSet Nat) := Id.run do
  -- Collect all roles `s` that can reach `r` via `hasSup`
  let mut relRoles : Array ObjectProperty := #[r]
  let mut relSet : Std.HashSet ObjectProperty := ({} : Std.HashSet ObjectProperty).insert r
  for s in g.rb.subs.getD r #[] do
    if !relSet.contains s then
      relSet := relSet.insert s
      relRoles := relRoles.push s
  -- Initialize from `targets` (plus reflexive roles if any)
  let mut reach : Std.HashMap ObjectProperty (Std.HashSet Nat) := {}
  let mut queue : Array (ObjectProperty × Nat) := #[]
  let mut inQ : Std.HashSet (ObjectProperty × Nat) := {}
  let pushPair := fun (s : ObjectProperty) (h : Nat)
      (reach : Std.HashMap ObjectProperty (Std.HashSet Nat))
      (queue : Array (ObjectProperty × Nat))
      (inQ : Std.HashSet (ObjectProperty × Nat)) =>
    if inQ.contains (s, h) then (reach, queue, inQ)
    else
      (reach.alter s (fun o => some ((o.getD {}).insert h)),
       queue.push (s, h),
       inQ.insert (s, h))
  -- Reflexive roles in `g.rb.reflRoles`
  for s in relRoles do
    if g.rb.reflRoles.contains s then
      for sr in (g.rb.sups.getD s #[]).push s do
        if relSet.contains sr then
          for k in targets do
            (reach, queue, inQ) := pushPair sr k reach queue inQ
  -- 1-step backward edges from `targets`
  for k in targets do
    let kIn := g.projIn.getD k {}
    for s in relRoles do
      for h in kIn.getD s #[] do
        for sr in (g.rb.sups.getD s #[]).push s do
          if relSet.contains sr then
            (reach, queue, inQ) := pushPair sr h reach queue inQ
  -- Transitive closure along `relRoles` that are in `g.rb.transRoles`
  let mut head : Nat := 0
  while head < queue.size do
    let (s, k) := queue[head]!
    head := head + 1
    if g.rb.transRoles.contains s then
      let kIn := g.projIn.getD k {}
      for s0 in (g.rb.subs.getD s #[]).push s do
        for h in kIn.getD s0 #[] do
          for sr in (g.rb.sups.getD s #[]).push s do
            if relSet.contains sr then
              (reach, queue, inQ) := pushPair sr h reach queue inQ
  return reach

/-- Check that `reach` is a sound backward reachability over-approximation for `(r, targets)`
    under `RBoxClosure o g.projBase`:
    1. Every `k ∈ targets` propagates backward along 1-step `projIn[k]` for every `s ⊑*_1 r`.
    2. For every transitive `t ∈ transRoles` with `t ⊑*_1 r`, every `k ∈ reach[t]` propagates
       backward along `projIn[k]` for every `s0 ⊑*_1 t` into `reach[t]`.
    3. Monotonicity: for every `s1 ⊑*_1 s2 ⊑*_1 r`, `reach[s1] ⊆ reach[s2]`.
    4. Reflexive/empty-chain roles in `g.rb.reflRoles` feeding `r` contain `targets`. -/
def checkReachClosed (g : UnravelGraph) (r : ObjectProperty)
    (targets : Array Nat) (reach : Std.HashMap ObjectProperty (Std.HashSet Nat)) : Bool :=
  let relRoles := (g.rb.subs.getD r #[]).push r
  let hasIn (s : ObjectProperty) (h : Nat) : Bool := (reach.getD s {}).contains h
  -- (1) Base 1-step backward from `targets`
  let baseOk := targets.all fun k =>
    let kIn := g.projIn.getD k {}
    relRoles.all fun s =>
      (kIn.getD s #[]).all fun h => hasIn s h
  -- (2) Transitive step backward from `reach[t]` for every transitive `t ⊑*_1 r`
  let transOk := relRoles.all fun t =>
    if !g.rb.transRoles.contains t then true
    else
      (reach.getD t {}).toList.all fun k =>
        let kIn := g.projIn.getD k {}
        ((g.rb.subs.getD t #[]).push t).all fun s0 =>
          (kIn.getD s0 #[]).all fun h => hasIn t h
  -- (3) Role-subsumption monotonicity within `relRoles`
  let monoOk := relRoles.all fun s1 =>
    let r1 := (reach.getD s1 {}).toList
    ((g.rb.sups.getD s1 #[]).push s1).all fun s2 =>
      !g.rb.hasSup s2 r || r1.all fun h => hasIn s2 h
  -- (4) Reflexive / 0-ary chain roles feeding `r`
  let reflOk := relRoles.all fun s0 =>
    !g.rb.reflRoles.contains s0 || targets.all fun k => hasIn s0 k
  !g.rb.hasSup (.named topObjectProperty) r &&
  !g.rb.hasSup (.inverse topObjectProperty) r &&
  baseOk && transOk && monoOk && reflOk

/-! ### 7. Sound `mayHoldSet` / `mustHold` Abstract Evaluator & Axiom Checker -/

/-- Intersect two node arrays using a `HashSet` in $O(|xa| + |xb|)$. -/
def intersectNodeArrays (xa xb : Array Nat) : Array Nat :=
  let (small, big) := if xa.size ≤ xb.size then (xa, xb) else (xb, xa)
  let bigSet : Std.HashSet Nat := big.foldl (fun s x => s.insert x) {}
  small.filter fun x => bigSet.contains x

/-- Collect 1-step predecessors of `targets` along all 1-step subroles of `r` in `projIn`. -/
def simplePredecessors (g : UnravelGraph) (r : ObjectProperty) (targets : Array Nat) :
    Array Nat :=
  let subs := (g.rb.subs.getD r #[]).push r
  let acc : Std.HashSet Nat :=
    targets.foldl (fun s k =>
      let kIn := g.projIn.getD k {}
      subs.foldl (fun s r0 =>
        (kIn.getD r0 #[]).foldl (fun s h => s.insert h) s) s) {}
  acc.toList.toArray

/-- Sound over-approximation of `{h < g.numNodes | ∃ x, x.tip = h ∧ classHolds I x e}`.
    `none` means "all nodes `0 .. g.numNodes - 1`". -/
def mayHoldSet (o : Ontology) (g : UnravelGraph) : ClassExpr → Option (Array Nat)
  | .named c =>
    if c == thing then none
    else if c == nothing then some #[]
    else some (g.clsNodes.getD c #[])
  | .intersection a b =>
    match mayHoldSet o g a, mayHoldSet o g b with
    | some xa, some xb => some (intersectNodeArrays xa xb)
    | some xa, none => some xa
    | none, some xb => some xb
    | none, none => none
  | .union a b =>
    match mayHoldSet o g a, mayHoldSet o g b with
    | some xa, some xb => some (xa ++ xb)
    | _, _ => none
  | .objectSome r f | .objectMin (_ + 1) r f | .objectExact (_ + 1) r f =>
    if Profile.objPropIRI r == bottomObjectProperty then some #[]
    else if Profile.objPropIRI r == topObjectProperty then
      match mayHoldSet o g f with
      | some ys => if ys.isEmpty then some #[] else none
      | none => none
    else
      match mayHoldSet o g f with
      | none => none
      | some targets =>
        if targets.isEmpty then some #[]
        else if isSimpleRole g.rb r then
          some (simplePredecessors g r targets)
        else if g.rb.transRoles.contains r then
          let reach := computeBackwardReachTrans g r targets
          if checkReachClosedTrans g r targets reach then
            some reach.toList.toArray
          else none
        else
          let reach := computeBackwardReach g r targets
          if checkReachClosed g r targets reach then
            some (reach.getD r {}).toList.toArray
          else none
  | _ => none

/-- Helper for `mustHold` on `∃r.f` / `≥1 r.f` / `=1 r.f`. -/
def mustHoldSome (_o : Ontology) (g : UnravelGraph) (h : Nat)
    (r : ObjectProperty) (fOk : Nat → Bool) : Bool :=
  if Profile.objPropIRI r == bottomObjectProperty then false
  else if Profile.objPropIRI r == topObjectProperty then
    0 < g.numNodes && fOk 0
  else
    ((g.selfLoops.getD h #[]).any (fun r0 => g.rb.hasSup r0 r) && fOk h) ||
    (g.bundles.getD h #[]).any fun (rs, k) =>
      rs.any (fun r0 => g.rb.hasSup r0 r) &&
      fOk k &&
      (!bundleHitsAnyFunc g rs ||
        (g.inBundles.getD h #[]).all fun (p, pRs) =>
          !g.reusesParent pRs rs || fOk p)

/-- Helper for `mustHold` on `∀r.f` / `≤0 r.f`. -/
def mustHoldAll (_o : Ontology) (g : UnravelGraph) (h : Nat)
    (r : ObjectProperty) (fOk : Nat → Bool) : Bool :=
  if Profile.objPropIRI r == bottomObjectProperty then true
  else if isSimpleRole g.rb r then
    ((g.rb.subs.getD r #[]).push r).all fun r0 =>
      ((g.projOut.getD h {}).getD r0 #[]).all fun k => fOk k
  else false

/-- Sound under-approximation: if `mustHold o g h e = true`, then `classHolds I x e`
    holds for EVERY infinite tree node `x : UnravelNode g` with `x.tip.val = h`. -/
def mustHold (o : Ontology) (g : UnravelGraph) (h : Nat) : ClassExpr → Bool
  | .named c => g.hasCls c h
  | .intersection a b => mustHold o g h a && mustHold o g h b
  | .union a b => mustHold o g h a || mustHold o g h b
  | .complement c =>
    match mayHoldSet o g c with
    | some xs => !xs.contains h
    | none => false
  | .objectSome r f => mustHoldSome o g h r (fun k => mustHold o g k f)
  | .objectMin 0 _ _ => true
  | .objectMin 1 r f => mustHoldSome o g h r (fun k => mustHold o g k f)
  | .objectAll r f => mustHoldAll o g h r (fun k => mustHold o g k f)
  | .objectMax 0 r f =>
    match mayHoldSet o g f with
    | some xs => mustHoldAll o g h r (fun k => !xs.contains k)
    | none => false
  | .objectMax 1 r _ => checkFuncOnGraph g r
  | .objectExact 1 r f => mustHoldSome o g h r (fun k => mustHold o g k f) && checkFuncOnGraph g r
  | .objectSelf r =>
    Profile.objPropIRI r == topObjectProperty ||
    (Profile.objPropIRI r != bottomObjectProperty &&
      (g.selfLoops.getD h #[]).any (fun r0 => g.rb.hasSup r0 r))
  | _ => false

/-- Check `a ⊑ b` on the infinite unravelled model `UnravelNode g`. -/
def checkUnravelSub (o : Ontology) (g : UnravelGraph) (a b : ClassExpr) : Bool :=
  match mayHoldSet o g a with
  | some xs => xs.all fun h => mustHold o g h b
  | none => allRangeSeq (fun h => mustHold o g h b) 0 g.numNodes

def checkUnravelDisjoint (o : Ontology) (g : UnravelGraph) : List ClassExpr → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b => checkUnravelSub o g (.intersection a b) (.named nothing)) &&
    checkUnravelDisjoint o g rest

/-- Check a single `Axiom` of `o` on `UnravelNode g`.
    All RBox axioms (`subObjectProperty`, `equivalentObjectProperties`, `inverseObjectProperties`,
    `symmetricObjectProperty`, `transitiveObjectProperty`, `subObjectPropertyChain`,
    `reflexiveObjectProperty`) hold automatically by `RBoxClosure` + `checkRBoxInfo`. -/
def checkUnravelAxiom (o : Ontology) (g : UnravelGraph) : Axiom → Bool
  | .subClassOf a b => checkUnravelSub o g a b
  | .equivalentClasses cs =>
    match cs with
    | [] | [_] => true
    | c0 :: rest => rest.all fun c => checkUnravelSub o g c0 c && checkUnravelSub o g c c0
  | .disjointClasses cs => checkUnravelDisjoint o g cs
  | .subObjectProperty _ _ => true
  | .equivalentObjectProperties _ => true
  | .inverseObjectProperties _ _ => true
  | .symmetricObjectProperty _ => true
  | .transitiveObjectProperty _ => true
  | .subObjectPropertyChain _ _ => true
  | .reflexiveObjectProperty _ => true
  | .functionalObjectProperty r => checkFuncOnGraph g r
  | .inverseFunctionalObjectProperty r => checkFuncOnGraph g r.converse
  | .objectPropertyDomain r dom =>
    let allNodes := Array.range g.numNodes
    if Profile.objPropIRI r == bottomObjectProperty then true
    else if Profile.objPropIRI r == topObjectProperty then
      allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
    else if isSimpleRole g.rb r then
      (simplePredecessors g r allNodes).all fun h => mustHold o g h dom
    else if g.rb.transRoles.contains r then
      let reach := computeBackwardReachTrans g r allNodes
      if checkReachClosedTrans g r allNodes reach then
        reach.toList.toArray.all fun h => mustHold o g h dom
      else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
    else
      let reach := computeBackwardReach g r allNodes
      if checkReachClosed g r allNodes reach then
        (reach.getD r {}).toList.toArray.all fun h => mustHold o g h dom
      else allRangeSeq (fun h => mustHold o g h dom) 0 g.numNodes
  | .objectPropertyRange r rng =>
    let allNodes := Array.range g.numNodes
    let rc := r.converse
    if Profile.objPropIRI rc == bottomObjectProperty then true
    else if Profile.objPropIRI rc == topObjectProperty then
      allRangeSeq (fun h => mustHold o g h rng) 0 g.numNodes
    else if isSimpleRole g.rb rc then
      (simplePredecessors g rc allNodes).all fun h => mustHold o g h rng
    else if g.rb.transRoles.contains rc then
      let reach := computeBackwardReachTrans g rc allNodes
      if checkReachClosedTrans g rc allNodes reach then
        reach.toList.toArray.all fun h => mustHold o g h rng
      else allRangeSeq (fun h => mustHold o g h rng) 0 g.numNodes
    else
      let reach := computeBackwardReach g rc allNodes
      if checkReachClosed g rc allNodes reach then
        (reach.getD rc {}).toList.toArray.all fun h => mustHold o g h rng
      else allRangeSeq (fun h => mustHold o g h rng) 0 g.numNodes
  | _ => false

/-- Parallel kernel-verified model checker for `o` on the infinite unravelled model `UnravelNode g`. -/
def checkUnravelModel (o : Ontology) (g : UnravelGraph) (numWorkers : Nat := 8) : Bool :=
  let axArr := o.toArray
  checkUnravelConsistent o g numWorkers &&
  allRangePar axArr.size (fun idx =>
    match axArr[idx]? with
    | some ax => checkUnravelAxiom o g ax
    | none => false) numWorkers

/-! ### 8. Untrusted `buildUnravelGraph` Constructor -/

private def dedupSortNatU (xs : Array Nat) : Array Nat := Id.run do
  if xs.size ≤ 1 then return xs
  let sorted := xs.mergeSort (· ≤ ·)
  let mut out : Array Nat := Array.mkEmpty sorted.size
  let mut prev : Nat := sorted[0]!
  out := out.push prev
  for i in [1:sorted.size] do
    let v := sorted[i]!
    if v != prev then
      out := out.push v
      prev := v
  return out

/-- Build verified-ready `RBoxInfo` from ontology `o` in $O(|R|^2)$. -/
def buildRBoxInfo (o : Ontology) : RBoxInfo := Id.run do
  let axArr := o.toArray
  let mut direct : Std.HashMap ObjectProperty (Array (ObjectProperty × RStepJust)) := {}
  let mut transRoles : Std.HashSet ObjectProperty := {}
  let mut reflRoles : Std.HashSet ObjectProperty := {}
  let mut allRoles : Std.HashSet ObjectProperty := {}
  let addDir := fun (a b : ObjectProperty) (j : RStepJust)
      (direct : Std.HashMap ObjectProperty (Array (ObjectProperty × RStepJust)))
      (allRoles : Std.HashSet ObjectProperty) =>
    let allRoles := (allRoles.insert a).insert b
    let direct := direct.alter a (fun o => some ((o.getD #[]).push (b, j)))
    (direct, allRoles)
  for axIdx in [0:axArr.size] do
    if let some ax := axArr[axIdx]? then
      match ax with
      | .subObjectProperty a b =>
        (direct, allRoles) := addDir a b (.sub axIdx false) direct allRoles
        (direct, allRoles) := addDir a.converse b.converse (.sub axIdx true) direct allRoles
      | .equivalentObjectProperties rs =>
        for a in rs do
          for b in rs do
            if a != b then
              (direct, allRoles) := addDir a b (.equiv axIdx false) direct allRoles
              (direct, allRoles) := addDir a.converse b.converse (.equiv axIdx true) direct allRoles
      | .inverseObjectProperties a b =>
        (direct, allRoles) := addDir a b.converse (.inv axIdx false false) direct allRoles
        (direct, allRoles) := addDir a.converse b (.inv axIdx false true) direct allRoles
        (direct, allRoles) := addDir b a.converse (.inv axIdx true false) direct allRoles
        (direct, allRoles) := addDir b.converse a (.inv axIdx true true) direct allRoles
      | .symmetricObjectProperty a =>
        (direct, allRoles) := addDir a a.converse (.symm axIdx false) direct allRoles
        (direct, allRoles) := addDir a.converse a (.symm axIdx true) direct allRoles
      | .transitiveObjectProperty a =>
        transRoles := (transRoles.insert a).insert a.converse
        allRoles := (allRoles.insert a).insert a.converse
      | .subObjectPropertyChain [] b =>
        reflRoles := (reflRoles.insert b).insert b.converse
        allRoles := (allRoles.insert b).insert b.converse
      | .subObjectPropertyChain [a] b =>
        (direct, allRoles) := addDir a b (.chain1 axIdx false) direct allRoles
        (direct, allRoles) := addDir a.converse b.converse (.chain1 axIdx true) direct allRoles
      | .reflexiveObjectProperty a =>
        reflRoles := (reflRoles.insert a).insert a.converse
        allRoles := (allRoles.insert a).insert a.converse
      | _ => pure ()

  let mut steps : Array RStepFact := #[]
  let mut stepIdx : Std.HashMap (ObjectProperty × ObjectProperty) Nat := {}
  let mut sups : Std.HashMap ObjectProperty (Array ObjectProperty) := {}
  let mut subs : Std.HashMap ObjectProperty (Array ObjectProperty) := {}

  for r in allRoles do
    let rIdx ← do
      match stepIdx[(r, r)]? with
      | some ri => pure ri
      | none =>
        let ri := steps.size
        steps := steps.push { r := r, s := r, just := .refl }
        stepIdx := stepIdx.insert (r, r) ri
        pure ri
    let mut visited : Std.HashSet ObjectProperty := ({} : Std.HashSet ObjectProperty).insert r
    let mut queue : Array (ObjectProperty × Nat) := #[(r, rIdx)]
    let mut head : Nat := 0
    let mut rSups : Array ObjectProperty := #[]
    while head < queue.size do
      let (cur, curIdx) := queue[head]!
      head := head + 1
      for (nxt, j) in direct.getD cur #[] do
        if !visited.contains nxt then
          visited := visited.insert nxt
          let newIdx ← do
            match stepIdx[(r, nxt)]? with
            | some existing => pure existing
            | none =>
              let dirIdx ← do
                match stepIdx[(cur, nxt)]? with
                | some di => pure di
                | none =>
                  let di := steps.size
                  steps := steps.push { r := cur, s := nxt, just := j }
                  stepIdx := stepIdx.insert (cur, nxt) di
                  pure di
              if cur == r then pure dirIdx
              else
                let ti := steps.size
                steps := steps.push { r := r, s := nxt, just := .trans curIdx dirIdx }
                stepIdx := stepIdx.insert (r, nxt) ti
                pure ti
          rSups := rSups.push nxt
          subs := subs.alter nxt (fun o => some ((o.getD #[]).push r))
          queue := queue.push (nxt, newIdx)
    if !rSups.isEmpty then
      sups := sups.insert r rSups

  return { steps := steps, sups := sups, subs := subs, transRoles := transRoles, reflRoles := reflRoles }

/-- Construct an `UnravelGraph` and singleton witness map from `(o, norm, cert)` in $O(|G| + |E|)$.
    Zero node copying, zero transitive edge materialization. -/
def buildUnravelGraph (o : Ontology) (norm : NormResult) (cert : CBCert) :
    UnravelGraph × Std.HashMap IRI Nat := Id.run do
  let nCtx := cert.contexts.size
  let mut ctxDerived : Array (Std.HashSet Nat) := Array.replicate nCtx {}
  for sf in cert.subFacts do
    if sf.h < nCtx then
      ctxDerived := ctxDerived.modify sf.h (·.insert sf.c)

  let mut oldToNew : Array (Option Nat) := Array.replicate nCtx none
  let mut newToOld : Array Nat := #[]
  for h in [0:nCtx] do
    if !(ctxDerived[h]!).contains 1 then
      let nid := newToOld.size
      oldToNew := oldToNew.set! h (some nid)
      newToOld := newToOld.push h

  let numNodes := newToOld.size
  let rb := buildRBoxInfo o
  if numNodes == 0 then
    return ({ numNodes := 0, nodeClasses := #[], clsNodes := {}, bundles := #[],
              selfLoops := #[], funcRoles := #[], funcRoleSet := {}, rb := rb,
              projOut := #[], projIn := #[], inBundles := #[] }, {})

  -- Collect all declared functional / inverse-functional / maxOne roles
  let mut funcRoles : Array ObjectProperty := #[]
  let mut funcSet : Std.HashSet ObjectProperty := {}
  let addFunc := fun (f : ObjectProperty)
      (funcRoles : Array ObjectProperty) (funcSet : Std.HashSet ObjectProperty) =>
    if funcSet.contains f then (funcRoles, funcSet)
    else (funcRoles.push f, funcSet.insert f)
  let rec collectMaxOne (e : ClassExpr) (acc : Array ObjectProperty × Std.HashSet ObjectProperty) :
      Array ObjectProperty × Std.HashSet ObjectProperty :=
    match e with
    | .objectMax 1 r c | .objectExact 1 r c =>
      collectMaxOne c (addFunc r acc.1 acc.2)
    | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      collectMaxOne c acc
    | .intersection a b | .union a b => collectMaxOne b (collectMaxOne a acc)
    | _ => acc
  for ax in o do
    match ax with
    | .functionalObjectProperty r => (funcRoles, funcSet) := addFunc r funcRoles funcSet
    | .inverseFunctionalObjectProperty r => (funcRoles, funcSet) := addFunc r.converse funcRoles funcSet
    | .subClassOf a b => (funcRoles, funcSet) := collectMaxOne b (collectMaxOne a (funcRoles, funcSet))
    | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      for c in cs do (funcRoles, funcSet) := collectMaxOne c (funcRoles, funcSet)
    | _ => pure ()

  -- Drop links superseded by a stronger live `allProp` or `siblingMerge` link
  let mut superseded : Array Bool := Array.replicate cert.linkFacts.size false
  for lf in cert.linkFacts do
    if lf.h < nCtx && lf.k < nCtx && (oldToNew[lf.h]!).isSome && (oldToNew[lf.k]!).isSome then
      match lf.just with
      | .allProp prevIdx _ =>
        if prevIdx < superseded.size then superseded := superseded.set! prevIdx true
      | .siblingMerge _ _ l1Idx _ _ l2Idx _ _ =>
        if l1Idx < superseded.size then superseded := superseded.set! l1Idx true
        if l2Idx < superseded.size && cert.linkFacts[l2Idx]!.r == lf.r then
          superseded := superseded.set! l2Idx true
      | _ => pure ()

  -- Group live non-superseded links by `(u, op)`
  let mut linksByUO : Std.HashMap (Nat × ObjectProperty) (Array Nat) := {}
  for lIdx in [0:cert.linkFacts.size] do
    if superseded[lIdx]! then continue
    let lf := cert.linkFacts[lIdx]!
    if lf.h < nCtx && lf.k < nCtx then
      if let (some u, some v) := (oldToNew[lf.h]!, oldToNew[lf.k]!) then
        match norm.table.roles[lf.r]? with
        | some [op] =>
          let iri := Profile.objPropIRI op
          if iri != topObjectProperty && iri != bottomObjectProperty then
            linksByUO := linksByUO.alter (u, op) (fun o => some ((o.getD #[]).push v))
        | _ => pure ()

  -- Precompute functional superroles for each `ObjectProperty` using `funcSet` in $O(|\text{sups}|)$
  let funcSupsOf := fun (op : ObjectProperty) =>
    ((rb.sups.getD op #[]).push op).filter fun f => funcSet.contains f
  let hitsAnyFuncLocal := fun (rs : Array ObjectProperty) =>
    rs.any fun r => ((rb.sups.getD r #[]).push r).any fun f => funcSet.contains f
  let hitsAnyInvFuncLocal := fun (rs : Array ObjectProperty) =>
    rs.any fun r => ((rb.sups.getD r.converse #[]).push r.converse).any fun f => funcSet.contains f

  let mut rawByU : Array (Array (ObjectProperty × Nat)) := Array.replicate numNodes #[]
  for ((u, op), vsRaw) in linksByUO.toList do
    let vs := dedupSortNatU vsRaw
    let chosenVs :=
      if vs.size > 1 && vs.size ≤ 256 then
        vs.filter fun v =>
          let kv := newToOld[v]!
          !(vs.any fun v' =>
            let kv' := newToOld[v']!
            v' != v &&
            (cert.contexts[kv]!.all fun e => (ctxDerived[kv']!).contains e) &&
            (!(cert.contexts[kv']!.all fun e => (ctxDerived[kv]!).contains e) || v < v'))
      else vs
    for v in chosenVs do
      rawByU := rawByU.modify u (·.push (op, v))

  -- Group outgoing links per node `u` into functional-conflict bundles `(rs, v)`
  let mut bundles : Array (Array (Array ObjectProperty × Nat)) := Array.replicate numNodes #[]
  let mut inBundles : Array (Array (Nat × Array ObjectProperty)) := Array.replicate numNodes #[]
  for u in [0:numNodes] do
    let rvs := rawByU[u]!
    let mut nonFunc : Array (Array ObjectProperty × Nat) := #[]
    let mut funcItems : Array (ObjectProperty × Nat × Array ObjectProperty) := #[]
    for (op, v) in rvs do
      let fs := funcSupsOf op
      if fs.isEmpty then
        nonFunc := nonFunc.push (#[op], v)
      else
        funcItems := funcItems.push (op, v, fs)
    let mut uBundles := nonFunc
    if !funcItems.isEmpty then
      let m := funcItems.size
      let mut used : Array Bool := Array.replicate m false
      for i in [0:m] do
        if used[i]! then continue
        used := used.set! i true
        let mut compIdxs : Array Nat := #[i]
        let mut compFuncs : Std.HashSet ObjectProperty := {}
        for f in funcItems[i]!.2.2 do compFuncs := compFuncs.insert f
        let mut grew := true
        while grew do
          grew := false
          for j in [0:m] do
            if !used[j]! then
              if funcItems[j]!.2.2.any (fun f => compFuncs.contains f) then
                used := used.set! j true
                compIdxs := compIdxs.push j
                for f in funcItems[j]!.2.2 do compFuncs := compFuncs.insert f
                grew := true
        let mut vBest := funcItems[i]!.2.1
        let mut bestSz := (ctxDerived[newToOld[vBest]!]!).size
        let mut roles : Array ObjectProperty := #[]
        for idx in compIdxs do
          let (op, v, _) := funcItems[idx]!
          if !roles.contains op then roles := roles.push op
          let sz := (ctxDerived[newToOld[v]!]!).size
          if sz > bestSz || (sz == bestSz && v > vBest) then
            vBest := v; bestSz := sz
        uBundles := uBundles.push (roles, vBest)
    bundles := bundles.set! u uBundles
    for (rs, v) in uBundles do
      if hitsAnyInvFuncLocal rs then
        inBundles := inBundles.modify v (·.push (u, rs))

  -- Populate `nodeClasses`, `clsNodes`, and singleton witnesses
  let mut nodeClasses : Array (Std.HashSet IRI) := Array.replicate numNodes {}
  let mut clsNodes : Std.HashMap IRI (Array Nat) := {}
  let mut witnessNode : Std.HashMap IRI Nat := {}
  for nid in [0:numNodes] do
    let h := newToOld[nid]!
    let mut clsSet : Std.HashSet IRI := {}
    for c in ctxDerived[h]! do
      if let some (.named iri) := norm.table.classes[c]? then
        if iri != thing && iri != nothing && !clsSet.contains iri then
          clsSet := clsSet.insert iri
          clsNodes := clsNodes.alter iri (fun o => some ((o.getD #[]).push nid))
    nodeClasses := nodeClasses.set! nid clsSet
    let ctx := cert.contexts[h]!
    if ctx.size == 1 then
      if let some (.named iri) := norm.table.classes[ctx[0]!]? then
        if iri != thing && iri != nothing then
          witnessNode := witnessNode.insert iri nid

  -- Self-loops from `ObjectHasSelf`
  let mut selfLoops : Array (Array ObjectProperty) := Array.replicate numNodes #[]
  for ax in o do
    let selfPairs : List (IRI × ObjectProperty) := match ax with
      | .subClassOf (.named c) (.objectSelf r) => [(c, r)]
      | .equivalentClasses [.named c, .objectSelf r]
      | .equivalentClasses [.objectSelf r, .named c] => [(c, r)]
      | _ => []
    for (c, r) in selfPairs do
      let iri := Profile.objPropIRI r
      if iri != topObjectProperty && iri != bottomObjectProperty then
        for u in clsNodes.getD c #[] do
          if !(selfLoops[u]!).contains r then
            selfLoops := selfLoops.modify u (·.push r)

  -- Build sorted `projOut` and `projIn` covering all bundles, functional reuses, and self-loops
  let mut projOutRaw : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  let mut projInRaw : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  let addProj := fun (r : ObjectProperty) (u v : Nat)
      (pOut pIn : Array (Std.HashMap ObjectProperty (Array Nat))) =>
    let pOut1 := pOut.modify u fun m => m.alter r (fun o => some ((o.getD #[]).push v))
    let pIn1 := pIn.modify v fun m => m.alter r (fun o => some ((o.getD #[]).push u))
    let rc := r.converse
    let pOut2 := pOut1.modify v fun m => m.alter rc (fun o => some ((o.getD #[]).push u))
    let pIn2 := pIn1.modify u fun m => m.alter rc (fun o => some ((o.getD #[]).push v))
    (pOut2, pIn2)

  let reusesParentLocal := fun (pRs cRs : Array ObjectProperty) =>
    pRs.any fun r1 =>
      ((rb.sups.getD r1.converse #[]).push r1.converse).any fun f =>
        funcSet.contains f && cRs.any (fun r2 => rb.hasSup r2 f)

  for u in [0:numNodes] do
    for (rs, v) in bundles[u]! do
      for r in rs do
        (projOutRaw, projInRaw) := addProj r u v projOutRaw projInRaw
    for (rs, _) in bundles[u]! do
      if hitsAnyFuncLocal rs then
        for (p, pRs) in inBundles[u]! do
          if reusesParentLocal pRs rs then
            for r in rs do
              (projOutRaw, projInRaw) := addProj r u p projOutRaw projInRaw
    for r in selfLoops[u]! do
      (projOutRaw, projInRaw) := addProj r u u projOutRaw projInRaw

  let mut projOut : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  let mut projIn : Array (Std.HashMap ObjectProperty (Array Nat)) := Array.replicate numNodes {}
  for u in [0:numNodes] do
    let mut om : Std.HashMap ObjectProperty (Array Nat) := {}
    for (r, vs) in (projOutRaw[u]!).toList do
      om := om.insert r (dedupSortNatU vs)
    projOut := projOut.set! u om
    let mut im : Std.HashMap ObjectProperty (Array Nat) := {}
    for (r, vs) in (projInRaw[u]!).toList do
      im := im.insert r (dedupSortNatU vs)
    projIn := projIn.set! u im

  return ({ numNodes := numNodes
            nodeClasses := nodeClasses
            clsNodes := clsNodes
            bundles := bundles
            selfLoops := selfLoops
            funcRoles := funcRoles
            funcRoleSet := funcSet
            rb := rb
            projOut := projOut
            projIn := projIn
            inBundles := inBundles },
          witnessNode)

end Sabrina.OWL2.HornCB
