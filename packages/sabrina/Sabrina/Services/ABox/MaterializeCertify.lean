import Sabrina.Services.ABox.SWRLMaterialize
import Proofs.Services.Explain.Justification

/-!
# Certified CEGAR materialization (reach or refute)

A materialization of an ontology with DL-safe rules that needs no exact concrete grounding.

* **Produce.** Every rule stays lazy. `cur = o ++ act`, where `act` holds wherever the rules do
  (`SWRL.probe_violated`). The rule-free pipeline materializes `cur`; every written axiom is then
  entailed by `o` with the rules.
* **Certify.** Each candidate of `SWRLCoreComplete` is either *reached*, by a checked chain of
  hierarchy facts of the input and the output (`reachSet_sound`), or *refuted*, by a verified model
  of `cur` in which the rules hold and the candidate fails (`refutes_not_entails`). An entailed
  candidate cannot be refuted, so it is reached: it follows from the hierarchy facts.
* **Sub-data-properties** that are not reached are decided by `SWRL.subDataRuleCheck`.
-/

namespace Sabrina.OWL2.MaterializeCertify

open Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.Materialize
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize (DatatypeDefs)
open Sabrina.OWL2.FunctionalSyntax (EntityDecl)

/-! ## 1. Reaching: chains of hierarchy facts -/

/-- A node of the hierarchy graph: a class, an individual, an object or a data property. -/
inductive Node where
  | cls (c : IRI)
  | ind (a : IRI)
  | obj (r : IRI)
  | dat (r : IRI)
  deriving DecidableEq, Hashable, Repr

/-- The named classes of a list, all of them when every member is named. -/
def namedClassesOf (cs : List ClassExpr) : List IRI :=
  cs.filterMap fun | .named c => some c | _ => none

def namedIndsOf (xs : List Individual) : List IRI :=
  xs.filterMap fun | .named a => some a | _ => none

def namedObjPropsOf (rs : List ObjectProperty) : List IRI :=
  rs.filterMap fun | .named r => some r | _ => none

/-- All ordered pairs of a list, mapped to nodes. -/
def allPairs (f : IRI → Node) (xs : List IRI) : List (Node × Node) :=
  xs.flatMap fun a => xs.map fun b => (f a, f b)

/-- The edges an axiom contributes: `u → v` means "what holds of `u` holds of `v`". -/
def edgesOf : Axiom → List (Node × Node)
  | .subClassOf (.named a) (.named b) => [(.cls a, .cls b)]
  | .equivalentClasses cs => allPairs .cls (namedClassesOf cs)
  | .classAssertion (.named c) (.named a) => [(.ind a, .cls c)]
  | .sameIndividuals xs => allPairs .ind (namedIndsOf xs)
  | .subObjectProperty (.named r) (.named s) => [(.obj r, .obj s)]
  | .equivalentObjectProperties rs => allPairs .obj (namedObjPropsOf rs)
  | .subDataProperty r s => [(.dat r, .dat s)]
  | .equivalentDataProperties rs => allPairs .dat rs
  | _ => []

variable {d : DatatypeMap}

/-- What a path from `u` to `v` means in an interpretation. -/
def Imp (i : Interpretation d) : Node → Node → Prop
  | .cls a, .cls b => ∀ x, classHolds i x (.named a) → classHolds i x (.named b)
  | .ind a, .ind b => i.individuals (.named a) = i.individuals (.named b)
  | .ind a, .cls c => classHolds i (i.individuals (.named a)) (.named c)
  | .obj r, .obj s => ∀ x y, objectHolds i (.named r) x y → objectHolds i (.named s) x y
  | .dat r, .dat s => ∀ x y, i.dataProperties r x y → i.dataProperties s x y
  | _, _ => False

/-- An edge that holds: every path into its source extends to its target. -/
def EdgeOK (i : Interpretation d) (u v : Node) : Prop := ∀ w, Imp i w u → Imp i w v

/-- The edges of a list of axioms, as a set, and their successor lists (untrusted). -/
structure Graph where
  edges : Std.HashSet (Node × Node)
  adj : Std.HashMap Node (List Node)
  size : Nat

def mkGraph (axs : List Axiom) : Graph :=
  let es := axs.flatMap edgesOf
  { edges := es.foldl (fun s e => s.insert e) {}
    adj := es.foldl (fun m (u, v) => m.alter u fun l => some (v :: l.getD [])) {}
    size := es.length }

/-- Depth-first search; a successor is followed only when the edge set contains it. -/
def reachLoop (g : Graph) : Nat → List Node → Std.HashSet Node → Std.HashSet Node
  | 0, _, vis => vis
  | _, [], vis => vis
  | n + 1, z :: st, vis =>
    let nexts := (g.adj.getD z []).filter fun y => g.edges.contains (z, y) && !vis.contains y
    reachLoop g n (nexts ++ st) (nexts.foldl (fun s y => s.insert y) vis)

/-- The nodes reachable from `u`. -/
def reachSet (g : Graph) (u : Node) : Std.HashSet Node :=
  reachLoop g (g.size + 1) [u] (({} : Std.HashSet Node).insert u)

/-! ## 2. The reach checks, one per candidate kind -/

/-- `a ⊑ b` is reached from `R = reachSet g (.cls a)`. -/
def subReached (R : Std.HashSet Node) (b : IRI) : Bool :=
  b == thing || R.contains (.cls b) || R.contains (.cls nothing)

/-- `c(a)` is reached from `R = reachSet g (.ind a)`. -/
def typeReached (R : Std.HashSet Node) (c : IRI) : Bool :=
  c == thing || R.contains (.cls c) || R.contains (.cls nothing)

/-- `a = b` is reached from `R = reachSet g (.ind a)`. -/
def sameReached (R : Std.HashSet Node) (b : IRI) : Bool := R.contains (.ind b)

/-- `r ⊑ s` is reached from `R = reachSet g (.obj r)`. -/
def objReached (R : Std.HashSet Node) (s : IRI) : Bool :=
  s == topObjectProperty || R.contains (.obj s) || R.contains (.obj bottomObjectProperty)

/-- `r ⊑ s` (data) is reached from `R = reachSet g (.dat r)`. -/
def datReached (R : Std.HashSet Node) (s : IRI) : Bool :=
  s == topDataProperty || R.contains (.dat s) || R.contains (.dat bottomDataProperty)

/-! ## 3. Refuting: verified models of the current ontology with the rules -/

/-- A verified model of `cur` in which the lazy rules hold. -/
def GoodModel (N : List IRI) (cur : Ontology) (lazy : List SWRLRule) (m : SROIQD.SROIQDModel) :
    Prop :=
  ∃ (defs : DatatypeDefs) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
    satisfies (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) cur ∧
    ∀ r ∈ lazy, satisfiesDLSafeRule stdBuiltinSem N
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) r

/-- The model's atoms, by world number. -/
def atomIdx (m : SROIQD.SROIQDModel) : Std.HashSet (String × Nat) :=
  m.graph.atoms.foldl (fun s (e : String × m.graph.World) => s.insert (e.1, e.2.val)) {}

/-- The model's edges, by world numbers. -/
def edgeIdx (m : SROIQD.SROIQDModel) : Std.HashSet (String × Nat × Nat) :=
  m.graph.edges.foldl
    (fun s (e : String × m.graph.World × m.graph.World) => s.insert (e.1, e.2.1.val, e.2.2.val)) {}

/-- The worlds of the named individuals; the first entry of a name wins, as in `List.lookup`. -/
def nomIdx (m : SROIQD.SROIQDModel) : Std.HashMap IRI Nat :=
  m.nominals.foldr (fun (e : IRI × m.graph.World) mp => mp.insert e.1 e.2.val) {}

/-- A pool entry: a model, its trusted indexes, and untrusted lookup maps. -/
structure PoolM where
  m : SROIQD.SROIQDModel
  atoms : Std.HashSet (String × Nat)
  edges : Std.HashSet (String × Nat × Nat)
  noms : Std.HashMap IRI Nat
  classWorlds : Std.HashMap String (Array Nat)
  propEdges : Std.HashMap String (Array (Nat × Nat))
  dataByProp : Std.HashMap String (List (m.graph.World × Datatypes.Value))

def mkPoolM (m : SROIQD.SROIQDModel) : PoolM where
  m := m
  atoms := atomIdx m
  edges := edgeIdx m
  noms := nomIdx m
  classWorlds := m.graph.atoms.foldl (fun mp (p, w) => mp.alter p fun l => some ((l.getD #[]).push w.val)) {}
  propEdges := m.graph.edges.foldl
    (fun mp (r, u, v) => mp.alter r fun l => some ((l.getD #[]).push (u.val, v.val))) {}
  dataByProp := m.dataEdges.foldl (fun mp (r, w, v) => mp.alter r fun l => some ((w, v) :: l.getD [])) {}

/-- The trusted fields of a pool entry agree with its model. -/
def PoolM.Faithful (p : PoolM) : Prop :=
  p.atoms = atomIdx p.m ∧ p.edges = edgeIdx p.m ∧ p.noms = nomIdx p.m

/-- The world number of a named individual, by the index. -/
def PoolM.nom (p : PoolM) (a : IRI) : Nat := (p.noms[a]?).getD 0

/-- `a ⋢ b` read off an entry: a world in `a` and not in `b`. -/
def subP (p : PoolM) (a b : IRI) : Bool :=
  a != thing && a != nothing && b != thing && b != nothing &&
  (p.classWorlds.getD a #[]).any fun w =>
    if w < p.m.graph.additionalWorlds + 1 then
      p.atoms.contains (a, w) && !p.atoms.contains (b, w) else false

/-- `¬ c(a)` read off an entry. -/
def typeP (p : PoolM) (c a : IRI) : Bool :=
  c != thing && c != nothing && !p.atoms.contains (c, p.nom a)

/-- `a ≠ b` read off an entry. -/
def sameP (p : PoolM) (a b : IRI) : Bool := p.nom a != p.nom b

/-- `r ⋢ s` read off an entry: an `r`-edge that is not an `s`-edge. -/
def objP (p : PoolM) (r s : IRI) : Bool :=
  r != topObjectProperty && r != bottomObjectProperty && s != topObjectProperty &&
    s != bottomObjectProperty &&
  (p.propEdges.getD r #[]).any fun (u, v) =>
    if u < p.m.graph.additionalWorlds + 1 ∧ v < p.m.graph.additionalWorlds + 1 then
      p.edges.contains (r, u, v) && !p.edges.contains (s, u, v) else false

/-- `r ⋢ s` (data) read off an entry: an `r`-value that is not an `s`-value. -/
def datP (p : PoolM) (r s : IRI) : Bool :=
  r != topDataProperty && r != bottomDataProperty && s != topDataProperty &&
    s != bottomDataProperty &&
  (p.dataByProp.getD r []).any fun (w, v) => p.m.hasDataEdge r w v && !p.m.hasDataEdge s w v

section
variable (p : PoolM) (hp : p.Faithful) (defs : DatatypeDefs)
  (hlit : defs.lookup literalDatatype = none)
  (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none)
include hp

omit hp in
theorem datP_fails {r s : IRI} (h : datP p r s = true) :
    ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.subDataProperty r s) := by
  simp only [datP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hrT, hrB⟩, hsT⟩, hsB⟩, hw⟩ := h
  obtain ⟨⟨w, v⟩, -, hw⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hr, hs⟩ := hw
  intro hsub
  have := hsub w (some v) (by simp [hrT, hrB, hr])
  simp [hsT, hsB, hs] at this

end

/-! ## 4. Candidates, the model pool, and the sub-data step -/

/-- Sub-class pairs over `NC` that are not reached. -/
def subCands (g : Graph) (NC : List IRI) : List (IRI × IRI) :=
  NC.flatMap fun a =>
    let R := reachSet g (.cls a)
    (NC.filter fun b => !subReached R b).map (a, ·)

/-- (individual, class) pairs that are not reached. -/
def typeCands (g : Graph) (inds NC : List IRI) : List (IRI × IRI) :=
  inds.flatMap fun a =>
    let R := reachSet g (.ind a)
    (NC.filter fun c => !typeReached R c).map (a, ·)

/-- Pairs of distinct individuals that are not reached. -/
def sameCands (g : Graph) (inds : List IRI) : List (IRI × IRI) :=
  inds.flatMap fun a =>
    let R := reachSet g (.ind a)
    (inds.filter fun b => a != b && !sameReached R b).map (a, ·)

/-- Pairs of distinct object properties that are not reached. -/
def objCands (g : Graph) (ps : List IRI) : List (IRI × IRI) :=
  ps.flatMap fun r =>
    let R := reachSet g (.obj r)
    (ps.filter fun s => r != s && !objReached R s).map (r, ·)

/-- Pairs of distinct data properties that are not reached (not written, under
    `--all-inferred`). -/
def datCands (g : Graph) (all : Bool) (written : List Axiom) (dps : List IRI) : List (IRI × IRI) :=
  dps.flatMap fun r =>
    let R := reachSet g (.dat r)
    (dps.filter fun s => r != s &&
      (if all then !written.contains (.subDataProperty r s) else !datReached R s)).map (r, ·)

/-- The result of growing the pool. -/
inductive Grow where
  | ok (pool : Array PoolM)
  | violated (axs : List Axiom)
  | failed

/-- Add a probe model for each candidate the pool does not refute yet. -/
def grow (cur : Ontology) (N : List IRI) (lazy : List SWRLRule)
    (refuted : PoolM → IRI × IRI → Bool) (witness : IRI × IRI → Axiom) :
    Array PoolM → List (IRI × IRI) → Grow
  | pool, [] => .ok pool
  | pool, p :: ps =>
    if pool.any (refuted · p) then grow cur N lazy refuted witness pool ps
    else match Observability.timed "certify.probe"
        (fun _ => proposeAndVerifyModelForCEGAR (cur ++ [witness p]) N lazy)
        (fun _ => [("pool", .nat pool.size), ("left", .nat ps.length)]) with
      | .verifiedModel m => grow cur N lazy refuted witness (pool.push (mkPoolM m)) ps
      | .violated axs => .violated axs
      | _ => .failed

/-- A pool entry of a good model, with faithful indexes. -/
def GoodP (N : List IRI) (cur : Ontology) (lazy : List SWRLRule) (p : PoolM) : Prop :=
  GoodModel N cur lazy p.m ∧ p.Faithful

/-- What a grow result guarantees: a pool of good models, or axioms that hold wherever the rules
    do. -/
def GrowOK (N : List IRI) (cur : Ontology) (lazy : List SWRLRule) : Grow → Prop
  | .ok pool => ∀ p ∈ pool, GoodP N cur lazy p
  | .violated axs => ActOK N lazy axs
  | .failed => True

/-- Continue with the pool, or pass on a violation or failure. -/
def Grow.bind : Grow → (Array PoolM → Grow) → Grow
  | .ok pool, k => k pool
  | .violated axs, _ => .violated axs
  | .failed, _ => .failed

/-- Grow the pool for every kind of candidate, in turn. -/
def growAll (cur : Ontology) (N : List IRI) (lazy : List SWRLRule) (fresh F : IRI)
    (pool : Array PoolM) (subs types sames objs dats : List (IRI × IRI)) : Grow :=
  (grow cur N lazy (fun p (a, b) => subP p a b)
      (fun (a, b) => .classAssertion (.intersection (.named a) (.complement (.named b))) (.named fresh))
      pool subs).bind fun pool =>
  (grow cur N lazy (fun p (a, c) => typeP p c a)
      (fun (a, c) => .classAssertion (.complement (.named c)) (.named a)) pool types).bind fun pool =>
  (grow cur N lazy (fun p (a, b) => sameP p a b)
      (fun (a, b) => .differentIndividuals [.named a, .named b]) pool sames).bind fun pool =>
  (grow cur N lazy (fun p (r, s) => objP p r s)
    (fun (r, s) => .classAssertion (.intersection (.objectSome (.named r) (.named F))
      (.objectAll (.named s) (.complement (.named F)))) (.named fresh)) pool objs).bind fun pool =>
  -- data: a value of `r` on a fresh individual; then the value `v` of `r` some model has, as an
  -- `r`-value that is no `s`-value; pairs neither refutes go to the rule check
  (growData cur N lazy (fun (r, _) =>
      .classAssertion (.dataSome r (.datatype literalDatatype)) (.named fresh)) pool dats).bind
    fun pool =>
      let litOf := fun (r : IRI) => pool.findSome? fun p =>
        (p.dataByProp.getD r []).findSome? fun (_, v) => valueToLiteral? v
      growData cur N lazy (fun (r, s) => match litOf r with
        | some l => .classAssertion (.intersection (.dataValue r l)
            (.dataAll s (.complement (.oneOf [l])))) (.named fresh)
        | none => .classAssertion (.dataSome r (.datatype literalDatatype)) (.named fresh))
        pool dats
where
  /-- Like `grow`, but an undecided probe skips the pair: the rule check decides it. -/
  growData (cur : Ontology) (N : List IRI) (lazy : List SWRLRule) (witness : IRI × IRI → Axiom) :
      Array PoolM → List (IRI × IRI) → Grow
    | pool, [] => .ok pool
    | pool, (r, s) :: ps =>
      if pool.any (datP · r s) then growData cur N lazy witness pool ps
      else match Observability.timed "certify.dprobe"
          (fun _ => proposeAndVerifyModelForCEGAR (cur ++ [witness (r, s)]) N lazy)
          (fun r => [("result", .str (match r with
            | .verifiedModel _ => "model" | .violated _ => "violated" | .refuted => "refuted"
            | .unknown => "unknown"))]) with
        | .verifiedModel m => growData cur N lazy witness (pool.push (mkPoolM m)) ps
        | .violated axs => .violated axs
        | _ => growData cur N lazy witness pool ps

/-- Every candidate is refuted by an entry of the pool. -/
def covered (pool : Array PoolM) (subs types sames objs : List (IRI × IRI)) : Bool :=
  subs.all (fun (a, b) => pool.any (subP · a b)) &&
  types.all (fun (a, c) => pool.any (typeP · c a)) &&
  sames.all (fun (a, b) => pool.any (sameP · a b)) &&
  objs.all (fun (r, s) => pool.any (objP · r s))

/-- The entailed pairs among the data candidates, each decided by `SWRL.subDataRuleCheck` on `o`
    with the rules; `none` when one is undecided. -/
def dataExtra (o : Ontology) (rules : List SWRLRule) (N : List IRI) (cands : List (IRI × IRI)) :
    Option (List Axiom) :=
  (cands.mapM fun (r, s) =>
    (SWRL.subDataRuleCheck o rules N r s).map fun (b : Bool) =>
      cond b [Axiom.subDataProperty r s] []).map List.flatten

/-! ## 6. One certification round -/

/-- The class of the object-property witness `∃r.F ⊓ ∀s.¬F`. -/
def witnessClass : IRI := "urn:sabrina:certify#F"

/-- The result of a round. -/
inductive Round where
  | ok (extra : List Axiom)
  | violated (axs : List Axiom)
  | failed

/-- The candidates of a round: those not reached in the hierarchy facts of `o ++ out`. -/
structure Cands where
  subs : List (IRI × IRI)
  types : List (IRI × IRI)
  sames : List (IRI × IRI)
  objs : List (IRI × IRI)
  dats : List (IRI × IRI)

def candsOf (o : Ontology) (decls : List EntityDecl) (opts : MaterializeOptions)
    (out : List Axiom) : Cands :=
  let g := mkGraph (hierarchyFacts (o ++ out))
  let NC := CoupledMaterialize.matClasses o decls
  let inds := Classification.collectNamedIndividuals o decls
  { subs := if CoupledMaterialize.wantSub opts then subCands g NC else []
    types := if CoupledMaterialize.wantTypes opts then typeCands g inds NC else []
    sames := if opts.includeSameIndividuals then sameCands g inds else []
    objs := if opts.includeSubObjectProperties then
      objCands g (collectNamedObjectProperties o decls) else []
    dats := if opts.includeSubDataProperties then
      datCands g opts.includeAllSubDataProperties (o ++ out) (namedDataProperties o decls) else [] }

/-- Certify `out` for `cur = o ++ act`: grow the pool from `m0`, check that it refutes every
    candidate, then decide the data candidates. -/
def certifyRound (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (N : List IRI) (lazy : List SWRLRule) (cur : Ontology)
    (out : List Axiom) (m0 : SROIQD.SROIQDModel) : Round :=
  let c := Observability.timed "certify.cands" (fun _ => candsOf o decls opts out)
    (fun c => [("subs", .nat c.subs.length), ("types", .nat c.types.length),
      ("sames", .nat c.sames.length), ("objs", .nat c.objs.length), ("dats", .nat c.dats.length)])
  match Observability.timed "certify.grow"
      (fun _ => growAll cur N lazy (freshWitnessInd N) witnessClass #[mkPoolM m0] c.subs c.types
        c.sames c.objs c.dats)
      (fun g => [("result", .str (match g with | .ok p => s!"ok:{p.size}" | .violated _ => "violated" | .failed => "failed"))]) with
  | .violated axs => .violated axs
  | .failed => .failed
  | .ok pool =>
    if !covered pool c.subs c.types c.sames c.objs then .failed else
    Observability.emit "certify.data_left"
      (fun _ => [("left", .nat (c.dats.filter fun (r, s) => !pool.any (datP · r s)).length)
        ]) fun _ =>
    match Observability.timed "certify.data"
        (fun _ => dataExtra o rules N (c.dats.filter fun (r, s) => !pool.any (datP · r s)))
        (fun r => [("answered", .bool r.isSome),
          ("left", .nat (c.dats.filter fun (r, s) => !pool.any (datP · r s)).length)]) with
    | none => .failed
    | some extra => .ok extra

/-! ## 7. The CEGAR loop -/

/-- The hierarchy facts of `act` that `o` does not assert. The pipeline on `o ++ act` treats them
    as asserted, so it does not write them. -/
def actFacts (o act : Ontology) : List Axiom :=
  act.filter fun ax => ax.isHierarchyFact && !o.contains ax

/-- Rounds of the loop: each adds the instances of violated rules; without a verified model
    after them the route declines. -/
def certRounds : Nat := 256

/-- How many violated instances a round adds: as many as there are already, so that the rounds stay few. -/
def roundBatch (act : List Axiom) : Nat := max 64 act.length

def certLoop (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (w : Nat) (strategy : Strategy) (N : List IRI) :
    Nat → List Axiom → Option MaterializeResult
  | 0, _ => none
  | n + 1, act =>
    if !(o ++ act).realFree then none else
    match Observability.timed "certify.base"
        (fun _ => proposeAndVerifyModelForCEGAR ((o ++ act) ++ []) N (rules.map rollupLocalDataVars)
          (roundBatch act))
        (fun r => [("act", .nat act.length), ("result", .str (match r with
          | .verifiedModel _ => "model" | .violated _ => "violated" | .refuted => "refuted"
          | .unknown => "unknown"))]) with
    | .violated axs => certLoop o decls rules opts w strategy N n (act ++ axs)
    | .verifiedModel m0 =>
      match Observability.timed "certify.pipeline"
          (fun _ => materializeRuleFreePipeline (o ++ act) decls opts w strategy)
          (fun r => [("answered", .bool r.isSome)]) with
      | none => none
      | some res =>
        if !res.consistent then none else
        let out := res.inferredAxioms ++ actFacts o act
        match certifyRound o decls rules opts N (rules.map rollupLocalDataVars) (o ++ act) out m0 with
        | .violated axs => certLoop o decls rules opts w strategy N n (act ++ axs)
        | .failed => none
        | .ok extra =>
          some { consistent := true, assertedAxioms := o, inferredAxioms := out ++ extra,
                 materializedOntology := o ++ (out ++ extra), assertionsComplete := false }
    | _ => none

/-- **Certified CEGAR materialization** of `o` with DL-safe rules, for any concrete grounding;
    `none` (the caller's earlier route answers) when the rules are not real-safe, a probe is
    undecided, or the rounds run out. -/
def materializeCertified (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (w : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  if rules.isEmpty || !rulesRealSafeBuiltins (rules.map rollupLocalDataVars) then none
  else certLoop o decls rules opts w strategy N certRounds []

section
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

/-- What a certified answer guarantees. -/
def CertifiedSpec (N : List IRI) (opts : MaterializeOptions) (o : Ontology)
    (decls : List EntityDecl) (rules : List SWRLRule) (res : MaterializeResult) : Prop :=
  res.consistent = true ∧
  SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
  (∀ ax ∈ res.inferredAxioms, EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax]) ∧
  SWRLCoreComplete N opts o decls rules res.inferredAxioms

end

end Sabrina.OWL2.MaterializeCertify
