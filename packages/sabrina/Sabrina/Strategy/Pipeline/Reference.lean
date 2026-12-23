import Sabrina.Strategy.Pipeline.Runtime

/-! Certified Enhanced Traversal classification and countermodel harvesting. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

def orderedPairs (xs : List IRI) : List (IRI × IRI) :=
  xs.flatMap fun a => xs.map fun b => (a, b)

/-! ### Certified Enhanced Traversal with `ModuleExtraction.LocalityIndex` -/

/-- Certified deduction cache maintained during Enhanced Traversal. -/
structure ClsCache where
  knownTrue : Std.HashSet (IRI × IRI) := {}
  knownFalse : Std.HashSet (IRI × IRI) := {}
  satSet : Std.HashSet IRI := {}
  unsatSet : Std.HashSet IRI := {}

/-- Soundness invariant for `ClsCache` relative to `(dm, o)`. -/
def ClsCache.Valid (dm : DatatypeMap) (o : Ontology) (st : ClsCache) : Prop :=
  (∀ p, st.knownTrue.contains p = true → Entails dm o [.subClassOf (.named p.1) (.named p.2)]) ∧
  (∀ p, st.knownFalse.contains p = true → ¬ Entails dm o [.subClassOf (.named p.1) (.named p.2)]) ∧
  (∀ c, st.satSet.contains c = true → ¬ Entails dm o [.subClassOf (.named c) (.named nothing)]) ∧
  (∀ c, st.unsatSet.contains c = true → Entails dm o [.subClassOf (.named c) (.named nothing)])

/-- Seed reflexivity `(c, c)` into `knownTrue`. -/
def seedReflexive (cs : List IRI) (st : ClsCache) : ClsCache :=
  cs.foldl (fun acc c => { acc with knownTrue := acc.knownTrue.insert (c, c) }) st

def seedEquivPairs (allCs : List ClassExpr) (st : ClsCache) : ClsCache :=
  allCs.foldl (fun s1 c1 =>
    match c1 with
    | .named a =>
      allCs.foldl (fun s2 c2 =>
        match c2 with
        | .named b => { s2 with knownTrue := s2.knownTrue.insert (a, b) }
        | _ => s2) s1
    | _ => s1) st

/-- Seed syntactic told subsumptions (`SubClassOf` and `EquivalentClasses`) from `o`. -/
def seedToldAxioms (xs : Ontology) (st : ClsCache) : ClsCache :=
  xs.foldl (fun acc ax =>
    match ax with
    | .subClassOf (.named a) (.named b) => { acc with knownTrue := acc.knownTrue.insert (a, b) }
    | .equivalentClasses cs => seedEquivPairs cs acc
    | _ => acc) st

/-- Close `knownTrue` under transitivity over `namedClasses` (Floyd–Warshall over `HashSet`). -/
def closeTransitive (namedClasses : List IRI) (st : ClsCache) : ClsCache :=
  namedClasses.foldl (fun s0 mid =>
    let preds := namedClasses.filter fun a => s0.knownTrue.contains (a, mid)
    let succs := namedClasses.filter fun b => s0.knownTrue.contains (mid, b)
    preds.foldl (fun s1 a =>
      succs.foldl (fun s2 b =>
        if s2.knownTrue.contains (a, mid) && s2.knownTrue.contains (mid, b) then
          { s2 with knownTrue := s2.knownTrue.insert (a, b) }
        else s2) s1) s0) st

/-- Propagate newly proved `(a, b)` into `knownTrue` with eager transitive closure over `namedClasses`. -/
def insertTrueAndClose (namedClasses : List IRI) (a b : IRI) (st : ClsCache) : ClsCache :=
  let s0 := { st with knownTrue := st.knownTrue.insert (a, b) }
  let preds := namedClasses.filter fun x => s0.knownTrue.contains (x, a)
  let succs := namedClasses.filter fun y => s0.knownTrue.contains (b, y)
  preds.foldl (fun s1 x =>
    succs.foldl (fun s2 y =>
      if s2.knownTrue.contains (x, a) && s2.knownTrue.contains (a, b) && s2.knownTrue.contains (b, y) then
        { s2 with knownTrue := s2.knownTrue.insert (x, y) }
      else s2) s1) s0

/-- Propagate newly refuted `(a, b)` into `knownFalse` with Enhanced Traversal upward/downward closure:
    `a ⊑ x ∧ a ⋢ b → x ⋢ b` and `y ⊑ b ∧ a ⋢ b → a ⋢ y`. -/
def insertFalseAndClose (namedClasses : List IRI) (a b : IRI) (st : ClsCache) : ClsCache :=
  let s0 := { st with knownFalse := st.knownFalse.insert (a, b) }
  let supsA := namedClasses.filter fun x => s0.knownTrue.contains (a, x)
  let subsB := namedClasses.filter fun y => s0.knownTrue.contains (y, b)
  let s1 := supsA.foldl (fun s x =>
    if s.knownTrue.contains (a, x) && s.knownFalse.contains (a, b) then
      { s with knownFalse := s.knownFalse.insert (x, b) }
    else s) s0
  subsB.foldl (fun s y =>
    if s.knownTrue.contains (y, b) && s.knownFalse.contains (a, b) then
      { s with knownFalse := s.knownFalse.insert (a, y) }
    else s) s1

/-- Seed `knownFalse` from told `DisjointClasses` axioms and propagate downward to all
    known subclasses (`x ⊑ a`, `y ⊑ b`, `a ⊥ b`, `sat(x)` ⇒ `x ⋢ y`). -/
def seedDisjointFromList (namedClasses : List IRI) (cs : List ClassExpr) (st : ClsCache) : ClsCache :=
  let indexed := cs.zipIdx
  indexed.foldl (fun s1 (c1, i1) =>
    match c1 with
    | .named a =>
      let subsA := namedClasses.filter fun x => s1.knownTrue.contains (x, a) && s1.satSet.contains x
      if subsA.isEmpty then s1
      else
        indexed.foldl (fun s2 (c2, i2) =>
          match c2 with
          | .named b =>
            if i1 != i2 then
              let subsB := namedClasses.filter fun y => s2.knownTrue.contains (y, b)
              subsA.foldl (fun s3 x =>
                subsB.foldl (fun s4 y =>
                  if s4.knownTrue.contains (x, a) && s4.knownTrue.contains (y, b) && s4.satSet.contains x then
                    { s4 with knownFalse := s4.knownFalse.insert (x, y) }
                  else s4) s3) s2
            else s2
          | _ => s2) s1
    | _ => s1) st

def seedToldDisjoint (namedClasses : List IRI) (xs : Ontology) (st : ClsCache) : ClsCache :=
  xs.foldl (fun acc ax =>
    match ax with
    | .disjointClasses cs => seedDisjointFromList namedClasses cs acc
    | _ => acc) st

/-- Monotone sat/unsat sweep over `namedClasses` using cached `ModuleExtraction.LocalityIndex`:
    skips classes already decided by `satSet`/`unsatSet`, propagates unsatisfiability
    downward to known subclasses (and adds `(u, d)` to `knownTrue`), and propagates
    satisfiability upward to known superclasses. -/
def sweepSatUnsat (solve : Ontology → Option Bool) (idx : LocalityIndex)
    (o : Ontology) (allClasses : List IRI) :
    List IRI → ClsCache → Option (List IRI × ClsCache)
  | [], st => some ([], st)
  | c :: rest, st =>
    if st.unsatSet.contains c then
      (sweepSatUnsat solve idx o allClasses rest st).map fun (us, st') => (c :: us, st')
    else if st.satSet.contains c then
      sweepSatUnsat solve idx o allClasses rest st
    else
      let seed := axiomSig (.subClassOf (.named c) (.named nothing))
      let mod := (extractBotModuleWithIndex idx o seed).1
      (decidesSubsumption solve mod c nothing).bind fun isUnsat =>
        if isUnsat then
          let s1 := { st with unsatSet := st.unsatSet.insert c }
          let s2 := allClasses.foldl (fun s x =>
            if s.knownTrue.contains (x, c) && s.unsatSet.contains c then
              { s with unsatSet := s.unsatSet.insert x }
            else s) s1
          let s3 := allClasses.foldl (fun s d =>
            if s.unsatSet.contains c then
              { s with knownTrue := s.knownTrue.insert (c, d) }
            else s) s2
          (sweepSatUnsat solve idx o allClasses rest s3).map fun (us, st') => (c :: us, st')
        else
          let s1 := { st with satSet := st.satSet.insert c }
          let s2 := allClasses.foldl (fun s d =>
            if s.knownTrue.contains (c, d) && s.satSet.contains c then
              { s with satSet := s.satSet.insert d }
            else s) s1
          sweepSatUnsat solve idx o allClasses rest s2

def querySubsumption (solve : Ontology → Option Bool)
    (harvest : Ontology → IRI → IRI → List (IRI × IRI))
    (idx : LocalityIndex) (o : Ontology) (a b : IRI) : Option (Bool × List (IRI × IRI)) :=
  let mod := (extractBotModuleWithIndex idx o (axiomSig (.subClassOf (.named a) (.named b)))).1
  (decidesSubsumption solve mod a b).map fun isSub =>
    (isSub, if isSub then [] else harvest mod a b)

def hasTransitiveWitness (classes : List IRI) (st : ClsCache) (a b : IRI) : Bool :=
  classes.any fun mid => st.knownTrue.contains (a, mid) && st.knownTrue.contains (mid, b)

def hasContrapositiveWitness (classes : List IRI) (st : ClsCache) (a b : IRI) : Bool :=
  classes.any fun mid =>
    (st.knownTrue.contains (mid, a) && st.knownFalse.contains (mid, b)) ||
    (st.knownTrue.contains (b, mid) && st.knownFalse.contains (a, mid))

/-- Enhanced Traversal over a list of candidate pairs `(a, b)`:
    1. Checks `knownTrue` / `knownFalse` in `O(1)`
    2. Checks transitive `knownTrue` witnesses (`a ⊑ mid ∧ mid ⊑ b`)
    3. Checks Enhanced Traversal contrapositive witnesses (`mid ⊑ a ∧ mid ⋢ b` or `b ⊑ mid ∧ a ⋢ mid`)
    4. Only queries `solve` on the per-pair ⊥-local module when still undecided, and eagerly
       propagates the result (plus any verified countermodel non-subsumptions from `harvest`). -/
def traversePairs (query : IRI → IRI → Option (Bool × List (IRI × IRI)))
    (allClasses : List IRI) :
    List (IRI × IRI) → ClsCache → Option (List (IRI × IRI) × ClsCache)
  | [], st => some ([], st)
  | (a, b) :: rest, st =>
    if st.knownTrue.contains (a, b) then
      (traversePairs query allClasses rest st).map fun (ps, st') => ((a, b) :: ps, st')
    else if st.knownFalse.contains (a, b) then
      traversePairs query allClasses rest st
    else if hasTransitiveWitness allClasses st a b then
      let st1 := insertTrueAndClose allClasses a b st
      (traversePairs query allClasses rest st1).map fun (ps, st') => ((a, b) :: ps, st')
    else if hasContrapositiveWitness allClasses st a b then
      let st1 := insertFalseAndClose allClasses a b st
      traversePairs query allClasses rest st1
    else
      (query a b).bind fun (isSub, harvested) =>
        if isSub then
          let st1 := insertTrueAndClose allClasses a b st
          (traversePairs query allClasses rest st1).map fun (ps, st') => ((a, b) :: ps, st')
        else
          let st1 := insertFalseAndClose allClasses a b st
          let st2 := harvested.foldl (fun s p => { s with knownFalse := s.knownFalse.insert p }) st1
          traversePairs query allClasses rest st2

def classifyEnhancedCoreWith (solve : Ontology → Option Bool)
    (traverse : LocalityIndex → Ontology → List IRI → List (IRI × IRI) →
      ClsCache → Option (List (IRI × IRI) × ClsCache))
    (initHarvest : Ontology → List IRI → List (IRI × IRI))
    (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  let idx := LocalityIndex.build o
  let mod0 := (extractBotModuleWithIndex idx o Sig.empty).1
  (solve mod0).bind fun consistent =>
    if !consistent then
      some {
        consistent := false
        classes := namedClasses
        unsatisfiable := namedClasses
        subsumptions := []
        equivalences := []
        directParents := []
      }
    else
      let st0 := closeTransitive namedClasses
        (seedToldAxioms o (seedReflexive namedClasses {}))
      (sweepSatUnsat solve idx o namedClasses namedClasses st0).bind fun (unsat, st1) =>
        let st2 := seedToldDisjoint namedClasses o st1
        let st3 := (initHarvest o namedClasses).foldl
          (fun s p => { s with knownFalse := s.knownFalse.insert p }) st2
        let allPairs := orderedPairs namedClasses
        (traverse idx o namedClasses allPairs st3).map fun (subs, _) =>
          {
            consistent := true
            classes := namedClasses
            unsatisfiable := unsat
            subsumptions := subs
          }

/-- Certified Enhanced Traversal classifier parameterized by an exact consistency
    solver and optional certified countermodel harvesters. -/
def classifyEnhancedCore (solve : Ontology → Option Bool)
    (initHarvest : Ontology → List IRI → List (IRI × IRI))
    (stepHarvest : Ontology → IRI → IRI → List (IRI × IRI))
    (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  classifyEnhancedCoreWith solve
    (fun idx base => traversePairs (querySubsumption solve stepHarvest idx base)) initHarvest o namedClasses

/-- Certified Enhanced Traversal classifier for arbitrary `(dm, solve)` (no model harvester). -/
def classifyEnhancedWith (solve : Ontology → Option Bool) (o : Ontology)
    (namedClasses : List IRI) : Option ClassHierarchy :=
  classifyEnhancedCore solve (fun _ _ => []) (fun _ _ _ => []) o namedClasses

/-- Certified hybrid classifier under Dedekind-cut `realDatatypeMap`:
    uses single-pass polynomial $\mathcal{EL}^{++}$ (`classifyDirectEL`) whenever `o`
    is direct $\mathcal{EL}^{++}$, and falls back to `classifyEnhancedWith decideRealOntology?`
    for full expressive $\mathcal{SROIQ}(\mathcal{D})$. -/
def classifyEnhancedReal (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  match classifyDirectEL o namedClasses with
  | some h => some h
  | none => classifyEnhancedWith decideRealOntology? o namedClasses

/-! ### Certified `SROIQDModel` countermodel caching -/

def checkModelCounterAt (m : SROIQDModel) (c d : IRI) : Bool :=
  m.graph.worlds.any fun w =>
    eval? m w (.conj (.atom c) (Concept.atom d).dual) == some true

/-- Hash-indexed extraction of all `(c, d)` pairs among `namedClasses` refuted by a
    verified `SROIQDModel` `m` for `o` (zero additional tableau calls). -/
def harvestModelPairs (o : Ontology) (namedClasses : List IRI) (m : SROIQDModel) :
    List (IRI × IRI) :=
  match normalizeWithDefs o with
  | none => []
  | some (_, p) =>
    if p.root == .top && checkModel p m then
      m.separatedPairsFrom namedClasses namedClasses
    else []

def proposeInitModelPairs (o : Ontology) (namedClasses : List IRI) : List (IRI × IRI) :=
  match proposeVerifiedModel o with
  | some (m, _) => m.separatedPairsFrom namedClasses namedClasses
  | none => []

/-- Certified Enhanced Traversal + `SROIQDModel` countermodel seeding over `datatypeMap`. -/
def classifyEnhancedStd (o : Ontology) (namedClasses : List IRI) : Option ClassHierarchy :=
  match classifyDirectEL o namedClasses with
  | some h => some h
  | none =>
    classifyEnhancedCore SROIQD.Termination.WiderData.decideWithWiderDataRanges?
      proposeInitModelPairs (fun _ _ _ => []) o namedClasses

end Sabrina.OWL2.Classifiers
