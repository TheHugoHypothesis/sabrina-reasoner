import Sabrina.Semantics.Data.DataRanges
import Sabrina.Logics.RoleChains.SimpleRoles

/-! Unified SROIQ(D) syntax, OWL 2 Direct Semantics interpretation, and
    global simple-role validation over the full 33-datatype map. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole RoleTheory roleClosure)
open Sabrina.RoleChains (Chain)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)

def orientedToObjProp (r : OrientedRole) : ObjectProperty :=
  if r.2 then .inverse r.1 else .named r.1

def holdsOriented {dm : DatatypeMap} (i : Interpretation dm)
    (r : OrientedRole) (x y : i.Object) : Prop :=
  if r.2 then i.objectProperties r.1 y x else i.objectProperties r.1 x y

def hashDataRange : DataRange → UInt64
  | .datatype s => mixHash 1 (hash s)
  | .complement d => mixHash 2 (hashDataRange d)
  | .intersection a b => mixHash 3 (mixHash (hashDataRange a) (hashDataRange b))
  | .union a b => mixHash 4 (mixHash (hashDataRange a) (hashDataRange b))
  | .oneOf ls => mixHash 5 (ls.foldl (fun h l => mixHash h (mixHash (hash l.lexical) (hash l.datatype))) 7)
  | .restriction t fs => mixHash 6 (mixHash (hash t) (fs.foldl (fun h f => mixHash h (mixHash (hash f.name) (hash f.bound.lexical))) 11))

def hashIndividual : Individual → UInt64
  | .named a => hash a
  | .anonymous d l => mixHash (hash d) (hash l)

/-- `hashCode` is a computed field: stored in each constructor object and computed once at
    construction from the children's cached codes, while logically it is the structural
    function below. Label sets hash and compare concepts through it. -/
inductive Concept where
  | top | bottom
  | lit (name : IRI) (positive : Bool)
  | nom (ind : Individual) (positive : Bool)
  | self (role : OrientedRole) (positive : Bool)
  | conj (left right : Concept)
  | disj (left right : Concept)
  | some (role : OrientedRole) (filler : Concept)
  | all (role : OrientedRole) (filler : Concept)
  | min (count : Nat) (role : OrientedRole) (filler : Concept)
  | max (count : Nat) (role : OrientedRole) (filler : Concept)
  | dataSome (role : IRI) (range : DataRange)
  | dataAll (role : IRI) (range : DataRange)
  | dataValue (role : IRI) (lit : Literal) (positive : Bool)
  | dataMin (count : Nat) (role : IRI) (range : DataRange)
  | dataMax (count : Nat) (role : IRI) (range : DataRange)
with
  @[computed_field] hashCode : Concept → UInt64
    | .top => 1
    | .bottom => 2
    | .lit s b => mixHash 3 (mixHash (hash s) (hash b))
    | .nom a b => mixHash 4 (mixHash (hashIndividual a) (hash b))
    | .self r b => mixHash 5 (mixHash (hash r) (hash b))
    | .conj a b => mixHash 6 (mixHash a.hashCode b.hashCode)
    | .disj a b => mixHash 7 (mixHash a.hashCode b.hashCode)
    | .some r c => mixHash 8 (mixHash (hash r) c.hashCode)
    | .all r c => mixHash 9 (mixHash (hash r) c.hashCode)
    | .min n r c => mixHash 10 (mixHash (hash n) (mixHash (hash r) c.hashCode))
    | .max n r c => mixHash 11 (mixHash (hash n) (mixHash (hash r) c.hashCode))
    | .dataSome r d => mixHash 12 (mixHash (hash r) (hashDataRange d))
    | .dataAll r d => mixHash 13 (mixHash (hash r) (hashDataRange d))
    | .dataValue r l b => mixHash 14 (mixHash (hash r) (mixHash (hash l.lexical) (mixHash (hash l.datatype) (hash b))))
    | .dataMin n r d => mixHash 15 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))
    | .dataMax n r d => mixHash 16 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))
  deriving DecidableEq, Repr

theorem Concept.ne_of_hashCode_ne {a b : Concept} (h : a.hashCode ≠ b.hashCode) : a ≠ b :=
  fun e => h (e ▸ rfl)

/-- Pointer equality first, then cached hashes, then the structural comparison. It
    replaces the derived instance only in compiled code (`@[csimp]` below); proofs by
    `decide` and `rfl` keep reducing the derived one. This definition is compiled before
    the `csimp` lemma, so its fallback still calls the structural comparison. -/
def Concept.decEqFast : DecidableEq Concept := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.hashCode = b.hashCode then instDecidableEqConcept a b
    else isFalse (Concept.ne_of_hashCode_ne h)

@[csimp] theorem Concept.decEq_eq_fast : @instDecidableEqConcept = @Concept.decEqFast := by
  funext a b; exact Subsingleton.elim _ _

abbrev Concept.atom (name : IRI) : Concept := .lit name true

/-- Combine adjacent concepts into binary disjunctions (one bottom-up level). -/
def Concept.disjPairs : List Concept → List Concept
  | a :: b :: rest => .disj a b :: Concept.disjPairs rest
  | other => other

/-- Build a balanced binary disjunction tree over `cs` (height `⌈log₂ cs.length⌉`). -/
def Concept.disjBalancedAux : Nat → List Concept → Concept
  | _, [] => .bottom
  | _, [c] => c
  | 0, c :: cs => cs.foldl .disj c
  | fuel + 1, cs => Concept.disjBalancedAux fuel (Concept.disjPairs cs)

/-- Right-nested disjunction for short enumerations (preserves 1-step atomic branching). -/
def Concept.oneOfRight : List Individual → Concept
  | [] => .bottom
  | [a] => .nom a true
  | a :: rest => .disj (.nom a true) (Concept.oneOfRight rest)

def Concept.oneOf (inds : List Individual) : Concept :=
  if inds.length ≤ 128 then Concept.oneOfRight inds
  else Concept.disjBalancedAux inds.length (inds.map fun a => .nom a true)

def Concept.hasValue (role : OrientedRole) (individual : Individual) : Concept :=
  .some role (.nom individual true)

def Concept.exact (n : Nat) (r : OrientedRole) (c : Concept) : Concept :=
  .conj (.min n r c) (.max n r c)

def Concept.dataExact (n : Nat) (r : IRI) (d : DataRange) : Concept :=
  .conj (.dataMin n r d) (.dataMax n r d)

def Concept.dual : Concept → Concept
  | .top => .bottom
  | .bottom => .top
  | .lit p b => .lit p (!b)
  | .nom a b => .nom a (!b)
  | .self r b => .self r (!b)
  | .conj a b => .disj a.dual b.dual
  | .disj a b => .conj a.dual b.dual
  | .some r c => .all r c.dual
  | .all r c => .some r c.dual
  | .min 0 r c => .conj .bottom (.min 0 r c)
  | .min (n + 1) r c => .max n r c
  | .max n r c => .min (n + 1) r c
  | .dataSome r d => .dataAll r (.complement d)
  | .dataAll r d => .dataSome r (.complement d)
  | .dataValue r l b => .dataValue r l (!b)
  | .dataMin 0 r d => .conj .bottom (.dataMin 0 r d)
  | .dataMin (n + 1) r d => .dataMax n r d
  | .dataMax n r d => .dataMin (n + 1) r d

def Concept.toClassExpr : Concept → ClassExpr
  | .top => .named thing
  | .bottom => .named nothing
  | .lit s true => .named s
  | .lit s false => .complement (.named s)
  | .nom a true => .oneOf [a]
  | .nom a false => .complement (.oneOf [a])
  | .self r true => .objectSelf (orientedToObjProp r)
  | .self r false => .complement (.objectSelf (orientedToObjProp r))
  | .conj a b => .intersection a.toClassExpr b.toClassExpr
  | .disj a b => .union a.toClassExpr b.toClassExpr
  | .some r c => .objectSome (orientedToObjProp r) c.toClassExpr
  | .all r c => .objectAll (orientedToObjProp r) c.toClassExpr
  | .min n r c => .objectMin n (orientedToObjProp r) c.toClassExpr
  | .max n r c => .objectMax n (orientedToObjProp r) c.toClassExpr
  | .dataSome r d => .dataSome r d
  | .dataAll r d => .dataAll r d
  | .dataValue r l true => .dataValue r l
  | .dataValue r l false => .complement (.dataValue r l)
  | .dataMin n r d => .dataMin n r d
  | .dataMax n r d => .dataMax n r d

def holds {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) : Concept → Prop
  | .top => True
  | .bottom => False
  | .lit p true => i.classes p x
  | .lit p false => ¬ i.classes p x
  | .nom a true => x = i.individuals a
  | .nom a false => x ≠ i.individuals a
  | .self r true => holdsOriented i r x x
  | .self r false => ¬ holdsOriented i r x x
  | .conj a b => holds i x a ∧ holds i x b
  | .disj a b => holds i x a ∨ holds i x b
  | .some r c => ∃ y, holdsOriented i r x y ∧ holds i y c
  | .all r c => ∀ y, holdsOriented i r x y → holds i y c
  | .min n r c => AtLeast n (fun y => holdsOriented i r x y ∧ holds i y c)
  | .max n r c => ¬ AtLeast (n + 1) (fun y => holdsOriented i r x y ∧ holds i y c)
  | .dataSome r d => ∃ y, i.dataProperties r x y ∧ dataHolds i y d
  | .dataAll r d => ∀ y, i.dataProperties r x y → dataHolds i y d
  | .dataValue r l true => i.dataProperties r x (i.literalValue l)
  | .dataValue r l false => ¬ i.dataProperties r x (i.literalValue l)
  | .dataMin n r d => AtLeast n (fun y => i.dataProperties r x y ∧ dataHolds i y d)
  | .dataMax n r d => ¬ AtLeast (n + 1) (fun y => i.dataProperties r x y ∧ dataHolds i y d)

structure Inclusion where
  sub : Concept
  sup : Concept
  deriving DecidableEq, Repr

structure RoleChars where
  reflexive : List IRI := []
  irreflexive : List IRI := []
  asymmetric : List IRI := []
  disjoint : List (OrientedRole × OrientedRole) := []
  deriving DecidableEq, Repr

structure KeyAxiom where
  cls : Concept
  objProps : List OrientedRole := []
  dataProps : List IRI := []
  deriving DecidableEq, Repr

structure Problem where
  tbox : List Inclusion := []
  rules : RoleTheory := []
  chains : List Chain := []
  chars : RoleChars := {}
  subData : List (IRI × IRI) := []
  disjointData : List (IRI × IRI) := []
  funcData : List IRI := []
  dataRanges : List (IRI × DataRange) := []
  keys : List KeyAxiom := []
  classAssertions : List (Individual × Concept) := []
  objAssertions : List (IRI × Individual × Individual) := []
  negObjAssertions : List (IRI × Individual × Individual) := []
  sameInds : List (Individual × Individual) := []
  diffInds : List (Individual × Individual) := []
  dataAssertions : List (IRI × Individual × Literal) := []
  negDataAssertions : List (IRI × Individual × Literal) := []
  root : Concept := .top
  deriving Repr

def objPath {dm : DatatypeMap} (i : Interpretation dm) : List OrientedRole → i.Object → i.Object → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, holdsOriented i r x z ∧ objPath i rs z y

def Problem.toOntology (p : Problem) : Ontology :=
  p.tbox.map (fun q => .subClassOf q.sub.toClassExpr q.sup.toClassExpr) ++
  p.rules.map (fun (r, s) => .subObjectProperty (orientedToObjProp r) (orientedToObjProp s)) ++
  p.chains.map (fun c => .subObjectPropertyChain (c.body.map orientedToObjProp) (.named c.head)) ++
  p.chars.reflexive.map (fun r => .reflexiveObjectProperty (.named r)) ++
  p.chars.irreflexive.map (fun r => .irreflexiveObjectProperty (.named r)) ++
  p.chars.asymmetric.map (fun r => .asymmetricObjectProperty (.named r)) ++
  p.chars.disjoint.map (fun (r, s) => .disjointObjectProperties [orientedToObjProp r, orientedToObjProp s]) ++
  p.subData.map (fun (r, s) => .subDataProperty r s) ++
  p.disjointData.map (fun (r, s) => .disjointDataProperties [r, s]) ++
  p.funcData.map Axiom.functionalDataProperty ++
  p.dataRanges.map (fun (r, d) => .dataPropertyRange r d) ++
  p.keys.map (fun k => .hasKey k.cls.toClassExpr (k.objProps.map orientedToObjProp) k.dataProps) ++
  p.classAssertions.map (fun (a, c) => .classAssertion c.toClassExpr a) ++
  p.objAssertions.map (fun (r, a, b) => .objectAssertion (.named r) a b) ++
  p.negObjAssertions.map (fun (r, a, b) => .negativeObjectAssertion (.named r) a b) ++
  p.sameInds.map (fun (a, b) => .sameIndividuals [a, b]) ++
  p.diffInds.map (fun (a, b) => .differentIndividuals [a, b]) ++
  p.dataAssertions.map (fun (r, a, l) => .dataAssertion r a l) ++
  p.negDataAssertions.map (fun (r, a, l) => .negativeDataAssertion r a l)

structure Problem.Models {dm : DatatypeMap} (i : Interpretation dm) (p : Problem) : Prop where
  tbox : ∀ q ∈ p.tbox, ∀ x, holds i x q.sub → holds i x q.sup
  rules : ∀ rs ∈ p.rules, ∀ x y, holdsOriented i rs.1 x y → holdsOriented i rs.2 x y
  chains : ∀ c ∈ p.chains, ∀ x y, objPath i c.body x y → i.objectProperties c.head x y
  reflexive : ∀ r ∈ p.chars.reflexive, ∀ x, i.objectProperties r x x
  irreflexive : ∀ r ∈ p.chars.irreflexive, ∀ x, ¬ i.objectProperties r x x
  asymmetric : ∀ r ∈ p.chars.asymmetric, ∀ x y, i.objectProperties r x y → ¬ i.objectProperties r y x
  disjoint : ∀ rs ∈ p.chars.disjoint, ∀ x y, ¬ (holdsOriented i rs.1 x y ∧ holdsOriented i rs.2 x y)
  subData : ∀ rs ∈ p.subData, ∀ x y, i.dataProperties rs.1 x y → i.dataProperties rs.2 x y
  disjointData : ∀ rs ∈ p.disjointData, ∀ x y, ¬ (i.dataProperties rs.1 x y ∧ i.dataProperties rs.2 x y)
  funcData : ∀ r ∈ p.funcData, ∀ x y z, i.dataProperties r x y → i.dataProperties r x z → y = z
  dataRanges : ∀ rd ∈ p.dataRanges, ∀ x y, i.dataProperties rd.1 x y → dataHolds i y rd.2
  keys : ∀ k ∈ p.keys, ∀ x y, holds i x k.cls → holds i y k.cls → i.named x → i.named y →
    (∀ r ∈ k.objProps, ∃ z, i.named z ∧ holdsOriented i r x z ∧ holdsOriented i r y z) →
    (∀ dp ∈ k.dataProps, ∃ z, i.dataProperties dp x z ∧ i.dataProperties dp y z) → x = y
  classAssertions : ∀ ac ∈ p.classAssertions, holds i (i.individuals ac.1) ac.2
  objAssertions : ∀ rab ∈ p.objAssertions,
    i.objectProperties rab.1 (i.individuals rab.2.1) (i.individuals rab.2.2)
  negObjAssertions : ∀ rab ∈ p.negObjAssertions,
    ¬ i.objectProperties rab.1 (i.individuals rab.2.1) (i.individuals rab.2.2)
  sameInds : ∀ ab ∈ p.sameInds, i.individuals ab.1 = i.individuals ab.2
  diffInds : ∀ ab ∈ p.diffInds, i.individuals ab.1 ≠ i.individuals ab.2
  dataAssertions : ∀ ral ∈ p.dataAssertions,
    i.dataProperties ral.1 (i.individuals ral.2.1) (i.literalValue ral.2.2)
  negDataAssertions : ∀ ral ∈ p.negDataAssertions,
    ¬ i.dataProperties ral.1 (i.individuals ral.2.1) (i.literalValue ral.2.2)

def Problem.SatWith (p : Problem) (dm : DatatypeMap) : Prop :=
  ∃ i : Interpretation dm, p.Models i ∧ ∃ x, holds i x p.root

def Problem.Sat (p : Problem) : Prop :=
  ∃ i : Interpretation datatypeMap, p.Models i ∧ ∃ x, holds i x p.root

def Concept.hasNoAnon : Concept → Bool
  | .top | .bottom | .lit _ _ | .self _ _
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _
  | .dataMin _ _ _ | .dataMax _ _ _ => true
  | .nom (.named _) _ => true
  | .nom (.anonymous _ _) _ => false
  | .conj a b | .disj a b => a.hasNoAnon && b.hasNoAnon
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => c.hasNoAnon

def Concept.individuals : Concept → List Individual
  | .top | .bottom | .lit _ _ | .self _ _
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _
  | .dataMin _ _ _ | .dataMax _ _ _ => []
  | .nom a _ => [a]
  | .conj a b | .disj a b => a.individuals ++ b.individuals
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => c.individuals

def Problem.allIndividuals (p : Problem) : List Individual :=
  let tboxInds : List Individual := p.tbox.flatMap fun (q : Inclusion) => q.sub.individuals ++ q.sup.individuals
  let keyInds : List Individual := p.keys.flatMap fun (k : KeyAxiom) => k.cls.individuals
  let caInds : List Individual := p.classAssertions.flatMap fun ((a, c) : Individual × Concept) => a :: c.individuals
  let oaInds : List Individual := p.objAssertions.flatMap fun (_, a, b) => [a, b]
  let noaInds : List Individual := p.negObjAssertions.flatMap fun (_, a, b) => [a, b]
  let sameInds' : List Individual := p.sameInds.flatMap fun (a, b) => [a, b]
  let diffInds' : List Individual := p.diffInds.flatMap fun (a, b) => [a, b]
  let daInds : List Individual := p.dataAssertions.map fun (_, a, _) => a
  let ndaInds : List Individual := p.negDataAssertions.map fun (_, a, _) => a
  (p.root.individuals ++ tboxInds ++ keyInds ++ caInds ++ oaInds ++ noaInds ++
    sameInds' ++ diffInds' ++ daInds ++ ndaInds).eraseDups

/-- `List.eraseDups` through a hash set: linear instead of quadratic on large ABoxes. -/
def eraseDupsHash {α : Type} [BEq α] [Hashable α] (as : List α) : List α :=
  go as {} []
where
  go : List α → Std.HashSet α → List α → List α
  | [], _, bs => bs.reverse
  | a :: rest, seen, bs =>
    if seen.contains a then go rest seen bs
    else go rest (seen.insert a) (a :: bs)

private theorem eraseDupsHash_go_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (as : List α) (seen : Std.HashSet α) (bs : List α)
    (hseen : ∀ x, seen.contains x = bs.any (· == x)) :
    eraseDupsHash.go as seen bs = List.eraseDupsBy.loop (· == ·) as bs := by
  induction as generalizing seen bs with
  | nil => simp [eraseDupsHash.go, List.eraseDupsBy.loop]
  | cons a rest ih =>
    simp only [eraseDupsHash.go, List.eraseDupsBy.loop]
    have hany : (bs.any fun b => a == b) = bs.any (· == a) := by
      congr 1; funext b
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rw [hseen a, hany]
    cases hb : bs.any (· == a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      intro x
      rw [Std.HashSet.contains_insert, hseen x, List.any_cons]
    · simp only [↓reduceIte]
      exact ih seen bs hseen

theorem eraseDupsHash_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (as : List α) :
    eraseDupsHash as = as.eraseDups :=
  eraseDupsHash_go_eq as {} [] (fun _ => by simp)

/-- Runtime implementation of `Problem.allIndividuals` (`allIndividuals_eq_fast`). -/
def Problem.allIndividualsFast (p : Problem) : List Individual :=
  let tboxInds : List Individual := p.tbox.flatMap fun (q : Inclusion) => q.sub.individuals ++ q.sup.individuals
  let keyInds : List Individual := p.keys.flatMap fun (k : KeyAxiom) => k.cls.individuals
  let caInds : List Individual := p.classAssertions.flatMap fun ((a, c) : Individual × Concept) => a :: c.individuals
  let oaInds : List Individual := p.objAssertions.flatMap fun (_, a, b) => [a, b]
  let noaInds : List Individual := p.negObjAssertions.flatMap fun (_, a, b) => [a, b]
  let sameInds' : List Individual := p.sameInds.flatMap fun (a, b) => [a, b]
  let diffInds' : List Individual := p.diffInds.flatMap fun (a, b) => [a, b]
  let daInds : List Individual := p.dataAssertions.map fun (_, a, _) => a
  let ndaInds : List Individual := p.negDataAssertions.map fun (_, a, _) => a
  eraseDupsHash (p.root.individuals ++ tboxInds ++ keyInds ++ caInds ++ oaInds ++ noaInds ++
    sameInds' ++ diffInds' ++ daInds ++ ndaInds)

@[csimp] theorem Problem.allIndividuals_eq_fast :
    @Problem.allIndividuals = @Problem.allIndividualsFast := by
  funext p
  simp only [Problem.allIndividuals, Problem.allIndividualsFast, eraseDupsHash_eq]

def Problem.nominals (p : Problem) : List IRI :=
  p.allIndividuals.filterMap fun | .named a => some a | .anonymous _ _ => none

def Problem.anons (p : Problem) : List (String × String) :=
  p.allIndividuals.filterMap fun | .anonymous doc lid => some (doc, lid) | .named _ => none

def Concept.countedRoles : Concept → List OrientedRole
  | .top | .bottom | .lit _ _ | .nom _ _
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _
  | .dataMin _ _ _ | .dataMax _ _ _ => []
  | .self r _ => [r]
  | .conj a b | .disj a b => a.countedRoles ++ b.countedRoles
  | .some _ c | .all _ c => c.countedRoles
  | .min _ r c | .max _ r c => r :: c.countedRoles

def Problem.simpleRoles (p : Problem) : List OrientedRole :=
  let tboxCounted : List OrientedRole := p.tbox.flatMap fun (q : Inclusion) => q.sub.countedRoles ++ q.sup.countedRoles
  let keyCounted : List OrientedRole := p.keys.flatMap fun (k : KeyAxiom) => k.cls.countedRoles
  let caCounted : List OrientedRole := p.classAssertions.flatMap fun ((_, c) : Individual × Concept) => c.countedRoles
  let namedSimple : List IRI := p.chars.irreflexive ++ p.chars.asymmetric
  let disjSimple : List OrientedRole := p.chars.disjoint.flatMap fun (r, s) => [r, s]
  (p.root.countedRoles ++ tboxCounted ++ keyCounted ++ caCounted ++
    namedSimple.map (·, false) ++ disjSimple).eraseDups

def Problem.checkSimple (p : Problem) : Bool :=
  let closed := roleClosure p.rules
  p.simpleRoles.all fun r => (RoleChains.SimpleRoles.firstComposite closed p.chains r).isNone

end Sabrina.OWL2.SROIQD
