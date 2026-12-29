import Sabrina.Semantics.SROIQD.Semantics
import Sabrina.Semantics.SROIQD.ConceptHash
import Sabrina.Frontend.Preprocess.PackedIndex
import Sabrina.Logics.RoleChains.Model
import Sabrina.Logics.RoleChains.Regularity
import Proofs.Logics.RoleChains.Model
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.SROIQD.Semantics

/-! Verified OWL 2 DL normalization from `Sabrina.OWL2.Ontology` to
    `Sabrina.OWL2.SROIQD.Problem` with two-way model preservation,
    acyclic `DatatypeDefinition` unfolding, `ObjectInverseOf` support,
    data property hierarchy & disjointness, anonymous individuals,
    global restriction validation, and query-service reductions. -/

namespace Sabrina.OWL2.Normalize

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype)
open Sabrina.OWL2.DataRanges (lowerSmallRanges)
open Sabrina.ALC (OrientedRole InclusionVerdict)

def toOriented : ObjectProperty → OrientedRole
  | .named r => (r, false)
  | .inverse r => (r, true)

def objPropName : ObjectProperty → IRI
  | .named r => r
  | .inverse r => r

theorem oriented_iff (i : Interpretation dm) (r : ObjectProperty) (x y : i.Object) :
    objectHolds i r x y ↔ holdsOriented i (toOriented r) x y := by
  cases r <;> rfl

def normalizeChain (rs : List ObjectProperty) (head : ObjectProperty) :
    RoleChains.Chain :=
  let body := rs.map toOriented
  match head with
  | .named r => ⟨body, r⟩
  | .inverse r => ⟨RoleChains.TransitivePaths.flipWord body, r⟩

private theorem mappedOrientedPath (i : Interpretation dm)
    (rs : List ObjectProperty) (x y : i.Object) :
    rolePath i rs x y ↔ objPath i (rs.map toOriented) x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, rolePath, objPath, oriented_iff, ih]

private theorem normalizeChain_iff (i : Interpretation dm)
    (rs : List ObjectProperty) (s : ObjectProperty) :
    axiomHolds i (.subObjectPropertyChain rs s) ↔
      ∀ x y, objPath i (normalizeChain rs s).body x y →
        i.objectProperties (normalizeChain rs s).head x y := by
  cases s with
  | named r =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (mappedOrientedPath i rs x y) Iff.rfl
  | inverse r =>
    constructor
    · intro h x y hp
      exact h y x ((mappedOrientedPath i rs y x).mpr ((objPath_flip_iff i _ y x).mp hp))
    · intro h x y hp
      exact h y x (objPath_flip ((mappedOrientedPath i rs x y).mp hp))

def normClassExpr : ClassExpr → Concept
  | .named c =>
    if c == thing then .top
    else if c == nothing then .bottom
    else .lit c true
  | .complement c => (normClassExpr c).dual
  | .intersection a b => .conj (normClassExpr a) (normClassExpr b)
  | .union a b => .disj (normClassExpr a) (normClassExpr b)
  | .oneOf inds => Concept.oneOf inds
  | .objectSome r c => .some (toOriented r) (normClassExpr c)
  | .objectAll r c => .all (toOriented r) (normClassExpr c)
  | .objectValue r a => .hasValue (toOriented r) a
  | .objectSelf r => .self (toOriented r) true
  | .objectMin n r c => .min n (toOriented r) (normClassExpr c)
  | .objectMax n r c => .max n (toOriented r) (normClassExpr c)
  | .objectExact n r c => .exact n (toOriented r) (normClassExpr c)
  | .dataSome dp d => .dataSome dp (lowerSmallRanges d).1
  | .dataAll dp d => .dataAll dp (lowerSmallRanges d).1
  | .dataValue dp l => .dataValue dp l true
  | .dataMin n dp d => .dataMin n dp (lowerSmallRanges d).1
  | .dataMax n dp d => .dataMax n dp (lowerSmallRanges d).1
  | .dataExact n dp d => .dataExact n dp (lowerSmallRanges d).1

private theorem disjPairs_holds_iff (i : Interpretation dm) (x : i.Object) :
    ∀ cs : List Concept,
      (∃ c ∈ Concept.disjPairs cs, SROIQD.holds i x c) ↔ (∃ c ∈ cs, SROIQD.holds i x c)
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: rest => by
    have ih := disjPairs_holds_iff i x rest
    simp only [Concept.disjPairs, List.mem_cons, exists_eq_or_imp, SROIQD.holds]
    rw [ih, or_assoc]

private theorem foldl_disj_holds_iff (i : Interpretation dm) (x : i.Object) :
    ∀ (cs : List Concept) (acc : Concept),
      SROIQD.holds i x (cs.foldl .disj acc) ↔
        SROIQD.holds i x acc ∨ ∃ c ∈ cs, SROIQD.holds i x c
  | [], acc => by simp
  | c :: rest, acc => by
    rw [List.foldl_cons, foldl_disj_holds_iff i x rest (.disj acc c)]
    simp only [SROIQD.holds, List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem disjBalancedAux_holds_iff (i : Interpretation dm) (x : i.Object) :
    ∀ (fuel : Nat) (cs : List Concept),
      SROIQD.holds i x (Concept.disjBalancedAux fuel cs) ↔ (∃ c ∈ cs, SROIQD.holds i x c)
  | _, [] => by simp [Concept.disjBalancedAux, SROIQD.holds]
  | _, [c] => by simp [Concept.disjBalancedAux]
  | 0, c :: c2 :: rest => by
    simp only [Concept.disjBalancedAux]
    rw [foldl_disj_holds_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
  | fuel + 1, c :: c2 :: rest => by
    simp only [Concept.disjBalancedAux]
    exact (disjBalancedAux_holds_iff i x fuel (Concept.disjPairs (c :: c2 :: rest))).trans
      (disjPairs_holds_iff i x (c :: c2 :: rest))

private theorem oneOfRight_holds_iff (i : Interpretation dm) (x : i.Object)
    (inds : List Individual) :
    (∃ a ∈ inds, i.individuals a = x) ↔ SROIQD.holds i x (Concept.oneOfRight inds) := by
  induction inds with
  | nil => simp [Concept.oneOfRight, SROIQD.holds]
  | cons ind tail ih =>
    cases tail with
    | nil =>
      simp only [Concept.oneOfRight, SROIQD.holds, List.mem_singleton, exists_eq_left]
      exact eq_comm
    | cons ind2 tail2 =>
      simp only [Concept.oneOfRight, SROIQD.holds, List.mem_cons, exists_eq_or_imp] at ih ⊢
      exact or_congr eq_comm ih

private theorem oneOf_holds_iff (i : Interpretation dm) (x : i.Object)
    (inds : List Individual) :
    (∃ a ∈ inds, i.individuals a = x) ↔ SROIQD.holds i x (Concept.oneOf inds) := by
  unfold Concept.oneOf
  split
  · exact oneOfRight_holds_iff i x inds
  · rw [disjBalancedAux_holds_iff]
    constructor
    · rintro ⟨a, ha, hax⟩
      exact ⟨.nom a true, List.mem_map.mpr ⟨a, ha, rfl⟩, hax.symm⟩
    · rintro ⟨c, hc, hholds⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact ⟨a, ha, hholds.symm⟩

section Lowering

variable {dm : DatatypeMap}
variable (lower : ∀ (d : DataRange) (i : Interpretation dm) (y : i.Data),
  dataHolds i y (lowerSmallRanges d).1 ↔ dataHolds i y d)

include lower in
private theorem atLeast_lowerSmallRanges (i : Interpretation dm)
    (x : i.Object) (dp : IRI) (d : DataRange) (n : Nat) :
    AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y d) ↔
      AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y (lowerSmallRanges d).1) := by
  constructor
  · rintro ⟨xs, hl, hn, hp⟩
    exact ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (lower d i y).mpr (hp y hy).2⟩⟩
  · rintro ⟨xs, hl, hn, hp⟩
    exact ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (lower d i y).mp (hp y hy).2⟩⟩

include lower in
theorem normClassExpr_iff_with (i : Interpretation dm) (x : i.Object) (c : ClassExpr) :
    classHolds i x c ↔ SROIQD.holds i x (normClassExpr c) := by
  induction c generalizing x with
  | named s =>
    simp only [normClassExpr]
    by_cases h1 : s = thing
    · subst h1; simp [classHolds, SROIQD.holds, i.thingExt x]
    · by_cases h2 : s = nothing
      · subst h2; simp [h1, classHolds, SROIQD.holds, i.nothingExt x]
      · simp [h1, h2, classHolds, SROIQD.holds]
  | complement body ih =>
    simp only [normClassExpr, holds_dual, ← ih x]; rfl
  | intersection a b ha hb => exact and_congr (ha x) (hb x)
  | union a b ha hb => exact or_congr (ha x) (hb x)
  | oneOf inds => exact oneOf_holds_iff i x inds
  | objectSome r body ih =>
    simp only [normClassExpr, classHolds, SROIQD.holds, oriented_iff]
    exact exists_congr fun y => and_congr Iff.rfl (ih y)
  | objectAll r body ih =>
    simp only [normClassExpr, classHolds, SROIQD.holds, oriented_iff]
    exact forall_congr' fun y => imp_congr Iff.rfl (ih y)
  | objectValue r ind =>
    simp only [normClassExpr, classHolds, Concept.hasValue, SROIQD.holds, oriented_iff]
    exact ⟨fun hr => ⟨i.individuals ind, hr, rfl⟩, fun ⟨y, hr, hy⟩ => hy ▸ hr⟩
  | objectSelf r =>
    simp only [normClassExpr, classHolds, SROIQD.holds, oriented_iff]
  | objectMin n r body ih =>
    simp only [normClassExpr, classHolds, SROIQD.holds, oriented_iff]
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y).mpr (hp y hy).2⟩⟩⟩
  | objectMax n r body ih =>
    simp only [normClassExpr, classHolds, SROIQD.holds, oriented_iff]
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y).mpr (hp y hy).2⟩⟩⟩
  | objectExact n r body ih =>
    simp only [normClassExpr, classHolds, Exactly, Concept.exact, SROIQD.holds, oriented_iff]
    have hAt : ∀ k, AtLeast k (fun y => holdsOriented i (toOriented r) x y ∧ classHolds i y body) ↔
        AtLeast k (fun y => holdsOriented i (toOriented r) x y ∧ SROIQD.holds i y (normClassExpr body)) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    exact exists_congr fun y => and_congr Iff.rfl (lower d i y).symm
  | dataAll dp d =>
    exact forall_congr' fun y => imp_congr Iff.rfl (lower d i y).symm
  | dataValue _ _ => rfl
  | dataMin n dp d => exact atLeast_lowerSmallRanges lower i x dp d n
  | dataMax n dp d => exact not_congr (atLeast_lowerSmallRanges lower i x dp d (n + 1))
  | dataExact n dp d =>
    exact and_congr (atLeast_lowerSmallRanges lower i x dp d n)
      (not_congr (atLeast_lowerSmallRanges lower i x dp d (n + 1)))

def allPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ allPairs xs

private theorem pairwise_iff_allPairs {α : Type} {R : α → α → Prop} (xs : List α) :
    xs.Pairwise R ↔ ∀ p ∈ allPairs xs, R p.1 p.2 := by
  induction xs with
  | nil => simp [allPairs]
  | cons a tail ih =>
    simp only [List.pairwise_cons, allPairs, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨ha, htail⟩ p hp
      rcases hp with ⟨b, hb, rfl⟩ | hp
      · exact ha b hb
      · exact ih.mp htail p hp
    · intro h
      exact ⟨fun b hb => h (a, b) (Or.inl ⟨b, hb, rfl⟩),
             ih.mpr fun p hp => h p (Or.inr hp)⟩

def uniteConcepts (cs : List Concept) : Concept :=
  cs.foldr Concept.disj .bottom

private theorem holds_uniteConcepts (i : Interpretation dm) (x : i.Object)
    (cs : List Concept) :
    SROIQD.holds i x (uniteConcepts cs) ↔ ∃ c ∈ cs, SROIQD.holds i x c := by
  induction cs with
  | nil => simp [uniteConcepts, SROIQD.holds]
  | cons a tail ih =>
    simp only [uniteConcepts, List.foldr_cons, SROIQD.holds, List.mem_cons, exists_eq_or_imp]
    exact or_congr Iff.rfl ih

/-- Add one OWL 2 `Axiom` into an `SROIQD.Problem`. Datatype definitions are
    handled by `normalizeWithDefs`. A property chain must have at least two steps. -/
def addAxiom (p : Problem) : Axiom → Option Problem
  | .subClassOf a b =>
    some { p with tbox := ⟨normClassExpr a, normClassExpr b⟩ :: p.tbox }
  | .equivalentClasses cs =>
    let ncs := cs.map normClassExpr
    let incs := (allPairs ncs).flatMap fun (a, b) => [⟨a, b⟩, ⟨b, a⟩]
    some { p with tbox := incs ++ p.tbox }
  | .disjointClasses cs =>
    let ncs := cs.map normClassExpr
    let incs := (allPairs ncs).map fun (a, b) => ⟨.conj a b, .bottom⟩
    some { p with tbox := incs ++ p.tbox }
  | .disjointUnion h cs =>
    let nh := normClassExpr (.named h)
    let ncs := cs.map normClassExpr
    let cover : Inclusion := ⟨nh, uniteConcepts ncs⟩
    let subs : List Inclusion := ncs.map fun c => ⟨c, nh⟩
    let disjs : List Inclusion := (allPairs ncs).map fun (a, b) => ⟨.conj a b, .bottom⟩
    some { p with tbox := cover :: subs ++ disjs ++ p.tbox }
  | .subObjectProperty r s =>
    if objPropName s == topObjectProperty || objPropName r == bottomObjectProperty then
      some p
    else
      some { p with rules := (toOriented r, toOriented s) :: p.rules }
  | .subObjectPropertyChain rs h =>
    if rs.length < 2 then none
    else some { p with chains := normalizeChain rs h :: p.chains }
  | .equivalentObjectProperties rs =>
    let pairs := (allPairs rs).flatMap fun (r, s) =>
      [(toOriented r, toOriented s), (toOriented s, toOriented r)]
    some { p with rules := pairs ++ p.rules }
  | .disjointObjectProperties rs =>
    let pairs := (allPairs rs).map fun (r, s) => (toOriented r, toOriented s)
    some { p with chars := { p.chars with disjoint := pairs ++ p.chars.disjoint } }
  | .inverseObjectProperties r s =>
    some { p with rules := (toOriented r, toOriented s.converse) ::
                           (toOriented s.converse, toOriented r) :: p.rules }
  | .objectPropertyDomain r c =>
    some { p with tbox := ⟨.some (toOriented r) .top, normClassExpr c⟩ :: p.tbox }
  | .objectPropertyRange r c =>
    some { p with tbox := ⟨.top, .all (toOriented r) (normClassExpr c)⟩ :: p.tbox }
  | .functionalObjectProperty r =>
    some { p with tbox := ⟨.top, .max 1 (toOriented r) .top⟩ :: p.tbox }
  | .inverseFunctionalObjectProperty r =>
    some { p with tbox := ⟨.top, .max 1 (toOriented r.converse) .top⟩ :: p.tbox }
  | .reflexiveObjectProperty r =>
    some { p with chars := { p.chars with reflexive := objPropName r :: p.chars.reflexive } }
  | .irreflexiveObjectProperty r =>
    some { p with chars := { p.chars with irreflexive := objPropName r :: p.chars.irreflexive } }
  | .symmetricObjectProperty r =>
    let rn := objPropName r
    some { p with rules := ((rn, true), (rn, false)) :: p.rules }
  | .asymmetricObjectProperty r =>
    some { p with chars := { p.chars with asymmetric := objPropName r :: p.chars.asymmetric } }
  | .transitiveObjectProperty r =>
    let rn := objPropName r
    some { p with chains := RoleChains.Chain.named [rn, rn] rn :: p.chains }
  | .subDataProperty r s =>
    if s == topDataProperty || r == bottomDataProperty then
      some p
    else
      some { p with subData := (r, s) :: p.subData }
  | .equivalentDataProperties rs =>
    let pairs := (allPairs rs).flatMap fun (r, s) => [(r, s), (s, r)]
    some { p with subData := pairs ++ p.subData }
  | .disjointDataProperties rs =>
    some { p with disjointData := allPairs rs ++ p.disjointData }
  | .dataPropertyDomain dp c =>
    some { p with tbox := ⟨.dataSome dp (.datatype literalDatatype), normClassExpr c⟩ :: p.tbox }
  | .dataPropertyRange dp d =>
    some { p with dataRanges := (dp, (lowerSmallRanges d).1) :: p.dataRanges }
  | .functionalDataProperty dp =>
    some { p with funcData := dp :: p.funcData }
  | .datatypeDefinition _ _ => none
  | .hasKey c rs ds =>
    some { p with keys := ⟨normClassExpr c, rs.map toOriented, ds⟩ :: p.keys }
  | .sameIndividuals inds =>
    some { p with sameInds := allPairs inds ++ p.sameInds }
  | .differentIndividuals inds =>
    some { p with diffInds := allPairs inds ++ p.diffInds }
  | .classAssertion c a =>
    some { p with classAssertions := (a, normClassExpr c) :: p.classAssertions }
  | .objectAssertion (.named r) a b =>
    some { p with objAssertions := (r, a, b) :: p.objAssertions }
  | .objectAssertion (.inverse r) a b =>
    some { p with objAssertions := (r, b, a) :: p.objAssertions }
  | .negativeObjectAssertion (.named r) a b =>
    some { p with negObjAssertions := (r, a, b) :: p.negObjAssertions }
  | .negativeObjectAssertion (.inverse r) a b =>
    some { p with negObjAssertions := (r, b, a) :: p.negObjAssertions }
  | .dataAssertion dp a l =>
    some { p with dataAssertions := (dp, a, l) :: p.dataAssertions }
  | .negativeDataAssertion dp a l =>
    some { p with negDataAssertions := (dp, a, l) :: p.negDataAssertions }

def normalize (o : Ontology) : Option Problem :=
  o.foldlM addAxiom {}

private theorem eq_allPairs_iff {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (_hsym : ∀ x y, R x y → R y x) (xs : List α) :
    (∀ a ∈ xs, ∀ b ∈ xs, R a b) ↔ ∀ p ∈ allPairs xs, R p.1 p.2 ∧ R p.2 p.1 := by
  induction xs with
  | nil => simp [allPairs]
  | cons x tail ih =>
    simp only [allPairs, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · intro h p hp
      rcases hp with ⟨b, hb, rfl⟩ | hp
      · exact ⟨h x (Or.inl rfl) b (Or.inr hb), h b (Or.inr hb) x (Or.inl rfl)⟩
      · exact ih.mp (fun a ha b hb => h a (Or.inr ha) b (Or.inr hb)) p hp
    · intro h a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hrefl _
      · exact (h (_, b) (Or.inl ⟨b, hb, rfl⟩)).1
      · exact (h (_, a) (Or.inl ⟨a, ha, rfl⟩)).2
      · exact ih.mpr (fun p hp => h p (Or.inr hp)) a ha b hb

include lower in
theorem addAxiom_models_iff_with (i : Interpretation dm) (p p' : Problem) (ax : Axiom)
    (h : addAxiom p ax = some p') :
    p'.Models i ↔ axiomHolds i ax ∧ p.Models i := by
  cases ax with
  | subClassOf a b =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x hx => (normClassExpr_iff_with lower i x b).mpr (hm.tbox _ (List.mem_cons_self ..) x ((normClassExpr_iff_with lower i x a).mp hx)),
        ⟨fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq), hm.rules, hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (normClassExpr_iff_with lower i x b).mp (hax x ((normClassExpr_iff_with lower i x a).mpr hx))
      · exact hm.tbox q hq x hx
  | equivalentClasses cs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have heq_iff : (∀ (q : Inclusion), q ∈ (allPairs (cs.map normClassExpr)).flatMap (fun (a, b) => [⟨a, b⟩, ⟨b, a⟩]) →
        ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup) ↔
        ∀ a ∈ cs, ∀ b ∈ cs, ∀ x, classHolds i x a ↔ classHolds i x b := by
      have h1 : (∀ (q : Inclusion), q ∈ (allPairs (cs.map normClassExpr)).flatMap (fun (a, b) => [⟨a, b⟩, ⟨b, a⟩]) →
          ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup) ↔
          ∀ pr ∈ allPairs (cs.map normClassExpr), (∀ x, SROIQD.holds i x pr.1 ↔ SROIQD.holds i x pr.2) ∧
                              (∀ x, SROIQD.holds i x pr.2 ↔ SROIQD.holds i x pr.1) := by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hall pr hpr
          have hlr := hall ⟨pr.1, pr.2⟩ ⟨pr, hpr, Or.inl rfl⟩
          have hrl := hall ⟨pr.2, pr.1⟩ ⟨pr, hpr, Or.inr rfl⟩
          exact ⟨fun x => ⟨hlr x, hrl x⟩, fun x => ⟨hrl x, hlr x⟩⟩
        · rintro hall q ⟨pr, hpr, rfl | rfl⟩ x hx
          · exact ((hall pr hpr).1 x).mp hx
          · exact ((hall pr hpr).1 x).mpr hx
      rw [h1, ← eq_allPairs_iff (R := fun a b => ∀ x, SROIQD.holds i x a ↔ SROIQD.holds i x b)
        (fun _ _ => Iff.rfl) (fun _ _ h x => (h x).symm)]
      constructor
      · intro hall a ha b hb' x
        exact (normClassExpr_iff_with lower i x a).trans
          ((hall _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb') x).trans
            (normClassExpr_iff_with lower i x b).symm)
      · intro hall na hna nb hnb x
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hna
        obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hnb
        exact (normClassExpr_iff_with lower i x a).symm.trans ((hall a ha b hb' x).trans (normClassExpr_iff_with lower i x b))
    constructor
    · intro hmod
      refine ⟨heq_iff.mp (fun q hq => hmod.tbox q (List.mem_append_left _ hq)),
        ⟨fun q hq => hmod.tbox q (List.mem_append_right _ hq), hmod.rules, hmod.chains,
         hmod.reflexive, hmod.irreflexive, hmod.asymmetric, hmod.disjoint, hmod.subData,
         hmod.disjointData, hmod.funcData, hmod.dataRanges, hmod.keys, hmod.classAssertions,
         hmod.objAssertions, hmod.negObjAssertions, hmod.sameInds, hmod.diffInds,
         hmod.dataAssertions, hmod.negDataAssertions⟩⟩
    · rintro ⟨hax, hmod⟩
      refine ⟨fun q hq => (List.mem_append.mp hq).elim (heq_iff.mpr hax q) (hmod.tbox q),
        hmod.rules, hmod.chains, hmod.reflexive, hmod.irreflexive, hmod.asymmetric,
        hmod.disjoint, hmod.subData, hmod.disjointData, hmod.funcData, hmod.dataRanges,
        hmod.keys, hmod.classAssertions, hmod.objAssertions, hmod.negObjAssertions,
        hmod.sameInds, hmod.diffInds, hmod.dataAssertions, hmod.negDataAssertions⟩
  | disjointClasses cs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have hdisj : (∀ (q : Inclusion), q ∈ (allPairs (cs.map normClassExpr)).map (fun (a, b) => ⟨.conj a b, .bottom⟩) →
        ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup) ↔
        cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) := by
      have hp : cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) ↔
          (cs.map normClassExpr).Pairwise (fun a b => ∀ x, ¬ (SROIQD.holds i x a ∧ SROIQD.holds i x b)) := by
        rw [List.pairwise_map]
        exact ⟨fun h => h.imp fun h1 x ⟨ha, hb⟩ => h1 x ⟨(normClassExpr_iff_with lower i x _).mpr ha, (normClassExpr_iff_with lower i x _).mpr hb⟩,
               fun h => h.imp fun h1 x ⟨ha, hb⟩ => h1 x ⟨(normClassExpr_iff_with lower i x _).mp ha, (normClassExpr_iff_with lower i x _).mp hb⟩⟩
      rw [hp, pairwise_iff_allPairs]
      simp only [List.mem_map]
      exact ⟨fun hall pr hpr x hboth => hall ⟨.conj pr.1 pr.2, .bottom⟩ ⟨pr, hpr, rfl⟩ x hboth,
             fun hall _ ⟨pr, hpr, hq⟩ x hboth => by subst hq; exact hall pr hpr x hboth⟩
    constructor
    · intro hmod
      refine ⟨hdisj.mp (fun q hq => hmod.tbox q (List.mem_append_left _ hq)),
        ⟨fun q hq => hmod.tbox q (List.mem_append_right _ hq), hmod.rules, hmod.chains,
         hmod.reflexive, hmod.irreflexive, hmod.asymmetric, hmod.disjoint, hmod.subData,
         hmod.disjointData, hmod.funcData, hmod.dataRanges, hmod.keys, hmod.classAssertions,
         hmod.objAssertions, hmod.negObjAssertions, hmod.sameInds, hmod.diffInds,
         hmod.dataAssertions, hmod.negDataAssertions⟩⟩
    · rintro ⟨hax, hmod⟩
      refine ⟨fun q hq => (List.mem_append.mp hq).elim (hdisj.mpr hax q) (hmod.tbox q),
        hmod.rules, hmod.chains, hmod.reflexive, hmod.irreflexive, hmod.asymmetric,
        hmod.disjoint, hmod.subData, hmod.disjointData, hmod.funcData, hmod.dataRanges,
        hmod.keys, hmod.classAssertions, hmod.objAssertions, hmod.negObjAssertions,
        hmod.sameInds, hmod.diffInds, hmod.dataAssertions, hmod.negDataAssertions⟩
  | disjointUnion head cs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have hhead : ∀ x, i.classes head x ↔ SROIQD.holds i x (normClassExpr (.named head)) :=
      fun x => normClassExpr_iff_with lower i x (.named head)
    have hdisj : (∀ (q : Inclusion), q ∈ (allPairs (cs.map normClassExpr)).map (fun (a, b) => ⟨.conj a b, .bottom⟩) →
        ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup) ↔
        cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) := by
      have hp : cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) ↔
          (cs.map normClassExpr).Pairwise (fun a b => ∀ x, ¬ (SROIQD.holds i x a ∧ SROIQD.holds i x b)) := by
        rw [List.pairwise_map]
        exact ⟨fun h => h.imp fun h1 x ⟨ha, hb⟩ => h1 x ⟨(normClassExpr_iff_with lower i x _).mpr ha, (normClassExpr_iff_with lower i x _).mpr hb⟩,
               fun h => h.imp fun h1 x ⟨ha, hb⟩ => h1 x ⟨(normClassExpr_iff_with lower i x _).mp ha, (normClassExpr_iff_with lower i x _).mp hb⟩⟩
      rw [hp, pairwise_iff_allPairs]
      simp only [List.mem_map]
      exact ⟨fun hall pr hpr x hboth => hall ⟨.conj pr.1 pr.2, .bottom⟩ ⟨pr, hpr, rfl⟩ x hboth,
             fun hall _ ⟨pr, hpr, hq⟩ x hboth => by subst hq; exact hall pr hpr x hboth⟩
    constructor
    · intro hmod
      have hcov := hmod.tbox ⟨normClassExpr (.named head), uniteConcepts (cs.map normClassExpr)⟩ (by simp)
      have hsubs : ∀ q ∈ (cs.map normClassExpr).map (fun c => (⟨c, normClassExpr (.named head)⟩ : Inclusion)),
          ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup :=
        fun q hq => hmod.tbox q (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hq)))
      have hds : ∀ q ∈ (allPairs (cs.map normClassExpr)).map (fun (a, b) => (⟨.conj a b, .bottom⟩ : Inclusion)),
          ∀ x, SROIQD.holds i x q.sub → SROIQD.holds i x q.sup :=
        fun q hq => hmod.tbox q (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hq)))
      refine ⟨⟨fun x => ⟨fun hx => by
          obtain ⟨nc, hnc, hhold⟩ := (holds_uniteConcepts i x _).mp (hcov x ((hhead x).mp hx))
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hnc
          exact ⟨c, hc, (normClassExpr_iff_with lower i x c).mpr hhold⟩,
        fun ⟨c, hc, hcx⟩ => (hhead x).mpr <|
          hsubs ⟨normClassExpr c, normClassExpr (.named head)⟩
            (List.mem_map_of_mem (List.mem_map_of_mem hc)) x
            ((normClassExpr_iff_with lower i x c).mp hcx)⟩,
        hdisj.mp hds⟩,
        ⟨fun q hq => hmod.tbox q (by simp [hq]), hmod.rules, hmod.chains,
         hmod.reflexive, hmod.irreflexive, hmod.asymmetric, hmod.disjoint, hmod.subData,
         hmod.disjointData, hmod.funcData, hmod.dataRanges, hmod.keys, hmod.classAssertions,
         hmod.objAssertions, hmod.negObjAssertions, hmod.sameInds, hmod.diffInds,
         hmod.dataAssertions, hmod.negDataAssertions⟩⟩
    · rintro ⟨⟨hunion, hpair⟩, hmod⟩
      refine ⟨?_, hmod.rules, hmod.chains, hmod.reflexive, hmod.irreflexive, hmod.asymmetric,
        hmod.disjoint, hmod.subData, hmod.disjointData, hmod.funcData, hmod.dataRanges,
        hmod.keys, hmod.classAssertions, hmod.objAssertions, hmod.negObjAssertions,
        hmod.sameInds, hmod.diffInds, hmod.dataAssertions, hmod.negDataAssertions⟩
      intro q hq x hx
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hq
      rcases hq with ((rfl | ⟨nc, ⟨c, hc, rfl⟩, rfl⟩) | ⟨pr, hpr, rfl⟩) | hq
      · obtain ⟨c, hc, hcx⟩ := (hunion x).mp ((hhead x).mpr hx)
        exact (holds_uniteConcepts i x _).mpr ⟨normClassExpr c, List.mem_map_of_mem hc, (normClassExpr_iff_with lower i x c).mp hcx⟩
      · exact (hhead x).mp ((hunion x).mpr ⟨c, hc, (normClassExpr_iff_with lower i x c).mpr hx⟩)
      · exact hdisj.mpr hpair _ (List.mem_map_of_mem hpr) x hx
      · exact hmod.tbox q hq x hx
  | subObjectProperty r s =>
    simp only [addAxiom] at h
    split at h
    · rename_i htaut
      simp only [Option.some.injEq] at h; subst h
      have hax : axiomHolds i (.subObjectProperty r s) := by
        intro x y hxy
        rcases Bool.or_eq_true_iff.mp htaut with hs | hr
        · have hs' := beq_iff_eq.mp hs
          cases s with
          | named sn => simp only [objPropName] at hs'; subst hs'; exact i.topObjectExt x y
          | inverse sn => simp only [objPropName] at hs'; subst hs'; exact i.topObjectExt y x
        · have hr' := beq_iff_eq.mp hr
          cases r with
          | named rn => simp only [objPropName] at hr'; subst hr'; exact (i.bottomObjectExt x y hxy).elim
          | inverse rn => simp only [objPropName] at hr'; subst hr'; exact (i.bottomObjectExt y x hxy).elim
      exact ⟨fun hm => ⟨hax, hm⟩, fun ⟨_, hm⟩ => hm⟩
    · simp only [Option.some.injEq] at h; subst h
      constructor
      · intro hm
        refine ⟨fun x y hxy => (oriented_iff i s x y).mpr (hm.rules _ (List.mem_cons_self ..) x y ((oriented_iff i r x y).mp hxy)),
          ⟨hm.tbox, fun rs hrs => hm.rules rs (List.mem_cons_of_mem _ hrs), hm.chains, hm.reflexive,
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
      · rintro ⟨hax, hm⟩
        refine ⟨hm.tbox, ?_, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
          hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
          hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
          hm.negDataAssertions⟩
        intro rs hrs x y hxy
        rcases List.mem_cons.mp hrs with rfl | hrs
        · exact (oriented_iff i s x y).mp (hax x y ((oriented_iff i r x y).mpr hxy))
        · exact hm.rules rs hrs x y hxy
  | subObjectPropertyChain rs s =>
    simp only [addAxiom] at h
    split at h
    · contradiction
    · simp only [Option.some.injEq] at h; subst h
      constructor
      · intro hm
        exact ⟨(normalizeChain_iff i rs s).mpr (hm.chains _ (List.mem_cons_self ..)),
          ⟨hm.tbox, hm.rules, fun c hc => hm.chains c (List.mem_cons_of_mem _ hc), hm.reflexive,
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
      · rintro ⟨hax, hm⟩
        refine ⟨hm.tbox, hm.rules, ?_, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
          hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
          hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
          hm.negDataAssertions⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact (normalizeChain_iff i rs s).mp hax
        · exact hm.chains c hc
  | equivalentObjectProperties rs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have heq_iff : (∀ e ∈ (allPairs rs).flatMap (fun (r, s) => [(toOriented r, toOriented s), (toOriented s, toOriented r)]),
        ∀ x y, holdsOriented i e.1 x y → holdsOriented i e.2 x y) ↔
        ∀ r ∈ rs, ∀ s ∈ rs, ∀ x y, objectHolds i r x y ↔ objectHolds i s x y := by
      have h1 : (∀ e ∈ (allPairs rs).flatMap (fun (r, s) => [(toOriented r, toOriented s), (toOriented s, toOriented r)]),
          ∀ x y, holdsOriented i e.1 x y → holdsOriented i e.2 x y) ↔
          ∀ pr ∈ allPairs rs, (∀ x y, objectHolds i pr.1 x y ↔ objectHolds i pr.2 x y) ∧
                              (∀ x y, objectHolds i pr.2 x y ↔ objectHolds i pr.1 x y) := by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hall pr hpr
          have hlr := hall _ ⟨pr, hpr, Or.inl rfl⟩
          have hrl := hall _ ⟨pr, hpr, Or.inr rfl⟩
          have heq : ∀ x y, objectHolds i pr.1 x y ↔ objectHolds i pr.2 x y := fun x y =>
            ⟨fun h1 => (oriented_iff i pr.2 x y).mpr (hlr x y ((oriented_iff i pr.1 x y).mp h1)),
             fun h2 => (oriented_iff i pr.1 x y).mpr (hrl x y ((oriented_iff i pr.2 x y).mp h2))⟩
          exact ⟨heq, fun x y => (heq x y).symm⟩
        · rintro hall e ⟨pr, hpr, rfl | rfl⟩ x y hxy
          · exact (oriented_iff i pr.2 x y).mp (((hall pr hpr).1 x y).mp ((oriented_iff i pr.1 x y).mpr hxy))
          · exact (oriented_iff i pr.1 x y).mp (((hall pr hpr).1 x y).mpr ((oriented_iff i pr.2 x y).mpr hxy))
      rw [h1, ← eq_allPairs_iff (R := fun r s => ∀ x y, objectHolds i r x y ↔ objectHolds i s x y)
        (fun _ _ _ => Iff.rfl) (fun _ _ h x y => (h x y).symm)]
    constructor
    · intro hm
      refine ⟨heq_iff.mp (fun e he => hm.rules e (List.mem_append_left _ he)),
        ⟨hm.tbox, fun e he => hm.rules e (List.mem_append_right _ he), hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, fun e he => (List.mem_append.mp he).elim (heq_iff.mpr hax e) (hm.rules e),
        hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData,
        hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
  | disjointObjectProperties rs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have hdisj : (∀ pr ∈ (allPairs rs).map (fun (r, s) => (toOriented r, toOriented s)),
        ∀ x y, ¬ (holdsOriented i pr.1 x y ∧ holdsOriented i pr.2 x y)) ↔
        rs.Pairwise (fun r s => ∀ x y, ¬ (objectHolds i r x y ∧ objectHolds i s x y)) := by
      rw [pairwise_iff_allPairs]
      simp only [List.mem_map]
      constructor
      · intro hall pr hpr x y ⟨h1, h2⟩
        exact hall _ ⟨pr, hpr, rfl⟩ x y ⟨(oriented_iff i pr.1 x y).mp h1, (oriented_iff i pr.2 x y).mp h2⟩
      · rintro hall _ ⟨pr, hpr, rfl⟩ x y ⟨h1, h2⟩
        exact hall pr hpr x y ⟨(oriented_iff i pr.1 x y).mpr h1, (oriented_iff i pr.2 x y).mpr h2⟩
    constructor
    · intro hm
      refine ⟨hdisj.mp (fun pr hpr => hm.disjoint pr (List.mem_append_left _ hpr)),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
         fun pr hpr => hm.disjoint pr (List.mem_append_right _ hpr), hm.subData, hm.disjointData,
         hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions,
         hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
        fun pr hpr => (List.mem_append.mp hpr).elim (hdisj.mpr hax pr) (hm.disjoint pr),
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
  | inverseObjectProperties r s =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y => ⟨fun h1 => (objectHolds_converse i s x y).mp ((oriented_iff i s.converse x y).mpr
            (hm.rules _ (List.mem_cons_self ..) x y ((oriented_iff i r x y).mp h1))),
          fun h2 => (oriented_iff i r x y).mpr (hm.rules _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            x y ((oriented_iff i s.converse x y).mp ((objectHolds_converse i s x y).mpr h2)))⟩,
        ⟨hm.tbox, fun e he => hm.rules e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),
         hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData,
         hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
         hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
         hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, ?_, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro e he x y hxy
      rcases List.mem_cons.mp he with rfl | he
      · exact (oriented_iff i s.converse x y).mp ((objectHolds_converse i s x y).mpr ((hax x y).mp ((oriented_iff i r x y).mpr hxy)))
      · rcases List.mem_cons.mp he with rfl | he
        · exact (oriented_iff i r x y).mp ((hax x y).mpr ((objectHolds_converse i s x y).mp ((oriented_iff i s.converse x y).mpr hxy)))
        · exact hm.rules e he x y hxy
  | objectPropertyDomain r c =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y hxy => (normClassExpr_iff_with lower i x c).mpr
          (hm.tbox _ (List.mem_cons_self ..) x ⟨y, (oriented_iff i r x y).mp hxy, trivial⟩),
        ⟨fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq), hm.rules, hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨y, hxy, _⟩ := hx
        exact (normClassExpr_iff_with lower i x c).mp (hax x y ((oriented_iff i r x y).mpr hxy))
      · exact hm.tbox q hq x hx
  | objectPropertyRange r c =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y hxy => (normClassExpr_iff_with lower i y c).mpr
          (hm.tbox _ (List.mem_cons_self ..) x trivial y ((oriented_iff i r x y).mp hxy)),
        ⟨fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq), hm.rules, hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · intro y hxy
        exact (normClassExpr_iff_with lower i y c).mp (hax x y ((oriented_iff i r x y).mpr hxy))
      · exact hm.tbox q hq x hx
  | functionalObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y z hxy hxz => ((atMostOne_iff _).mp (hm.tbox _ (List.mem_cons_self ..) x trivial))
          y z ⟨(oriented_iff i r x y).mp hxy, trivial⟩ ⟨(oriented_iff i r x z).mp hxz, trivial⟩,
        ⟨fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq), hm.rules, hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (atMostOne_iff _).mpr fun y z hy hz =>
          hax x y z ((oriented_iff i r x y).mpr hy.1) ((oriented_iff i r x z).mpr hz.1)
      · exact hm.tbox q hq x hx
  | inverseFunctionalObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y z hyx hzx => ((atMostOne_iff _).mp (hm.tbox _ (List.mem_cons_self ..) x trivial))
          y z ⟨(oriented_iff i r.converse x y).mp ((objectHolds_converse i r x y).mpr hyx), trivial⟩
              ⟨(oriented_iff i r.converse x z).mp ((objectHolds_converse i r x z).mpr hzx), trivial⟩,
        ⟨fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq), hm.rules, hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (atMostOne_iff _).mpr fun y z hy hz =>
          hax x y z ((objectHolds_converse i r x y).mp ((oriented_iff i r.converse x y).mpr hy.1))
            ((objectHolds_converse i r x z).mp ((oriented_iff i r.converse x z).mpr hz.1))
      · exact hm.tbox q hq x hx
  | reflexiveObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    cases r with
    | named rn | inverse rn =>
      exact ⟨fun hm => ⟨hm.reflexive rn (List.mem_cons_self ..),
          ⟨hm.tbox, hm.rules, hm.chains, fun s hs => hm.reflexive s (List.mem_cons_of_mem _ hs),
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains,
          fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ hax) (hm.reflexive s),
          hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
          hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
          hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
  | irreflexiveObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    cases r with
    | named rn | inverse rn =>
      exact ⟨fun hm => ⟨hm.irreflexive rn (List.mem_cons_self ..),
          ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive,
           fun s hs => hm.irreflexive s (List.mem_cons_of_mem _ hs),
           hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges,
           hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds,
           hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive,
          fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ hax) (hm.irreflexive s),
          hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges,
          hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds,
          hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
  | symmetricObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    cases r with
    | named rn =>
      exact ⟨fun hm => ⟨fun x y hxy => hm.rules _ (List.mem_cons_self ..) y x hxy,
          ⟨hm.tbox, fun e he => hm.rules e (List.mem_cons_of_mem _ he), hm.chains, hm.reflexive,
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox,
          fun e he => (List.mem_cons.mp he).elim (fun heq x y hxy => by rw [heq] at hxy ⊢; exact hax y x hxy) (hm.rules e),
          hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData,
          hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
          hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
          hm.negDataAssertions⟩⟩
    | inverse rn =>
      exact ⟨fun hm => ⟨fun x y hxy => hm.rules _ (List.mem_cons_self ..) x y hxy,
          ⟨hm.tbox, fun e he => hm.rules e (List.mem_cons_of_mem _ he), hm.chains, hm.reflexive,
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox,
          fun e he => (List.mem_cons.mp he).elim (fun heq x y hxy => by rw [heq] at hxy ⊢; exact hax x y hxy) (hm.rules e),
          hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData,
          hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
          hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
          hm.negDataAssertions⟩⟩
  | asymmetricObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    cases r with
    | named rn =>
      exact ⟨fun hm => ⟨hm.asymmetric rn (List.mem_cons_self ..),
          ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive,
           fun s hs => hm.asymmetric s (List.mem_cons_of_mem _ hs),
           hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
           hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
           hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive,
          fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ hax) (hm.asymmetric s),
          hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
          hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
          hm.dataAssertions, hm.negDataAssertions⟩⟩
    | inverse rn =>
      exact ⟨fun hm => ⟨fun x y hxy hyx => hm.asymmetric rn (List.mem_cons_self ..) y x hxy hyx,
          ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive,
           fun s hs => hm.asymmetric s (List.mem_cons_of_mem _ hs),
           hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
           hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
           hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive,
          fun s hs => (List.mem_cons.mp hs).elim (fun e x y hxy hyx => by rw [e] at hxy hyx; exact hax y x hxy hyx) (hm.asymmetric s),
          hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
          hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
          hm.dataAssertions, hm.negDataAssertions⟩⟩
  | transitiveObjectProperty r =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    cases r with
    | named rn =>
      constructor
      · intro hm
        refine ⟨fun x y z hxy hyz => hm.chains _ (List.mem_cons_self ..) x z ⟨y, hxy, z, hyz, rfl⟩,
          ⟨hm.tbox, hm.rules, fun c hc => hm.chains c (List.mem_cons_of_mem _ hc), hm.reflexive,
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
      · rintro ⟨hax, hm⟩
        refine ⟨hm.tbox, hm.rules, ?_, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
          hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
          hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
          hm.negDataAssertions⟩
        intro c hc x z hp
        rcases List.mem_cons.mp hc with rfl | hc
        · obtain ⟨y, hxy, w, hyw, rfl⟩ := hp; exact hax x y w hxy hyw
        · exact hm.chains c hc x z hp
    | inverse rn =>
      constructor
      · intro hm
        refine ⟨fun x y z hyx hzy => hm.chains _ (List.mem_cons_self ..) z x ⟨y, hzy, x, hyx, rfl⟩,
          ⟨hm.tbox, hm.rules, fun c hc => hm.chains c (List.mem_cons_of_mem _ hc), hm.reflexive,
           hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
      · rintro ⟨hax, hm⟩
        refine ⟨hm.tbox, hm.rules, ?_, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
          hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
          hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
          hm.negDataAssertions⟩
        intro c hc x z hp
        rcases List.mem_cons.mp hc with rfl | hc
        · obtain ⟨y, hxy, w, hyw, rfl⟩ := hp; exact hax w y x hyw hxy
        · exact hm.chains c hc x z hp
  | subDataProperty r s =>
    simp only [addAxiom] at h
    split at h
    · rename_i htaut
      simp only [Option.some.injEq] at h; subst h
      have hax : axiomHolds i (.subDataProperty r s) := by
        intro x y hxy
        rcases Bool.or_eq_true_iff.mp htaut with hs | hr
        · have hs' := beq_iff_eq.mp hs; subst hs'; exact i.topDataExt x y
        · have hr' := beq_iff_eq.mp hr; subst hr'; exact (i.bottomDataExt x y hxy).elim
      exact ⟨fun hm => ⟨hax, hm⟩, fun ⟨_, hm⟩ => hm⟩
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨fun hm => ⟨hm.subData _ (List.mem_cons_self ..),
          ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
           fun pr hpr => hm.subData pr (List.mem_cons_of_mem _ hpr), hm.disjointData, hm.funcData,
           hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
          hm.disjoint, fun pr hpr => (List.mem_cons.mp hpr).elim (fun e => e ▸ hax) (hm.subData pr),
          hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions,
          hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
  | equivalentDataProperties rs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have heq_iff : (∀ e ∈ (allPairs rs).flatMap (fun (r, s) => [(r, s), (s, r)]),
        ∀ x y, i.dataProperties e.1 x y → i.dataProperties e.2 x y) ↔
        ∀ r ∈ rs, ∀ s ∈ rs, ∀ x y, i.dataProperties r x y ↔ i.dataProperties s x y := by
      have h1 : (∀ e ∈ (allPairs rs).flatMap (fun (r, s) => [(r, s), (s, r)]),
          ∀ x y, i.dataProperties e.1 x y → i.dataProperties e.2 x y) ↔
          ∀ pr ∈ allPairs rs, (∀ x y, i.dataProperties pr.1 x y ↔ i.dataProperties pr.2 x y) ∧
                              (∀ x y, i.dataProperties pr.2 x y ↔ i.dataProperties pr.1 x y) := by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hall pr hpr
          have hlr := hall _ ⟨pr, hpr, Or.inl rfl⟩
          have hrl := hall _ ⟨pr, hpr, Or.inr rfl⟩
          exact ⟨fun x y => ⟨hlr x y, hrl x y⟩, fun x y => ⟨hrl x y, hlr x y⟩⟩
        · rintro hall e ⟨pr, hpr, rfl | rfl⟩ x y hxy
          · exact ((hall pr hpr).1 x y).mp hxy
          · exact ((hall pr hpr).1 x y).mpr hxy
      rw [h1, ← eq_allPairs_iff (R := fun r s => ∀ x y, i.dataProperties r x y ↔ i.dataProperties s x y)
        (fun _ _ _ => Iff.rfl) (fun _ _ h x y => (h x y).symm)]
    constructor
    · intro hm
      refine ⟨heq_iff.mp (fun e he => hm.subData e (List.mem_append_left _ he)),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         fun e he => hm.subData e (List.mem_append_right _ he), hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        fun e he => (List.mem_append.mp he).elim (heq_iff.mpr hax e) (hm.subData e),
        hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions,
        hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩
  | disjointDataProperties rs =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have hdisj : (∀ pr ∈ allPairs rs, ∀ x y, ¬ (i.dataProperties pr.1 x y ∧ i.dataProperties pr.2 x y)) ↔
        rs.Pairwise (fun r s => ∀ x y, ¬ (i.dataProperties r x y ∧ i.dataProperties s x y)) :=
      (pairwise_iff_allPairs (R := fun r s => ∀ x y, ¬ (i.dataProperties r x y ∧ i.dataProperties s x y)) rs).symm
    constructor
    · intro hm
      refine ⟨hdisj.mp (fun pr hpr => hm.disjointData pr (List.mem_append_left _ hpr)),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, fun pr hpr => hm.disjointData pr (List.mem_append_right _ hpr), hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, fun pr hpr => (List.mem_append.mp hpr).elim (hdisj.mpr hax pr) (hm.disjointData pr),
        hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions,
        hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩
  | dataPropertyDomain dp c =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y hxy => (normClassExpr_iff_with lower i x c).mpr
            (hm.tbox _ (List.mem_cons_self ..) x ⟨y, hxy, i.literalDatatypeExt y⟩),
        ⟨fun q hq => hm.tbox q (List.mem_cons_of_mem _ hq), hm.rules, hm.chains, hm.reflexive,
         hm.irreflexive, hm.asymmetric, hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨?_, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro q hq x hx
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨y, hxy, _⟩ := hx
        exact (normClassExpr_iff_with lower i x c).mp (hax x y hxy)
      · exact hm.tbox q hq x hx
  | dataPropertyRange dp d =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    exact ⟨fun hm => ⟨fun x y hy => (lower d i y).mp
          (hm.dataRanges _ (List.mem_cons_self ..) x y hy),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData,
         fun rd hrd => hm.dataRanges rd (List.mem_cons_of_mem _ hrd), hm.keys,
         hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
         hm.dataAssertions, hm.negDataAssertions⟩⟩,
      fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
        hm.disjoint, hm.subData, hm.disjointData, hm.funcData,
        fun rd hrd => (List.mem_cons.mp hrd).elim
          (fun e => e ▸ fun x y hy => (lower d i y).mpr (hax x y hy))
          (hm.dataRanges rd), hm.keys,
        hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
        hm.dataAssertions, hm.negDataAssertions⟩⟩
  | functionalDataProperty dp =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    exact ⟨fun hm => ⟨hm.funcData _ (List.mem_cons_self ..),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, fun r hr => hm.funcData r (List.mem_cons_of_mem _ hr),
         hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
         hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
      fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
        hm.disjoint, hm.subData, hm.disjointData,
        fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hax) (hm.funcData r),
        hm.dataRanges, hm.keys, hm.classAssertions, hm.objAssertions, hm.negObjAssertions,
        hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
  | datatypeDefinition _ _ => simp [addAxiom] at h
  | hasKey c rs ds =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    constructor
    · intro hm
      refine ⟨fun x y hx hy hnx hny ho hd => hm.keys _ (List.mem_cons_self ..) x y
          ((normClassExpr_iff_with lower i x c).mp hx) ((normClassExpr_iff_with lower i y c).mp hy) hnx hny
          (by
            intro rn hrn
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrn
            obtain ⟨z, hnz, hxz, hyz⟩ := ho r hr
            exact ⟨z, hnz, (oriented_iff i r x z).mp hxz, (oriented_iff i r y z).mp hyz⟩) hd,
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData, hm.dataRanges,
         fun k hk => hm.keys k (List.mem_cons_of_mem _ hk),
         hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
         hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, ?_, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
        hm.negDataAssertions⟩
      intro k hk x y hx hy hnx hny ho hd
      rcases List.mem_cons.mp hk with rfl | hk
      · refine hax x y ((normClassExpr_iff_with lower i x c).mpr hx) ((normClassExpr_iff_with lower i y c).mpr hy)
          hnx hny ?_ hd
        intro r hr'
        obtain ⟨z, hnz, hxz, hyz⟩ := ho (toOriented r) (List.mem_map_of_mem hr')
        exact ⟨z, hnz, (oriented_iff i r x z).mpr hxz, (oriented_iff i r y z).mpr hyz⟩
      · exact hm.keys k hk x y hx hy hnx hny ho hd
  | sameIndividuals inds =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have hsame : (∀ pr ∈ allPairs inds, i.individuals pr.1 = i.individuals pr.2) ↔
        ∀ a ∈ inds, ∀ b ∈ inds, i.individuals a = i.individuals b := by
      have h1 := eq_allPairs_iff (R := fun a b => i.individuals a = i.individuals b)
        (fun _ => rfl) (fun _ _ e => e.symm) inds
      exact ⟨fun hall => h1.mpr fun p hp => ⟨hall p hp, (hall p hp).symm⟩,
             fun hall p hp => (h1.mp hall p hp).1⟩
    constructor
    · intro hm
      refine ⟨hsame.mp (fun pr hpr => hm.sameInds pr (List.mem_append_left _ hpr)),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
         hm.objAssertions, hm.negObjAssertions,
         fun pr hpr => hm.sameInds pr (List.mem_append_right _ hpr),
         hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions,
        fun pr hpr => (List.mem_append.mp hpr).elim (hsame.mpr hax pr) (hm.sameInds pr),
        hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩
  | differentIndividuals inds =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    have hdiff : (∀ pr ∈ allPairs inds, i.individuals pr.1 ≠ i.individuals pr.2) ↔
        inds.Pairwise (fun a b => i.individuals a ≠ i.individuals b) :=
      (pairwise_iff_allPairs (R := fun a b => i.individuals a ≠ i.individuals b) inds).symm
    constructor
    · intro hm
      refine ⟨hdiff.mp (fun pr hpr => hm.diffInds pr (List.mem_append_left _ hpr)),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
         hm.objAssertions, hm.negObjAssertions, hm.sameInds,
         fun pr hpr => hm.diffInds pr (List.mem_append_right _ hpr),
         hm.dataAssertions, hm.negDataAssertions⟩⟩
    · rintro ⟨hax, hm⟩
      refine ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
        hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
        hm.objAssertions, hm.negObjAssertions, hm.sameInds,
        fun pr hpr => (List.mem_append.mp hpr).elim (hdiff.mpr hax pr) (hm.diffInds pr),
        hm.dataAssertions, hm.negDataAssertions⟩
  | classAssertion c ind =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    exact ⟨fun hm => ⟨(normClassExpr_iff_with lower i _ c).mpr (hm.classAssertions _ (List.mem_cons_self ..)),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
         fun ac hac => hm.classAssertions ac (List.mem_cons_of_mem _ hac), hm.objAssertions,
         hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
      fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
        hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
        fun ac hac => (List.mem_cons.mp hac).elim (fun e => e ▸ (normClassExpr_iff_with lower i _ c).mp hax)
          (hm.classAssertions ac), hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
        hm.dataAssertions, hm.negDataAssertions⟩⟩
  | objectAssertion r a b =>
    cases r with
    | named rn | inverse rn =>
      simp only [addAxiom, Option.some.injEq] at h; subst h
      exact ⟨fun hm => ⟨hm.objAssertions _ (List.mem_cons_self ..),
          ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
           hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
           fun x hx => hm.objAssertions x (List.mem_cons_of_mem _ hx), hm.negObjAssertions,
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
          hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
          hm.classAssertions,
          fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hax) (hm.objAssertions x),
          hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
  | negativeObjectAssertion r a b =>
    cases r with
    | named rn | inverse rn =>
      simp only [addAxiom, Option.some.injEq] at h; subst h
      exact ⟨fun hm => ⟨hm.negObjAssertions _ (List.mem_cons_self ..),
          ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
           hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
           hm.objAssertions, fun x hx => hm.negObjAssertions x (List.mem_cons_of_mem _ hx),
           hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩,
        fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
          hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
          hm.classAssertions, hm.objAssertions,
          fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hax) (hm.negObjAssertions x),
          hm.sameInds, hm.diffInds, hm.dataAssertions, hm.negDataAssertions⟩⟩
  | dataAssertion dp a l =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    exact ⟨fun hm => ⟨hm.dataAssertions _ (List.mem_cons_self ..),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
         hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
         fun x hx => hm.dataAssertions x (List.mem_cons_of_mem _ hx), hm.negDataAssertions⟩⟩,
      fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
        hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
        hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
        fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hax) (hm.dataAssertions x),
        hm.negDataAssertions⟩⟩
  | negativeDataAssertion dp a l =>
    simp only [addAxiom, Option.some.injEq] at h; subst h
    exact ⟨fun hm => ⟨hm.negDataAssertions _ (List.mem_cons_self ..),
        ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric, hm.disjoint,
         hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys, hm.classAssertions,
         hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds, hm.dataAssertions,
         fun x hx => hm.negDataAssertions x (List.mem_cons_of_mem _ hx)⟩⟩,
      fun ⟨hax, hm⟩ => ⟨hm.tbox, hm.rules, hm.chains, hm.reflexive, hm.irreflexive, hm.asymmetric,
        hm.disjoint, hm.subData, hm.disjointData, hm.funcData, hm.dataRanges, hm.keys,
        hm.classAssertions, hm.objAssertions, hm.negObjAssertions, hm.sameInds, hm.diffInds,
        hm.dataAssertions,
        fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hax) (hm.negDataAssertions x)⟩⟩

include lower in
private theorem foldlM_addAxiom_iff (i : Interpretation dm) (o : Ontology)
    (acc p : Problem) (h : o.foldlM addAxiom acc = some p) :
    p.Models i ↔ satisfies i o ∧ acc.Models i := by
  induction o generalizing acc with
  | nil =>
    simp [List.foldlM_nil, pure] at h; subst h
    exact ⟨fun hm => ⟨fun _ hmem => (List.not_mem_nil hmem).elim, hm⟩, fun ⟨_, hm⟩ => hm⟩
  | cons ax tail ih =>
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases ha : addAxiom acc ax with
    | none => simp [ha] at h
    | some acc' =>
      simp only [ha] at h
      rw [ih acc' h, addAxiom_models_iff_with lower i acc acc' ax ha]
      constructor
      · rintro ⟨htail, hax, hacc⟩
        exact ⟨fun a ha' => (List.mem_cons.mp ha').elim (fun e => e ▸ hax) (htail a), hacc⟩
      · rintro ⟨hcons, hacc⟩
        exact ⟨fun a ha' => hcons a (List.mem_cons_of_mem _ ha'), hcons ax (List.mem_cons_self ..), hacc⟩

include lower in
/-- Two-way model preservation for OWL 2 DL normalization into `SROIQD.Problem`. -/
theorem normalize_satisfies_iff_with (i : Interpretation dm) (o : Ontology) {p : Problem}
    (h : normalize o = some p) :
    satisfies i o ↔ p.Models i := by
  have hf := foldlM_addAxiom_iff lower i o {} p h
  have hempty : ({} : Problem).Models i :=
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
     by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  exact ⟨fun hs => hf.mpr ⟨hs, hempty⟩, fun hm => (hf.mp hm).1⟩

include lower in
theorem normalize_models_iff_with (i : Interpretation dm) (o : Ontology) {p : Problem}
    (h : normalize o = some p) :
    models i o ↔ models i p.toOntology :=
  ⟨fun ⟨assign, hsat⟩ => ⟨assign, (satisfies_toOntology_iff _ p).mpr ((normalize_satisfies_iff_with lower _ o h).mp hsat)⟩,
   fun ⟨assign, hsat⟩ => ⟨assign, (normalize_satisfies_iff_with lower _ o h).mpr ((satisfies_toOntology_iff _ p).mp hsat)⟩⟩

include lower in
theorem normalize_sat_iff_with {o : Ontology} {p : Problem} (h : normalize o = some p) :
    Satisfiable dm o ↔ Satisfiable dm p.toOntology :=
  ⟨fun ⟨i, hi⟩ => ⟨i, (normalize_models_iff_with lower i o h).mp hi⟩,
   fun ⟨i, hi⟩ => ⟨i, (normalize_models_iff_with lower i o h).mpr hi⟩⟩

end Lowering

/-! ### Acyclic `DatatypeDefinition` Unfolding -/

abbrev DatatypeDefs := List (IRI × DataRange)

def expandOnce (defs : DatatypeDefs) : DataRange → DataRange
  | .datatype d => match defs.lookup d with | some body => body | none => .datatype d
  | .complement r => .complement (expandOnce defs r)
  | .intersection a b => .intersection (expandOnce defs a) (expandOnce defs b)
  | .union a b => .union (expandOnce defs a) (expandOnce defs b)
  | .oneOf ls => .oneOf ls
  | .restriction t fs => .restriction t fs

def expandRange (defs : DatatypeDefs) : Nat → DataRange → DataRange
  | 0, r => r
  | n + 1, r => expandRange defs n (expandOnce defs r)

def hasDefinedDatatype (defs : DatatypeDefs) : DataRange → Bool
  | .datatype d => (defs.lookup d).isSome
  | .complement r => hasDefinedDatatype defs r
  | .intersection a b => hasDefinedDatatype defs a || hasDefinedDatatype defs b
  | .union a b => hasDefinedDatatype defs a || hasDefinedDatatype defs b
  | .oneOf _ => false
  | .restriction t _ => (defs.lookup t).isSome

/-- The datatype definitions of an ontology, each datatype once. An ontology is a set of axioms, so
    a definition may be repeated; two different ones for the same datatype are refused. -/
def collectDefs : Ontology → Option DatatypeDefs
  | [] => some []
  | .datatypeDefinition d body :: rest =>
    if d == literalDatatype || supportedDatatype d then none
    else (collectDefs rest).bind fun tail =>
      match tail.lookup d with
      | none => some ((d, body) :: tail)
      | some b => if b = body then some tail else none
  | _ :: rest => collectDefs rest

def defsAcyclic (defs : DatatypeDefs) : Bool :=
  defs.all fun (_, body) => !hasDefinedDatatype defs (expandRange defs defs.length body)

def unfoldDataRange (defs : DatatypeDefs) (r : DataRange) : Option DataRange :=
  if hasDefinedDatatype defs (expandRange defs (defs.length + 1) r) then none
  else some (expandRange defs (defs.length + 1) r)

def unfoldClassExpr (defs : DatatypeDefs) : ClassExpr → Option ClassExpr
  | .named c => some (.named c)
  | .complement c => (unfoldClassExpr defs c).map .complement
  | .intersection a b => (unfoldClassExpr defs a).bind fun a' => (unfoldClassExpr defs b).map (.intersection a')
  | .union a b => (unfoldClassExpr defs a).bind fun a' => (unfoldClassExpr defs b).map (.union a')
  | .oneOf inds => some (.oneOf inds)
  | .objectSome r c => (unfoldClassExpr defs c).map (.objectSome r)
  | .objectAll r c => (unfoldClassExpr defs c).map (.objectAll r)
  | .objectValue r a => some (.objectValue r a)
  | .objectSelf r => some (.objectSelf r)
  | .objectMin n r c => (unfoldClassExpr defs c).map (.objectMin n r)
  | .objectMax n r c => (unfoldClassExpr defs c).map (.objectMax n r)
  | .objectExact n r c => (unfoldClassExpr defs c).map (.objectExact n r)
  | .dataSome dp d => (unfoldDataRange defs d).map (.dataSome dp)
  | .dataAll dp d => (unfoldDataRange defs d).map (.dataAll dp)
  | .dataValue dp l => some (.dataValue dp l)
  | .dataMin n dp d => (unfoldDataRange defs d).map (.dataMin n dp)
  | .dataMax n dp d => (unfoldDataRange defs d).map (.dataMax n dp)
  | .dataExact n dp d => (unfoldDataRange defs d).map (.dataExact n dp)

def unfoldAxiom (defs : DatatypeDefs) : Axiom → Option (Option Axiom)
  | .datatypeDefinition _ _ => some none
  | .subClassOf a b => (unfoldClassExpr defs a).bind fun a' => (unfoldClassExpr defs b).map fun b' => some (.subClassOf a' b')
  | .equivalentClasses cs => (cs.mapM (unfoldClassExpr defs)).map fun cs' => some (.equivalentClasses cs')
  | .disjointClasses cs => (cs.mapM (unfoldClassExpr defs)).map fun cs' => some (.disjointClasses cs')
  | .disjointUnion h cs => (cs.mapM (unfoldClassExpr defs)).map fun cs' => some (.disjointUnion h cs')
  | .objectPropertyDomain r c => (unfoldClassExpr defs c).map fun c' => some (.objectPropertyDomain r c')
  | .objectPropertyRange r c => (unfoldClassExpr defs c).map fun c' => some (.objectPropertyRange r c')
  | .dataPropertyDomain dp c => (unfoldClassExpr defs c).map fun c' => some (.dataPropertyDomain dp c')
  | .dataPropertyRange dp d => (unfoldDataRange defs d).map fun d' => some (.dataPropertyRange dp d')
  | .hasKey c rs ds => (unfoldClassExpr defs c).map fun c' => some (.hasKey c' rs ds)
  | .classAssertion c a => (unfoldClassExpr defs c).map fun c' => some (.classAssertion c' a)
  | ax => some (some ax)

def unfoldOntology (o : Ontology) : Option (DatatypeDefs × Ontology) :=
  (collectDefs o).bind fun defs =>
    if defsAcyclic defs then
      (o.mapM (unfoldAxiom defs)).map fun axs => (defs, axs.filterMap id)
    else none

/-- Normalize an OWL 2 DL ontology with acyclic `DatatypeDefinition` unfolding. -/
def normalizeWithDefs (o : Ontology) : Option (DatatypeDefs × Problem) :=
  (unfoldOntology o).bind fun (defs, o') =>
    (normalize o').map (defs, ·)

/-- The defined datatypes of `i` are what `defs` says. -/
def DefsHold (i : Interpretation dm) (defs : DatatypeDefs) : Prop :=
  ∀ d body, defs.lookup d = some body → ∀ y, i.datatypes d y ↔ dataHolds i y body

abbrev withExpandedDefs (i : Interpretation dm) (defs : DatatypeDefs)
    (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, dm.builtin t → defs.lookup t = none) : Interpretation dm :=
  { i with
    datatypes := fun t y =>
      match defs.lookup t with
      | some body => dataHolds i y (expandRange defs defs.length body)
      | none => i.datatypes t y
    literalDatatypeExt := fun y => by simp [hlit, i.literalDatatypeExt y]
    datatypeAgreement := fun t ht y => by simp [hbi t ht, i.datatypeAgreement t ht y] }

/-- Direct reduction of an unfolded OWL 2 DL query axiom into `SROIQD.Inclusion`s. -/
def rawQueryToInclusions : Axiom → Option (List Inclusion)
  | .subClassOf a b => some [⟨normClassExpr a, normClassExpr b⟩]
  | .equivalentClasses [a, b] =>
    let na := normClassExpr a
    let nb := normClassExpr b
    some [⟨na, nb⟩, ⟨nb, na⟩]
  | .disjointClasses [a, b] =>
    some [⟨.conj (normClassExpr a) (normClassExpr b), .bottom⟩]
  | .classAssertion c (.named a) =>
    some [⟨.nom (.named a) true, normClassExpr c⟩]
  | .objectAssertion r (.named a) (.named b) =>
    some [⟨.nom (.named a) true, .hasValue (toOriented r) (.named b)⟩]
  | .negativeObjectAssertion r (.named a) (.named b) =>
    some [⟨.nom (.named a) true, (Concept.hasValue (toOriented r) (.named b)).dual⟩]
  | .dataAssertion dp (.named a) l =>
    some [⟨.nom (.named a) true, .dataValue dp l true⟩]
  | .negativeDataAssertion dp (.named a) l =>
    some [⟨.nom (.named a) true, .dataValue dp l false⟩]
  | .sameIndividuals [.named a, .named b] =>
    some [⟨.nom (.named a) true, .nom (.named b) true⟩]
  | .differentIndividuals [.named a, .named b] =>
    some [⟨.nom (.named a) true, .nom (.named b) false⟩]
  | _ => none

/-- Certified entailment reduction of a single OWL 2 DL query axiom `qAx` (with
    optional `DatatypeDefinition` unfolding) into normalized `SROIQD.Inclusion`s. -/
def queryToInclusions (defs : DatatypeDefs := []) (ax : Axiom) : Option (List Inclusion) :=
  (unfoldAxiom defs ax).bind fun
  | some ax' => rawQueryToInclusions ax'
  | none => none

/-- Top-level semantic claim for an ontology query verdict over the source
    `Ontology` and source query `Axiom`. -/
def queryVerdictClaim (o : Ontology) (qAx : Axiom) : InclusionVerdict → Prop
  | .entailed => Satisfiable datatypeMap o ∧ Entails datatypeMap o [qAx]
  | .refuted => Satisfiable datatypeMap o ∧ ¬ Satisfiable datatypeMap (qAx :: o)
  | .independent => ¬ Entails datatypeMap o [qAx] ∧ Satisfiable datatypeMap (qAx :: o)
  | .inconsistent => ¬ Satisfiable datatypeMap o

/-- Unfold the axioms of a query with an ontology's datatype definitions. `none` when an axiom
    does not unfold or is itself a datatype definition. -/
def unfoldQuery (defs : DatatypeDefs) (q : Ontology) : Option Ontology :=
  q.mapM fun ax => match unfoldAxiom defs ax with
    | some (some ax') => some ax'
    | _ => none

/-! ### Definitional Conservative Extension, Fresh-Name Allocation & Worked Checkpoint -/

/-- Check whether class IRI `x` occurs in `ClassExpr`. -/
def exprUsesClass (x : IRI) : ClassExpr → Bool
  | .named c => c == x
  | .complement a => exprUsesClass x a
  | .intersection a b | .union a b => exprUsesClass x a || exprUsesClass x b
  | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataSome _ _
  | .dataAll _ _ | .dataValue _ _ | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => false
  | .objectSome _ a | .objectAll _ a | .objectMin _ _ a | .objectMax _ _ a | .objectExact _ _ a =>
    exprUsesClass x a

/-- Check whether class IRI `x` occurs in `Axiom`. -/
def axiomUsesClass (x : IRI) : Axiom → Bool
  | .subClassOf a b => exprUsesClass x a || exprUsesClass x b
  | .equivalentClasses cs | .disjointClasses cs => cs.any (exprUsesClass x)
  | .disjointUnion h cs => (h == x) || cs.any (exprUsesClass x)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => exprUsesClass x c
  | _ => false

/-- Check whether class IRI `x` occurs in `Ontology`. -/
def ontologyUsesClass (x : IRI) (o : Ontology) : Bool :=
  o.any (axiomUsesClass x)

/-- Boolean freshness check across an ontology closure and query list,
    also excluding reserved `owl:Thing` and `owl:Nothing`. -/
def checkFreshClass (X : IRI) (o q : Ontology) : Bool :=
  !(thing == X) && !(nothing == X) && !ontologyUsesClass X o && !ontologyUsesClass X q

/-- Allocate a fresh auxiliary class IRI not occurring across `o` and `q`. -/
def freshClassIRI (o q : Ontology) (base : String := "urn:sabrina:aux:C") : IRI :=
  let rec go (k : Nat) (fuel : Nat) : IRI :=
    let cand := s!"{base}{k}"
    if checkFreshClass cand o q then cand
    else match fuel with
      | 0 => cand
      | fuel' + 1 => go (k + 1) fuel'
  go 0 ((o.length + q.length) * 16 + 64)

/-- Reinterpret a single non-reserved class symbol `X` as `P` while preserving
    the object domain, data domain, properties, named individuals, anonymous
    individuals, and datatypes. -/
abbrev withClass {D : DatatypeMap} (i : Interpretation D) (X : IRI)
    (hthing : (thing == X) = false) (hnothing : (nothing == X) = false)
    (P : i.Object → Prop) : Interpretation D :=
  { i with
    classes := fun c x => if c == X then P x else i.classes c x
    thingExt := fun x => by simp [hthing, i.thingExt x]
    nothingExt := fun x => by simp [hnothing, i.nothingExt x] }

/-- Worked proof checkpoint: source axiom `A ⊑ ∃R.(B ⊓ ∃S.C)`. -/
def workedNestedAxiom (A : IRI) (R : ObjectProperty) (B : IRI) (S : ObjectProperty) (C : IRI) : Axiom :=
  .subClassOf (.named A) (.objectSome R (.intersection (.named B) (.objectSome S (.named C))))

/-- Worked proof checkpoint: definitional compilation through fresh class `X`
    into `{X ≡ B ⊓ ∃S.C, A ⊑ ∃R.X}`. -/
def workedFlattenedAxioms (A : IRI) (R : ObjectProperty) (B : IRI) (S : ObjectProperty) (C : IRI) (X : IRI) :
    List Axiom :=
  [ .equivalentClasses [.named X, .intersection (.named B) (.objectSome S (.named C))],
    .subClassOf (.named A) (.objectSome R (.named X)) ]

end Sabrina.OWL2.Normalize
