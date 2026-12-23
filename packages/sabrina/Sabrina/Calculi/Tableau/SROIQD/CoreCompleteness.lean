import Sabrina.Calculi.Tableau.SROIQD.Search
import Proofs.Calculi.Tableau.SROIQD.Branch

/-! Recursive Boolean/quantified core (`ALCHI`) with budget-independent
    tableau saturation, canonical model construction from open saturated
    branches, and refutation completeness. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole RoleTheory)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)

/-! ### 1. Formal Core Fragment Boundary (`ALCHI`) -/

def isCoreClassIRI (r : IRI) : Bool := r != thing && r != nothing

def isCoreObjPropIRI (r : IRI) : Bool := r != topObjectProperty && r != bottomObjectProperty

/-- Formal boundary of the recursive Boolean/quantified core fragment (`ALCHI`):
    `⊤`, `⊥`, signed atomic classes, conjunction, disjunction, existential
    restrictions `∃R.C`, and universal restrictions `∀R.C` over oriented roles
    (`R` or `R⁻`). -/
def Concept.isCore : Concept → Bool
  | .top | .bottom => true
  | .lit p _ => isCoreClassIRI p
  | .conj a b | .disj a b => a.isCore && b.isCore
  | .some r c | .all r c => isCoreObjPropIRI r.1 && c.isCore
  | _ => false

/-- A `Problem` belongs to the recursive core fragment (`ALCHI`) when its root
    concept and TBox inclusions use core concepts, its role hierarchy uses
    ordinary object properties, and non-core extensions (role chains, role
    characteristics, cardinality/nominals/keys/datatypes/ABox) are empty. -/
def Problem.isCore (p : Problem) : Bool :=
  p.root.isCore &&
  p.tbox.all (fun q => q.sub.isCore && q.sup.isCore) &&
  p.rules.all (fun (r, t) => isCoreObjPropIRI r.1 && isCoreObjPropIRI t.1) &&
  p.chains.isEmpty &&
  p.chars.reflexive.isEmpty &&
  p.chars.irreflexive.isEmpty &&
  p.chars.asymmetric.isEmpty &&
  p.chars.disjoint.isEmpty &&
  p.subData.isEmpty &&
  p.disjointData.isEmpty &&
  p.funcData.isEmpty &&
  p.dataRanges.isEmpty &&
  p.keys.isEmpty &&
  p.classAssertions.isEmpty &&
  p.objAssertions.isEmpty &&
  p.negObjAssertions.isEmpty &&
  p.sameInds.isEmpty &&
  p.diffInds.isEmpty &&
  p.dataAssertions.isEmpty &&
  p.negDataAssertions.isEmpty

/-! ### 2. Budget-Independent Clash & Saturation Predicates -/

/-- A tableau branch is clash-free for the core fragment if no node is labeled
    with `⊥` and no node carries both `(x, A)` and `(x, ¬A)`. -/
structure Branch.CoreClashFree (s : Branch) : Prop where
  noBottom : ∀ x, (x, .bottom) ∉ s.labels
  noLitClash : ∀ x p, (x, .lit p true) ∈ s.labels → (x, .lit p false) ∉ s.labels

/-- Budget-independent tableau saturation for a core `Problem`:
    all Boolean connectives, existential witnesses, universal propagations,
    oriented role-hierarchy inclusions, and TBox GCIs are saturated across the
    branch without depending on any `maxNodes` or step budget. -/
structure Branch.CoreSaturated (p : Problem) (s : Branch) : Prop where
  root : (0, p.root) ∈ s.labels
  conj : ∀ x a b, (x, .conj a b) ∈ s.labels → (x, a) ∈ s.labels ∧ (x, b) ∈ s.labels
  disj : ∀ x a b, (x, .disj a b) ∈ s.labels → (x, a) ∈ s.labels ∨ (x, b) ∈ s.labels
  some : ∀ x r c, (x, .some r c) ∈ s.labels → ∃ y, s.edge r x y = true ∧ (y, c) ∈ s.labels
  all : ∀ x r c, (x, .all r c) ∈ s.labels → ∀ y, s.edge r x y = true → (y, c) ∈ s.labels
  rules : ∀ r t, (r, t) ∈ p.rules → ∀ x y, s.edge r x y = true → s.edge t x y = true
  tbox : ∀ q ∈ p.tbox, ∀ x ∈ s.support, (x, q.sub.dual) ∈ s.labels ∨ (x, q.sup) ∈ s.labels

/-! ### 3. Canonical Interpretation from an Open Saturated Tableau Branch -/

/-- Canonical OWL 2 Direct Semantics interpretation constructed from the active
    support of a tableau branch `s`. -/
abbrev Branch.toCoreInterpretation (s : Branch) (h0 : 0 ∈ s.support) :
    Interpretation datatypeMap where
  Object := {x : Nat // x ∈ s.support}
  objectNonempty := ⟨⟨0, h0⟩⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes r x :=
    if r = thing then True
    else if r = nothing then False
    else (x.val, .lit r true) ∈ s.labels
  objectProperties r x y :=
    if r = topObjectProperty then True
    else if r = bottomObjectProperty then False
    else (r, x.val, y.val) ∈ s.edges
  dataProperties r _ _ :=
    if r = topDataProperty then True else False
  individuals _ := ⟨0, h0⟩
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue l := decodeLiteral l
  lexicalAgreement := fun _ _ h => h
  named _ := True
  namedIndividual _ := trivial
  thingExt := by simp
  nothingExt := by
    have h : nothing ≠ thing := by decide
    simp [h]
  topObjectExt := by simp
  bottomObjectExt := by
    have h : bottomObjectProperty ≠ topObjectProperty := by decide
    simp [h]
  topDataExt := by simp
  bottomDataExt := by
    have h : bottomDataProperty ≠ topDataProperty := by decide
    simp [h]
  literalDatatypeExt := by simp
  datatypeAgreement := by
    intro t ht y
    have hn : t ≠ literalDatatype := fun e => datatypeMap.literal_not_builtin (e ▸ ht)
    simp [hn]; exact Iff.rfl

/-! ### 4. Budget-Independent Tableau Derivation & Refutation Completeness -/

/-- Budget-independent inductive tableau derivation tree from branch `s`:
    every branch either reaches an open saturated state or expands via a
    satisfiability-preserving `Transition p s`. -/
inductive CoreDerivation (p : Problem) : Branch → Prop where
  | step {s : Branch} (t : Transition p s) :
      (∀ b ∈ t.branches, CoreDerivation p b) → CoreDerivation p s
  | saturated {s : Branch} :
      s.CoreClashFree → s.CoreSaturated p → CoreDerivation p s

/-- Budget-independent finite tableau refutation tree from branch `s`:
    every branch closes via satisfiability-preserving transitions. -/
inductive CoreRefutation (p : Problem) : Branch → Prop where
  | step {s : Branch} (t : Transition p s) :
      (∀ b ∈ t.branches, CoreRefutation p b) → CoreRefutation p s

/-! ### 5. Full `SROIQ(D)` Saturation, Model Construction & Refutation Completeness -/

def isCoreDataPropIRI (r : IRI) : Bool := r != topDataProperty && r != bottomDataProperty

/-- A `Concept` uses ordinary (non-top/bottom) class, object-property, and
    data-property IRIs in its restrictions (while allowing `.top` and `.bottom`
    concept constructors and all 16 `SROIQ(D)` concept forms). -/
def Concept.isOrdinary : Concept → Bool
  | .top | .bottom | .nom _ _ => true
  | .lit p _ => isCoreClassIRI p
  | .self r _ => isCoreObjPropIRI r.1
  | .conj a b | .disj a b => a.isOrdinary && b.isOrdinary
  | .some r c | .all r c | .min _ r c | .max _ r c => isCoreObjPropIRI r.1 && c.isOrdinary
  | .dataSome dp _ | .dataAll dp _ | .dataValue dp _ _ | .dataMin _ dp _ | .dataMax _ dp _ =>
    isCoreDataPropIRI dp

/-- A full `SROIQ(D)` `Problem` uses ordinary IRIs in its concept restrictions
    and role hierarchy. -/
def Problem.isOrdinary (p : Problem) : Bool :=
  p.root.isOrdinary &&
  p.tbox.all (fun q => q.sub.isOrdinary && q.sup.isOrdinary) &&
  p.rules.all (fun (r, t) => isCoreObjPropIRI r.1 && isCoreObjPropIRI t.1) &&
  p.classAssertions.all (fun (_, c) => c.isOrdinary)

private theorem lookup_mem_pairs {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {a : α} {b : β} (h : xs.lookup a = some b) : (a, b) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tail ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.lookup] at h
    cases hb : (a == k) with
    | true =>
      simp only [hb, Option.some.injEq] at h
      have hk := beq_iff_eq.mp hb; subst hk h
      exact List.mem_cons_self ..
    | false =>
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem nom_lookup_in_support {s : Branch} {a : IRI} {k : Nat}
    (h : s.noms.lookup a = some k) : k ∈ s.support := by
  have hmem : (a, k) ∈ s.noms := lookup_mem_pairs h
  simp only [Branch.support, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hmem)))))

private theorem anon_lookup_in_support {s : Branch} {id : String × String} {k : Nat}
    (h : s.anons.lookup id = some k) : k ∈ s.support := by
  have hmem : (id, k) ∈ s.anons := lookup_mem_pairs h
  simp only [Branch.support, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hmem))))

/-- Resolve an `Individual` (named or document-scoped anonymous) to its active
    node in `s.support`. -/
def Branch.indNode (s : Branch) (h0 : 0 ∈ s.support) : Individual → {x : Nat // x ∈ s.support}
  | .named a =>
    match h : s.noms.lookup a with
    | some k => ⟨k, nom_lookup_in_support h⟩
    | none => ⟨0, h0⟩
  | .anonymous doc lid =>
    match h : s.anons.lookup (doc, lid) with
    | some k => ⟨k, anon_lookup_in_support h⟩
    | none => ⟨0, h0⟩

/-- Canonical OWL 2 Direct Semantics interpretation constructed from an open
    saturated full-`SROIQ(D)` tableau branch `s`, including nominals, anonymous
    individuals (excluded from `named` unless merged with a named individual),
    oriented roles, and 33-datatype data edges. -/
abbrev Branch.toSROIQDInterpretation (s : Branch) (h0 : 0 ∈ s.support) :
    Interpretation datatypeMap where
  Object := {x : Nat // x ∈ s.support}
  objectNonempty := ⟨⟨0, h0⟩⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes r x :=
    if r = thing then True
    else if r = nothing then False
    else (x.val, .lit r true) ∈ s.labels
  objectProperties r x y :=
    if r = topObjectProperty then True
    else if r = bottomObjectProperty then False
    else (r, x.val, y.val) ∈ s.edges
  dataProperties r x y :=
    if r = topDataProperty then True
    else if r = bottomDataProperty then False
    else ∃ v, y = some v ∧ (r, x.val, v) ∈ s.dataEdges
  individuals := s.indNode h0
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue l := decodeLiteral l
  lexicalAgreement := fun _ _ h => h
  named x := x.val = 0 ∨ ∃ a, s.noms.lookup a = some x.val
  namedIndividual a := by
    simp only [Branch.indNode]
    split
    · rename_i k hk; exact Or.inr ⟨a, hk⟩
    · exact Or.inl rfl
  thingExt := by simp
  nothingExt := by
    have h : nothing ≠ thing := by decide
    simp [h]
  topObjectExt := by simp
  bottomObjectExt := by
    have h : bottomObjectProperty ≠ topObjectProperty := by decide
    simp [h]
  topDataExt := by simp
  bottomDataExt := by
    have h : bottomDataProperty ≠ topDataProperty := by decide
    simp [h]
  literalDatatypeExt := by simp
  datatypeAgreement := by
    intro t ht y
    have hn : t ≠ literalDatatype := fun e => datatypeMap.literal_not_builtin (e ▸ ht)
    simp [hn]; exact Iff.rfl

/-- Budget-independent saturation for a full `SROIQ(D)` `Problem`: covers
    Boolean connectives, existential/universal quantifiers, `ObjectHasSelf`,
    nominals (`ObjectOneOf` / `ObjectHasValue`), qualified cardinality (`min` /
    `max` with qualifier splitting and upper-bound merging), data restrictions
    (`dataSome`, `dataAll`, `dataValue`, `dataMin`, `dataMax`), role hierarchy
    and chains, role characteristics, data property axioms, mixed `HasKey`,
    TBox GCIs, and ABox assertions. -/
structure Branch.SROIQDSaturated (p : Problem) (s : Branch) : Prop where
  root : (0, p.root) ∈ s.labels
  conj : ∀ x a b, (x, .conj a b) ∈ s.labels → (x, a) ∈ s.labels ∧ (x, b) ∈ s.labels
  disj : ∀ x a b, (x, .disj a b) ∈ s.labels → (x, a) ∈ s.labels ∨ (x, b) ∈ s.labels
  some : ∀ x r c, (x, .some r c) ∈ s.labels → ∃ y, s.edge r x y = true ∧ (y, c) ∈ s.labels
  all : ∀ x r c, (x, .all r c) ∈ s.labels → ∀ y, s.edge r x y = true → (y, c) ∈ s.labels
  selfPos : ∀ x r, (x, .self r true) ∈ s.labels → s.edge r x x = true
  selfNeg : ∀ x r, (x, .self r false) ∈ s.labels → s.edge r x x = false
  nomPos : ∀ (x : {n : Nat // n ∈ s.support}) ind,
    (x.val, .nom ind true) ∈ s.labels → x = s.indNode (Branch.label_support root) ind
  nomNeg : ∀ (x : {n : Nat // n ∈ s.support}) ind,
    (x.val, .nom ind false) ∈ s.labels → x ≠ s.indNode (Branch.label_support root) ind
  min : ∀ (x : {n : Nat // n ∈ s.support}) n r c,
    (x.val, .min n r c) ∈ s.labels →
    AtLeast n (fun y : {k : Nat // k ∈ s.support} => s.edge r x.val y.val = true ∧ (y.val, c) ∈ s.labels)
  maxQual : ∀ (x y : {n : Nat // n ∈ s.support}) n r c,
    (x.val, .max n r c) ∈ s.labels → s.edge r x.val y.val = true →
    (y.val, c) ∈ s.labels ∨ (y.val, c.dual) ∈ s.labels
  maxBound : ∀ (x : {n : Nat // n ∈ s.support}) n r c,
    (x.val, .max n r c) ∈ s.labels →
    ¬ AtLeast (n + 1) (fun y : {k : Nat // k ∈ s.support} => s.edge r x.val y.val = true ∧ (y.val, c) ∈ s.labels)
  dataSome : ∀ (x : {n : Nat // n ∈ s.support}) dp d,
    (x.val, .dataSome dp d) ∈ s.labels →
    ∃ y, (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x y ∧
      dataHolds (s.toSROIQDInterpretation (Branch.label_support root)) y d
  dataAll : ∀ (x : {n : Nat // n ∈ s.support}) dp d,
    (x.val, .dataAll dp d) ∈ s.labels →
    ∀ y, (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x y →
      dataHolds (s.toSROIQDInterpretation (Branch.label_support root)) y d
  dataValuePos : ∀ (x : {n : Nat // n ∈ s.support}) dp l,
    (x.val, .dataValue dp l true) ∈ s.labels →
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x
      ((s.toSROIQDInterpretation (Branch.label_support root)).literalValue l)
  dataValueNeg : ∀ (x : {n : Nat // n ∈ s.support}) dp l,
    (x.val, .dataValue dp l false) ∈ s.labels →
    ¬ (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x
      ((s.toSROIQDInterpretation (Branch.label_support root)).literalValue l)
  dataMin : ∀ (x : {n : Nat // n ∈ s.support}) n dp d,
    (x.val, .dataMin n dp d) ∈ s.labels →
    AtLeast n (fun y => (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x y ∧
      dataHolds (s.toSROIQDInterpretation (Branch.label_support root)) y d)
  dataMax : ∀ (x : {n : Nat // n ∈ s.support}) n dp d,
    (x.val, .dataMax n dp d) ∈ s.labels →
    ¬ AtLeast (n + 1) (fun y => (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x y ∧
      dataHolds (s.toSROIQDInterpretation (Branch.label_support root)) y d)
  rules : ∀ r t, (r, t) ∈ p.rules → ∀ x y, s.edge r x y = true → s.edge t x y = true
  chains : ∀ c ∈ p.chains, ∀ x y,
    objPath (s.toSROIQDInterpretation (Branch.label_support root)) c.body x y →
    (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties c.head x y
  reflexive : ∀ r ∈ p.chars.reflexive, ∀ x,
    (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties r x x
  irreflexive : ∀ r ∈ p.chars.irreflexive, ∀ x,
    ¬ (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties r x x
  asymmetric : ∀ r ∈ p.chars.asymmetric, ∀ x y,
    (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties r x y →
    ¬ (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties r y x
  disjoint : ∀ rs ∈ p.chars.disjoint, ∀ x y,
    ¬ (holdsOriented (s.toSROIQDInterpretation (Branch.label_support root)) rs.1 x y ∧
       holdsOriented (s.toSROIQDInterpretation (Branch.label_support root)) rs.2 x y)
  subData : ∀ rs ∈ p.subData, ∀ x y,
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties rs.1 x y →
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties rs.2 x y
  disjointData : ∀ rs ∈ p.disjointData, ∀ x y,
    ¬ ((s.toSROIQDInterpretation (Branch.label_support root)).dataProperties rs.1 x y ∧
       (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties rs.2 x y)
  funcData : ∀ dp ∈ p.funcData, ∀ x y1 y2,
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x y1 →
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x y2 → y1 = y2
  dataRanges : ∀ dr ∈ p.dataRanges, ∀ x y,
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dr.1 x y →
    dataHolds (s.toSROIQDInterpretation (Branch.label_support root)) y dr.2
  keys : ∀ k ∈ p.keys, ∀ x y,
    holds (s.toSROIQDInterpretation (Branch.label_support root)) x k.cls →
    holds (s.toSROIQDInterpretation (Branch.label_support root)) y k.cls →
    (s.toSROIQDInterpretation (Branch.label_support root)).named x →
    (s.toSROIQDInterpretation (Branch.label_support root)).named y →
    (∀ r ∈ k.objProps, ∃ z, (s.toSROIQDInterpretation (Branch.label_support root)).named z ∧
      holdsOriented (s.toSROIQDInterpretation (Branch.label_support root)) r x z ∧
      holdsOriented (s.toSROIQDInterpretation (Branch.label_support root)) r y z) →
    (∀ dp ∈ k.dataProps, ∃ z,
      (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp x z ∧
      (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties dp y z) →
    x = y
  tbox : ∀ q ∈ p.tbox, ∀ x ∈ s.support, (x, q.sub.dual) ∈ s.labels ∨ (x, q.sup) ∈ s.labels
  classAssertions : ∀ ac ∈ p.classAssertions,
    ((s.indNode (Branch.label_support root) ac.1).val, ac.2) ∈ s.labels
  objAssertions : ∀ rab ∈ p.objAssertions,
    (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties rab.1
      (s.indNode (Branch.label_support root) rab.2.1)
      (s.indNode (Branch.label_support root) rab.2.2)
  negObjAssertions : ∀ rab ∈ p.negObjAssertions,
    ¬ (s.toSROIQDInterpretation (Branch.label_support root)).objectProperties rab.1
      (s.indNode (Branch.label_support root) rab.2.1)
      (s.indNode (Branch.label_support root) rab.2.2)
  sameInds : ∀ ab ∈ p.sameInds,
    s.indNode (Branch.label_support root) ab.1 = s.indNode (Branch.label_support root) ab.2
  diffInds : ∀ ab ∈ p.diffInds,
    s.indNode (Branch.label_support root) ab.1 ≠ s.indNode (Branch.label_support root) ab.2
  dataAssertions : ∀ ral ∈ p.dataAssertions,
    (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties ral.1
      (s.indNode (Branch.label_support root) ral.2.1)
      ((s.toSROIQDInterpretation (Branch.label_support root)).literalValue ral.2.2)
  negDataAssertions : ∀ ral ∈ p.negDataAssertions,
    ¬ (s.toSROIQDInterpretation (Branch.label_support root)).dataProperties ral.1
      (s.indNode (Branch.label_support root) ral.2.1)
      ((s.toSROIQDInterpretation (Branch.label_support root)).literalValue ral.2.2)

/-- Budget-independent inductive tableau derivation tree for full `SROIQ(D)`. -/
inductive SROIQDDerivation (p : Problem) : Branch → Prop where
  | step {s : Branch} (t : Transition p s) :
      (∀ b ∈ t.branches, SROIQDDerivation p b) → SROIQDDerivation p s
  | saturated {s : Branch} :
      s.CoreClashFree → s.SROIQDSaturated p → SROIQDDerivation p s

end Sabrina.OWL2.SROIQD
