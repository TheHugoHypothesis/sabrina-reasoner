import Sabrina.Semantics.SROIQD.Semantics
import Sabrina.Logics.RoleChains.Regularity

/-! Eliminate the empty object and data relations from normalized problems.
A chain with an empty step is vacuous. A chain into the empty relation
forbids the corresponding nested existential. These rewrites preserve each
interpretation, including its named individuals and datatype map. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.OWL2.Datatypes (datatypeMap)

def Concept.lowerBottom : Concept → Concept
  | .self r b => if r.1 = bottomObjectProperty then (if b then .bottom else .top) else .self r b
  | .conj a b => .conj a.lowerBottom b.lowerBottom
  | .disj a b => .disj a.lowerBottom b.lowerBottom
  | .some r c => if r.1 = bottomObjectProperty then .bottom else .some r c.lowerBottom
  | .all r c => if r.1 = bottomObjectProperty then .top else .all r c.lowerBottom
  | .min n r c =>
    if r.1 = bottomObjectProperty then (if n = 0 then .top else .bottom) else .min n r c.lowerBottom
  | .max n r c => if r.1 = bottomObjectProperty then .top else .max n r c.lowerBottom
  | .dataSome r d => if r = bottomDataProperty then .bottom else .dataSome r d
  | .dataAll r d => if r = bottomDataProperty then .top else .dataAll r d
  | .dataValue r l b =>
    if r = bottomDataProperty then (if b then .bottom else .top) else .dataValue r l b
  | .dataMin n r d =>
    if r = bottomDataProperty then (if n = 0 then .top else .bottom) else .dataMin n r d
  | .dataMax n r d => if r = bottomDataProperty then .top else .dataMax n r d
  | c => c

/-- A normalized constraint can be retained, discarded, or replaced by
a global prohibition on a concept. -/
inductive Reduction where
  | keep
  | discard
  | forbid (c : Concept)

def retained (f : α → Reduction) (xs : List α) : List α :=
  xs.filter fun a => match f a with | .keep => true | _ => false

def prohibitions (f : α → Reduction) (xs : List α) : List Concept :=
  xs.filterMap fun a => match f a with | .forbid c => some c | _ => none

def reduceUnless (bad : α → Bool) (a : α) : Reduction :=
  if bad a then .discard else .keep

def forbidWhen (bad : α → Bool) (a : α) : Reduction :=
  if bad a then .forbid .top else .keep

def isBottomObj (r : IRI) : Bool := r == bottomObjectProperty

def isBottomData (r : IRI) : Bool := r == bottomDataProperty

def bottomRule (rs : OrientedRole × OrientedRole) : Reduction :=
  if isBottomObj rs.1.1 then .discard
  else if isBottomObj rs.2.1 then .forbid (.some rs.1 .top)
  else .keep

def bottomChain (c : RoleChains.Chain) : Reduction :=
  if c.body.any (fun r => isBottomObj r.1) then .discard
  else if isBottomObj c.head then .forbid (c.body.foldr Concept.some .top)
  else .keep

def bottomSubData (rs : IRI × IRI) : Reduction :=
  if isBottomData rs.1 then .discard
  else if isBottomData rs.2 then .forbid (.dataSome rs.1 (.datatype literalDatatype))
  else .keep

def bottomKey (k : KeyAxiom) : Reduction :=
  reduceUnless (fun k => k.objProps.any (fun r => isBottomObj r.1) ||
    k.dataProps.any isBottomData) k

/-- Remove empty relations from a normalized problem. The source hierarchy
remains available to callers for structural validation before this pass. -/
def Problem.lowerBottom (p : Problem) : Problem :=
  let extra := prohibitions bottomRule p.rules ++
    prohibitions bottomChain p.chains ++
    prohibitions (forbidWhen isBottomObj) p.chars.reflexive ++
    prohibitions bottomSubData p.subData ++
    prohibitions (forbidWhen fun (e : IRI × Individual × Individual) => isBottomObj e.1)
      p.objAssertions ++
    prohibitions (forbidWhen fun (e : IRI × Individual × Literal) => isBottomData e.1)
      p.dataAssertions
  { p with
    tbox := p.tbox.map (fun q => ⟨q.sub.lowerBottom, q.sup.lowerBottom⟩) ++
      extra.map (fun c => ⟨c, .bottom⟩)
    rules := retained bottomRule p.rules
    chains := retained bottomChain p.chains
    chars := {
      reflexive := retained (forbidWhen isBottomObj) p.chars.reflexive
      irreflexive := retained (reduceUnless isBottomObj) p.chars.irreflexive
      asymmetric := retained (reduceUnless isBottomObj) p.chars.asymmetric
      disjoint := retained (reduceUnless fun rs => isBottomObj rs.1.1 || isBottomObj rs.2.1)
        p.chars.disjoint }
    subData := retained bottomSubData p.subData
    disjointData := retained (reduceUnless fun rs => isBottomData rs.1 || isBottomData rs.2)
      p.disjointData
    funcData := retained (reduceUnless isBottomData) p.funcData
    dataRanges := retained (reduceUnless fun rd => isBottomData rd.1) p.dataRanges
    keys := (retained bottomKey p.keys).map fun k => {k with cls := k.cls.lowerBottom}
    classAssertions := p.classAssertions.map fun (a, c) => (a, c.lowerBottom)
    objAssertions := retained (forbidWhen fun e => isBottomObj e.1) p.objAssertions
    negObjAssertions := retained (reduceUnless fun e => isBottomObj e.1) p.negObjAssertions
    dataAssertions := retained (forbidWhen fun e => isBottomData e.1) p.dataAssertions
    negDataAssertions := retained (reduceUnless fun e => isBottomData e.1) p.negDataAssertions
    root := p.root.lowerBottom }

def keyHolds {dm : DatatypeMap} (i : Interpretation dm) (k : KeyAxiom) : Prop :=
  ∀ x y, holds i x k.cls → holds i y k.cls → i.named x → i.named y →
    (∀ r ∈ k.objProps, ∃ z, i.named z ∧ holdsOriented i r x z ∧ holdsOriented i r y z) →
    (∀ dp ∈ k.dataProps, ∃ z, i.dataProperties dp x z ∧ i.dataProperties dp y z) → x = y

end Sabrina.OWL2.SROIQD
