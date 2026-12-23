import Init.Data.List.Lemmas

/-! ALC concepts and finite lists of general concept inclusions. -/

namespace Sabrina.ALC

inductive Concept where
  | top
  | atom (name : String)
  | neg (body : Concept)
  | conj (left right : Concept)
  | some (role : String) (body : Concept)
  deriving DecidableEq, Repr

namespace Concept

def bottom : Concept := .neg .top

def disj (left right : Concept) : Concept := .neg (.conj (.neg left) (.neg right))

def all (role : String) (body : Concept) : Concept := .neg (.some role (.neg body))

end Concept

structure Inclusion where
  sub : Concept
  sup : Concept
  deriving DecidableEq, Repr

abbrev TBox := List Inclusion

structure Interpretation where
  Domain : Type
  nonempty : Nonempty Domain
  atom : String → Domain → Prop
  role : String → Domain → Domain → Prop

def holds (i : Interpretation) (x : i.Domain) : Concept → Prop
  | .top => True
  | .atom name => i.atom name x
  | .neg body => ¬ holds i x body
  | .conj left right => holds i x left ∧ holds i x right
  | .some role body => ∃ y, i.role role x y ∧ holds i y body

def models (i : Interpretation) (tbox : TBox) : Prop :=
  ∀ ax ∈ tbox, ∀ x, holds i x ax.sub → holds i x ax.sup

def ConceptSat (tbox : TBox) (c : Concept) : Prop :=
  ∃ i : Interpretation, models i tbox ∧ ∃ x, holds i x c

/-- The carrier has an exhaustive finite enumeration and a root witness. -/
def FiniteConceptSat (tbox : TBox) (c : Concept) : Prop :=
  ∃ i : Interpretation, models i tbox ∧
    (∃ carrier : List i.Domain, ∀ x, x ∈ carrier) ∧ ∃ x, holds i x c

def Consistent (tbox : TBox) : Prop := ∃ i : Interpretation, models i tbox

def Subsumes (tbox : TBox) (a b : Concept) : Prop :=
  ∀ i : Interpretation, models i tbox → ∀ x, holds i x a → holds i x b

def Disjoint (tbox : TBox) (a b : Concept) : Prop :=
  ∀ i : Interpretation, models i tbox → ∀ x, ¬ (holds i x a ∧ holds i x b)

def EntailsNegatedInclusion (tbox : TBox) (a b : Concept) : Prop :=
  ∀ i : Interpretation, models i tbox → ¬ (∀ x, holds i x a → holds i x b)

/-- Negations in this representation occur only at atoms. -/
inductive NNF where
  | top | bottom
  | literal (name : String) (positive : Bool)
  | conj (left right : NNF)
  | disj (left right : NNF)
  | some (role : String) (body : NNF)
  | all (role : String) (body : NNF)
  deriving DecidableEq, Repr

def NNF.toConcept : NNF → Concept
  | .top => .top
  | .bottom => .bottom
  | .literal name true => .atom name
  | .literal name false => .neg (.atom name)
  | .conj a b => .conj a.toConcept b.toConcept
  | .disj a b => .disj a.toConcept b.toConcept
  | .some r c => .some r c.toConcept
  | .all r c => .all r c.toConcept

def normalize (positive : Bool) : Concept → NNF
  | .top => if positive then .top else .bottom
  | .atom name => .literal name positive
  | .neg c => normalize (!positive) c
  | .conj a b => if positive then .conj (normalize true a) (normalize true b)
                 else .disj (normalize false a) (normalize false b)
  | .some r c => if positive then .some r (normalize true c) else .all r (normalize false c)

def normalizeInclusion (ax : Inclusion) : Inclusion :=
  ⟨(normalize true ax.sub).toConcept, (normalize true ax.sup).toConcept⟩

end Sabrina.ALC
