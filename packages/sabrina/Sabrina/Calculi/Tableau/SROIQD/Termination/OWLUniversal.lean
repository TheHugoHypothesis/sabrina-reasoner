import Sabrina.Calculi.Tableau.GradedBridge
import Sabrina.Semantics.OWL2.WellFormed
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQABox
import Sabrina.Calculi.Tableau.SROIQD.Termination.ObjectRoleBounds

/-!
Translation from a typed OWL object fragment to the reference SRIQ semantics,
with decision adapters using universal grounding and ranked role bounds.
Named individuals and document-scoped anonymous individuals both become
reference constants. The translation preserves satisfiability under OWL
Direct Semantics without imposing a unique-name assumption.
-/

namespace Sabrina.OWL2.OWLUniversal

open Sabrina.OWL2.SROIQD.TextbookSRIQ
open Sabrina.OWL2.Datatypes (datatypeMap)

def individualKey (a : Individual) : String :=
  match a with
  | .named n => String.ofList ('n' :: n.toList)
  | .anonymous doc key => String.ofList
      ('a' :: (doc.toList.flatMap fun c => ['d', c]) ++ 'k' :: key.toList)

def readAnonymousKey : List Char → Option (List Char × List Char)
  | 'd' :: c :: rest => (readAnonymousKey rest).map fun (doc, key) => (c :: doc, key)
  | 'k' :: key => some ([], key)
  | _ => none

def readIndividualKey (s : String) : Option Individual :=
  match s.toList with
  | 'n' :: rest => some (.named (String.ofList rest))
  | 'a' :: rest =>
    (readAnonymousKey rest).map fun (doc, key) => .anonymous (String.ofList doc) (String.ofList key)
  | _ => none

abbrev referenceModel (i : Interpretation d) (classes : String → i.Object → Prop)
    (roles : String → i.Object → i.Object → Prop) : Model :=
  ⟨i.Object, i.objectNonempty, classes, roles⟩

abbrev referenceABox (i : Interpretation d) (classes : String → i.Object → Prop)
    (roles : String → i.Object → i.Object → Prop) (names : String → i.Object) : ABoxModel :=
  ⟨referenceModel i classes roles, names⟩

structure Agreement (i : Interpretation d) (classes : String → i.Object → Prop)
    (roles : String → i.Object → i.Object → Prop) (names : String → i.Object) : Prop where
  atoms : ∀ c, c ≠ thing → c ≠ nothing → ∀ x, i.classes c x ↔ classes c x
  edges : ∀ r, r ≠ topObjectProperty → r ≠ bottomObjectProperty → ∀ x y,
    i.objectProperties r x y ↔ roles r x y
  individuals : ∀ a, i.individuals a = names (individualKey a)

noncomputable def readIndividuals (i : Interpretation d) (s : String) : i.Object :=
  match readIndividualKey s with
  | some a => i.individuals a
  | none => Classical.choice i.objectNonempty

noncomputable def reduct (i : Interpretation d) : ABoxModel :=
  referenceABox i i.classes i.objectProperties (readIndividuals i)

noncomputable def expand (m : ABoxModel) (d : DatatypeMap) : Interpretation d :=
  let i := GradedBridge.extend d
    ⟨m.toModel.Object, m.toModel.nonempty, m.toModel.classes, m.toModel.relations⟩
  { i with
    classes := fun c x => if c = thing then True else if c = nothing then False else m.toModel.classes c x
    objectProperties := fun r x y =>
      if r = topObjectProperty then True else if r = bottomObjectProperty then False
      else m.toModel.relations r x y
    individuals := fun a => m.individuals (individualKey a)
    namedIndividual := fun _ => trivial
    thingExt := by simp
    nothingExt := by intro x; simp [show nothing ≠ thing by decide]
    topObjectExt := by simp
    bottomObjectExt := by intro x y; simp [show bottomObjectProperty ≠ topObjectProperty by decide] }

def ordinaryRole (r : IRI) : Bool := r != topObjectProperty && r != bottomObjectProperty

def translateRole : ObjectProperty → Option Role
  | .named r => if ordinaryRole r then some (.named r) else none
  | .inverse r => if ordinaryRole r then some (.inverse r) else none

def translateConcept : ClassExpr → Option Concept
  | .named c => some (if c = thing then .top else if c = nothing then .bottom else .atom c)
  | .complement c => (translateConcept c).map .neg
  | .intersection c e => (translateConcept c).bind fun a => (translateConcept e).map (.conj a)
  | .union c e => (translateConcept c).bind fun a => (translateConcept e).map (.disj a)
  | .objectSome r c => (translateRole r).bind fun s => (translateConcept c).map (.some s)
  | .objectAll r c => (translateRole r).bind fun s => (translateConcept c).map (.all s)
  | .objectMin n r c => (translateRole r).bind fun s => (translateConcept c).map (.min n s)
  | .objectMax n r c => (translateRole r).bind fun s => (translateConcept c).map (.max n s)
  | .objectExact n r c => (translateRole r).bind fun s => (translateConcept c).map fun a =>
      .conj (.min n s a) (.max n s a)
  | .objectSelf r => (translateRole r).map .self
  | _ => none

def Role.flip : Role → Role
  | .named r => .inverse r
  | .inverse r => .named r

def Inclusion.toNamedHead (first : Role) (rest : List Role) (head : Role) : Inclusion :=
  match head with
  | .named r => ⟨first, rest, r⟩
  | .inverse r =>
    match rest.reverse.map Role.flip with
    | [] => ⟨Role.flip first, [], r⟩
    | s :: ss => ⟨s, ss ++ [Role.flip first], r⟩

def ModelsInclusion (m : Model) (a : Inclusion) : Prop :=
  ∀ x y, m.path a.body x y → m.edge (.named a.head) x y

def choosePairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ choosePairs xs

inductive Clause where
  | gci (a b : Concept)
  | inclusion (a : Inclusion)
  | role (a : RoleAssertion)
  | abox (a : ABoxAssertion)

def Clause.holds (m : ABoxModel) : Clause → Prop
  | .gci a b => ∀ x, m.toModel.holds x a → m.toModel.holds x b
  | .inclusion a => ModelsInclusion m.toModel a
  | .role a => m.toModel.holdsAssertion a
  | .abox a => m.holdsABox a

def Clause.add (a : Clause) (kb : KnowledgeBase) : KnowledgeBase :=
  match a with
  | .gci c e => {kb with tboxRBox := {kb.tboxRBox with tbox := (c, e) :: kb.tboxRBox.tbox}}
  | .inclusion r => {kb with tboxRBox := {kb.tboxRBox with hierarchy := r :: kb.tboxRBox.hierarchy}}
  | .role r => {kb with tboxRBox := {kb.tboxRBox with assertions := r :: kb.tboxRBox.assertions}}
  | .abox a => {kb with abox := a :: kb.abox}

def translateAxiom : Axiom → Option (List Clause)
  | .subClassOf a b =>
    (translateConcept a).bind fun c => (translateConcept b).map fun e => [.gci c e]
  | .subObjectProperty r s =>
    (translateRole r).bind fun r' => (translateRole s).map fun s' =>
      [.inclusion (Inclusion.toNamedHead r' [] s')]
  | .subObjectPropertyChain (r :: rs) s =>
    (translateRole r).bind fun r' => (rs.mapM translateRole).bind fun rs' =>
      (translateRole s).map fun s' => [.inclusion (Inclusion.toNamedHead r' rs' s')]
  | .inverseObjectProperties r s =>
    (translateRole r).bind fun r' => (translateRole s).map fun s' =>
      [.inclusion (Inclusion.toNamedHead r' [] (Role.flip s')),
       .inclusion (Inclusion.toNamedHead (Role.flip s') [] r')]
  | .objectPropertyDomain r c =>
    (translateRole r).bind fun r' => (translateConcept c).map fun c' => [.gci (.some r' .top) c']
  | .objectPropertyRange r c =>
    (translateRole r).bind fun r' => (translateConcept c).map fun c' =>
      [.gci (.some (Role.flip r') .top) c']
  | .transitiveObjectProperty r => (translateRole r).map fun r' => [.role (.transitive r')]
  | .symmetricObjectProperty r => (translateRole r).map fun r' => [.role (.symmetric r')]
  | .irreflexiveObjectProperty r => (translateRole r).map fun r' => [.role (.irreflexive r')]
  | .reflexiveObjectProperty r => (translateRole r).map fun r' => [.gci .top (.self r')]
  | .asymmetricObjectProperty r => (translateRole r).map fun r' => [.role (.disjoint r' (Role.flip r'))]
  | .classAssertion c a => (translateConcept c).map fun c' => [.abox (.concept c' (individualKey a))]
  | .objectAssertion r a b => (translateRole r).map fun r' =>
    [.abox (.role r' (individualKey a) (individualKey b))]
  | .negativeObjectAssertion r a b => (translateRole r).map fun r' =>
    [.abox (.negRole r' (individualKey a) (individualKey b))]
  | .sameIndividuals as => some ((choosePairs as).map fun (a, b) => .abox (.same (individualKey a) (individualKey b)))
  | .differentIndividuals as =>
    some ((choosePairs as).map fun (a, b) => .abox (.different (individualKey a) (individualKey b)))
  | _ => none

/-- Compile supported object axioms into a reference knowledge base. Unsupported
axioms cause translation failure. The solver applies the separate polarity check. -/
def translateOntology (o : Ontology) : Option KnowledgeBase :=
  (o.mapM translateAxiom).map fun css => css.flatten.foldr Clause.add {}

def decideKB? (kb : KnowledgeBase) : Option Bool :=
  if h : kb.isUniversal = true then some (kb.decideUniversal h) else none

/-- Admission preserves the typed structural and simple-role checks. Rank
regularity is unnecessary for finite grounding. -/
def decideUniversalOntology? (o : Ontology) : Option Bool :=
  (Normalize.normalizeWithDefs o).bind fun (defs, p) =>
    if o.all (WellFormed.checkAxiom defs) && p.checkSimple then
      (translateOntology o).bind decideKB?
    else none

open Sabrina.ALC (InclusionVerdict)

def addSubclass (kb : KnowledgeBase) (c e : Concept) : KnowledgeBase :=
  Clause.add (.gci c e) kb

def prepareSubclass? (o : Ontology) (a b : ClassExpr) :
    Option (KnowledgeBase × Concept × Concept) :=
  let withQuery := .subClassOf a b :: o
  (Normalize.normalizeWithDefs withQuery).bind fun (defs, p) =>
    if withQuery.all (WellFormed.checkAxiom defs) && p.checkSimple then
      (translateOntology o).bind fun kb =>
        (translateConcept a).bind fun c => (translateConcept b).map fun e => (kb, c, e)
    else none

/-- Answer the binary entailment question by checking the counterexample
extension. A satisfiable extension yields `some false`. -/
def decideUniversalEntails? (o : Ontology) (a b : ClassExpr) : Option Bool :=
  (prepareSubclass? o a b).bind fun (kb, c, e) =>
    (decideKB? (kb.withCounterexample c e)).map (! ·)

/-- Entailment and refutation can use base satisfiability and one refutation.
Independence requires both extensions to have models. -/
def groundingVerdict (base : Bool) (counter inclusionCase : Unit → Option Bool) :
    Option InclusionVerdict :=
  if base then
    let result := counter ()
    if result = some false then some .entailed
    else
      match inclusionCase () with
      | some false => some .refuted
      | some true => if result = some true then some .independent else none
      | none => none
  else some .inconsistent

/-- Classify a subclass query when the consistency checks establish a verdict. -/
def decideSubclassUsing? (solve : KnowledgeBase → Option Bool) (o : Ontology) (a b : ClassExpr) : Option InclusionVerdict :=
  (prepareSubclass? o a b).bind fun (kb, c, e) =>
    (solve kb).bind fun sat =>
      groundingVerdict sat (fun () => solve (kb.withCounterexample c e))
        (fun () => solve (addSubclass kb c e))

def decideUniversalSubclass? := decideSubclassUsing? decideKB?

def decideWithBounds? (kb : KnowledgeBase) : Option Bool :=
  decideKB? kb <|> ObjectRoleBounds.decideObjectHierarchy? kb.toOWL

def decideObjectSubclass? := decideSubclassUsing? decideWithBounds?

end Sabrina.OWL2.OWLUniversal
