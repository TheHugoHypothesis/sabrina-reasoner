import Sabrina.Services.Rules.SWRLBoundedModel
import Sabrina.Services.Rules.SWRLReduction
import Sabrina.Logics.ALCH.Hierarchy

/-! Checked admission for the finite natural number slots used by bounded SWRL. -/

namespace Sabrina.OWL2.SWRL.ValueBounds

open Sabrina.OWL2.Datatypes

def directInclusions (o : Ontology) : List (IRI × IRI) :=
  o.flatMap fun
    | .subDataProperty p q => [(p, q)]
    | .equivalentDataProperties ps => ps.flatMap fun p => ps.map (p, ·)
    | _ => []

/-- Reflexive inclusion, including aliases introduced by equivalent properties. -/
def dataIncludes (o : Ontology) (p q : IRI) : Bool :=
  p == q || (Sabrina.ALCH.closeIndexed (directInclusions o)).contains (p, q)

def functionalityBasis (o : Ontology) : List IRI :=
  o.filterMap fun
    | .functionalDataProperty p => some p
    | .dataPropertyDomain p c =>
      if o.contains (.subClassOf c (.dataExact 1 p (.datatype literalDatatype))) then some p
      else none
    | _ => none

def hasNonnegativeRange (o : Ontology) (p : IRI) : Bool :=
  o.any fun
    | .dataPropertyRange q (.datatype dt) =>
      dataIncludes o p q && (integerBounds dt).any fun b =>
        b.lower.any fun lo => decide (0 ≤ lo)
    | _ => false

/-- A property contributes at most one natural number per named subject, as
    justified by the asserted data hierarchy, range, and cardinality axioms. -/
def checkSlot (o : Ontology) (p : IRI) : Bool :=
  p != topDataProperty && (functionalityBasis o).any (dataIncludes o p) &&
    hasNonnegativeRange o p

/-- A functional superproperty covers the values on its subproperties.
    Consider later candidates first so equivalent properties use one slot. -/
def slotRepresentatives (o : Ontology) : List IRI → List IRI
  | [] => []
  | p :: ps =>
    let rest := slotRepresentatives o ps
    if rest.any (dataIncludes o p) then rest else p :: rest

def protectedLiteral (anchor : Nat) (l : Literal) : Bool :=
  match decodeLiteral l with
  | none => false
  | some (.number q) => decide (q.num ≤ (anchor : Int))
  | some _ => true

def checkClass (anchor : Nat) : ClassExpr → Bool
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c |
    .objectMax _ _ c | .objectExact _ _ c => checkClass anchor c
  | .intersection a b | .union a b => checkClass anchor a && checkClass anchor b
  | .dataSome _ r | .dataAll _ r | .dataMin _ _ r | .dataMax _ _ r | .dataExact _ _ r =>
    decide (r = .datatype literalDatatype)
  | .dataValue _ l => protectedLiteral anchor l
  | _ => true

def inclusionAllowed (p q : IRI) : Bool :=
  p != topDataProperty || q == topDataProperty

def cutoffAllowed (anchor : Nat) (b : IntegerBounds) : Bool :=
  b.lower.elim true fun lo => decide (lo ≤ (anchor : Int) + 1)

/-- Check the OWL observations supported by the named data compaction. Integer
    range properties must participate in the finite slot budget. -/
def checkAxiom (anchor : Nat) (props : List IRI) : Axiom → Bool
  | .subClassOf a b => checkClass anchor a && checkClass anchor b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.all (checkClass anchor)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c |
    .classAssertion c _ => checkClass anchor c
  | .subDataProperty p q => inclusionAllowed p q
  | .equivalentDataProperties ps => ps.all fun p => ps.all (inclusionAllowed p)
  | .dataPropertyRange p (.datatype dt) =>
    dt == literalDatatype || dt == xsd "string" ||
      (props.contains p && (integerBounds dt).any (cutoffAllowed anchor))
  | .dataPropertyRange _ _ => false
  | .hasKey c _ ps => checkClass anchor c && ps.isEmpty
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => protectedLiteral anchor l
  | _ => true

def numericRangeProperties (o : Ontology) : List IRI :=
  (o.filterMap fun
    | .dataPropertyRange p (.datatype d) => if (integerBounds d).isSome then some p else none
    | _ => none).eraseDups

/-- The OWL side of admission is fully executable. A successful check
    supplies a finite set of named numeric edges and a compatible remapping. -/
def checkOntology (o : Ontology) (anchor : Nat) (props : List IRI) : Bool :=
  props.all (checkSlot o) && o.all (checkAxiom anchor props)

/-- Every data variable used by a checked rule either has a source in a body
    data property or is the unique output of a successor atom. -/
def hasBodySource (r : SWRLRule) (v : IRI) : Bool :=
  r.body.any fun
    | .dataPropertyAtom _ _ (.var w) => v == w
    | _ => false

def supportedIndividual (names : List IRI) : IArg → Bool
  | .var _ => true
  | .ind (.named a) => names.contains a
  | .ind (.anonymous _ _) => false

def checkPlainAtom (names props : List IRI) (anchor : Nat) : SWRLAtom → Bool
  | .classAtom c a => checkClass anchor c && supportedIndividual names a
  | .objectPropertyAtom _ a b | .sameIndividualAtom a b | .differentIndividualsAtom a b =>
    supportedIndividual names a && supportedIndividual names b
  | .dataPropertyAtom p a (.var _) => props.contains p && supportedIndividual names a
  | .dataPropertyAtom _ a (.lit l) => protectedLiteral anchor l && supportedIndividual names a
  | _ => false

def oneLiteral (l : Literal) : Bool :=
  decide (decodeLiteral l = some (.number 1))

/-- A candidate arithmetic atom and the data variable it can produce. The
    output can also have a body source, in which case this is a comparison. -/
structure SuccessorAtom where
  output : IRI
  input : IRI
  one : Literal
  deriving Repr

def successorAtoms (r : SWRLRule) : Option (Option SuccessorAtom) :=
  match r.body.filter SWRLAtom.isBuiltin with
  | [] => some none
  | [.builtinAtom b [.var out, .var input, .lit k]] =>
    if b == swrlb "add" && oneLiteral k && hasBodySource r input then
      some (some ⟨out, input, k⟩)
    else none
  | _ => none

def checkRule (names props : List IRI) (anchor : Nat) (r : SWRLRule) : Bool :=
  match successorAtoms r with
  | none => false
  | some step =>
    (diagnoseDLSafeRule r).isNone &&
      (r.body.filter fun a => !a.isBuiltin).all (checkPlainAtom names props anchor) &&
      r.head.all (checkPlainAtom names props anchor) &&
      r.headDVars.all (fun v => hasBodySource r v || step.any (·.output == v))

section Rules

variable {i : Interpretation realDatatypeMap} {names props : List IRI}
  {anchor : Nat} {slots : List Nat}

def RuleSlots (i : Interpretation realDatatypeMap)
    (names props : List IRI) (slots : List Nat) : Prop :=
  (∀ p ∈ props, p ≠ topDataProperty) ∧
  ∀ p ∈ props, ∀ a ∈ names, ∀ v, i.dataProperties p (i.individuals (.named a)) v →
    ∃ n ∈ slots, v = naturalValue i n

end Rules

/-- Include the properties observed by integer range axioms and those used
    with data variables in rules. Constant-only assertions can remain on
    other properties, provided the literal is protected by the model map. -/
def boundedProperties (o : Ontology) (rules : List SWRLRule) : List IRI :=
  (numericRangeProperties o ++ rules.flatMap fun r =>
    (r.body ++ r.head).filterMap fun
      | .dataPropertyAtom p _ (.var _) => some p
      | _ => none).eraseDups

def chooseAnchor (o : Ontology) (rules : List SWRLRule) : Nat :=
  (collectKnownLiterals o rules).foldl (fun n l =>
    match decodeLiteral l with
    | some (.number q) => max n q.num.toNat
    | _ => n) 1

structure BoundedInput where
  properties : List IRI
  anchor : Nat
  limit : Nat
  deriving Repr

/-- Check the syntax and derive the size of the proposed finite grounding
    domain. This is an admission diagnostic until the rule transport and
    exact grounding proofs are connected to classification. -/
def admitInput (o : Ontology) (rules : List SWRLRule) (names : List IRI) :
    Except String BoundedInput :=
  let props := boundedProperties o rules
  let anchor := chooseAnchor o rules
  if !props.all (checkSlot o) then
    .error "a SWRL data property lacks a functional nonnegative integer slot"
  else if !o.all (checkAxiom anchor props) then
    .error "an OWL axiom observes data outside the bounded successor fragment"
  else if !rules.all (checkRule names props anchor) then
    .error "a SWRL rule is outside the bounded successor fragment"
  else .ok ⟨props, anchor, anchor + 2 * (names.length * (slotRepresentatives o props).length)⟩

def numeral (n : Nat) : Literal := ⟨toString n, xsd "integer"⟩

def BoundedInput.literals (plan : BoundedInput) : List Literal :=
  (List.range (plan.limit + 1)).map numeral

/-- Check the actual lexical encodings used to build the finite OWL range. -/
def BoundedInput.checkLiterals (plan : BoundedInput) : Bool :=
  (List.range (plan.limit + 1)).all fun n =>
    decide (decodeLiteral (numeral n) = some (.number (Rat.ofInt n)))

def BoundedInput.owlExtension (plan : BoundedInput) (names : List IRI) : Ontology :=
  namedRangeAxioms names plan.properties plan.literals

/-! ### Exact finite grounding -/

abbrev NatEnv := List (IRI × Nat)

def natAssignments (values : List Nat) : List IRI → List NatEnv
  | [] => [[]]
  | v :: vs =>
    let rest := natAssignments values vs
    values.flatMap fun n => rest.map fun env => (v, n) :: env

def literalEnv (e : NatEnv) : List (IRI × Literal) :=
  e.map fun (v, n) => (v, numeral n)

def acceptsAssignment (step : Option SuccessorAtom) (e : NatEnv) : Bool :=
  match step with
  | none => true
  | some s =>
    match e.lookup s.output, e.lookup s.input with
    | some a, some b => a == b + 1
    | _, _ => false

def dataInstance (r : SWRLRule) (e : NatEnv) : SWRLRule :=
  (⟨r.body.filter fun a => !a.isBuiltin, r.head⟩ : SWRLRule).subst [] (literalEnv e)

def InRange (i : Interpretation realDatatypeMap) (names : List IRI)
    (plan : BoundedInput) : Prop :=
  ∀ p ∈ plan.properties, ∀ a ∈ names, ∀ v,
    i.dataProperties p (i.individuals (.named a)) v →
      ∃ n ≤ plan.limit, v = naturalValue i n

def instances (plan : BoundedInput) (r : SWRLRule) (step : Option SuccessorAtom) :
    List SWRLRule :=
  ((natAssignments (List.range (plan.limit + 2)) r.dVars).filter (acceptsAssignment step)).map
    (dataInstance r)

def allInstances (plan : BoundedInput) (rules : List SWRLRule) : List SWRLRule :=
  rules.flatMap fun r =>
    match successorAtoms r with
    | none => []
    | some step => instances plan r step

/-- Verified classifier input for the finite successor fragment. The table
    includes the successor of the upper endpoint for generated rule heads. -/
def lowerBounded (o : Ontology) (rules : List SWRLRule) (names : List IRI) :
    Option (BoundedInput × Ontology) :=
  match admitInput o rules names with
  | .error _ => none
  | .ok plan =>
    if plan.checkLiterals && (BoundedInput.mk [] 0 (plan.limit + 1)).checkLiterals then
      (groundAllRulesNominalSelf names (allInstances plan rules)).map fun axs =>
        (plan, o ++ plan.owlExtension names ++ axs)
    else none

/-! ### Data-free entailments

The compaction behind `lowerBounded` changes only data values, so every axiom whose
truth does not read data properties has the same entailments in the compiled ontology
as in the ontology with its rules. Realization and materialization of the compiled
ontology therefore report exactly the rule-aware class and object facts. -/

/-- Class expressions that never read a data property. -/
def classDataFree : ClassExpr → Bool
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ => true
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c
  | .objectMax _ _ c | .objectExact _ _ c => classDataFree c
  | .intersection a b | .union a b => classDataFree a && classDataFree b
  | _ => false

/-- Axioms whose truth reads no data property. -/
def transferable : Axiom → Bool
  | .subClassOf a b => classDataFree a && classDataFree b
  | .equivalentClasses cs => cs.all classDataFree
  | .classAssertion c _ => classDataFree c
  | .objectAssertion .. | .negativeObjectAssertion .. | .sameIndividuals _
  | .differentIndividuals _ | .subObjectProperty .. => true
  | _ => false

end Sabrina.OWL2.SWRL.ValueBounds
