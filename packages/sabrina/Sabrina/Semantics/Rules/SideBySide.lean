import Sabrina.Semantics.Rules.SWRL

/-!
# The part of an ontology that no rule can reach

DL-safe rules only speak about named individuals. `beside o` is what the axioms of `o` say about
all other objects: without the assertions, and with every nominal empty. A model of it can stand
beside a model of `o` with rules, with no edge between the two, and together they are a model of
`o` with the rules again (`Proofs.Semantics.Rules.SideBySide`). So with rules that are consistent
with `o`, a named class is below another only if it is in `beside o`.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2

/-- `c` for an object that is no individual and has no edge to one: nominals are empty. -/
def besideClass : ClassExpr → ClassExpr
  | .oneOf _ | .objectValue _ _ => .named nothing
  | .complement c => .complement (besideClass c)
  | .intersection a b => .intersection (besideClass a) (besideClass b)
  | .union a b => .union (besideClass a) (besideClass b)
  | .objectSome r c => .objectSome r (besideClass c)
  | .objectAll r c => .objectAll r (besideClass c)
  | .objectMin n r c => .objectMin n r (besideClass c)
  | .objectMax n r c => .objectMax n r (besideClass c)
  | .objectExact n r c => .objectExact n r (besideClass c)
  | c => c

/-- What an axiom says about objects beside the individuals: nothing for assertions and keys. -/
def besideAxiom : Axiom → Option Axiom
  | .subClassOf a b => some (.subClassOf (besideClass a) (besideClass b))
  | .equivalentClasses cs => some (.equivalentClasses (cs.map besideClass))
  | .disjointClasses cs => some (.disjointClasses (cs.map besideClass))
  | .disjointUnion h cs => some (.disjointUnion h (cs.map besideClass))
  | .objectPropertyDomain r c => some (.objectPropertyDomain r (besideClass c))
  | .objectPropertyRange r c => some (.objectPropertyRange r (besideClass c))
  | .dataPropertyDomain r c => some (.dataPropertyDomain r (besideClass c))
  | .hasKey .. | .sameIndividuals _ | .differentIndividuals _ | .classAssertion ..
  | .objectAssertion .. | .negativeObjectAssertion .. | .dataAssertion ..
  | .negativeDataAssertion .. => none
  | ax => some ax

def beside (o : Ontology) : Ontology := o.filterMap besideAxiom

/-! ## Clearing individual-defined classes

When the only class expressions in `o` that name individuals are `EquivalentClasses` definitions
equating named classes `E` to nominals (so `beside o` forces every class of `E` empty) and no other
axiom of `beside o` mentions any class of `E` except on the left of `SubClassOf`, clearing every
class of `E` to empty turns any model of `o` into a model of `beside o`. Then `beside o` entails no
new subsumption `a ⊑ b` with `a ∉ E`, and `classifyBetween` need not classify `beside o`. -/

/-- Whether a class expression mentions no class of `E`. -/
def classAvoids (E : List IRI) : ClassExpr → Bool
  | .named c => !E.contains c
  | .complement c => classAvoids E c
  | .intersection a b | .union a b => classAvoids E a && classAvoids E b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => classAvoids E c
  | _ => true

/-- Whether an axiom mentions no class of `E`. -/
def axiomAvoids (E : List IRI) : Axiom → Bool
  | .subClassOf a b => classAvoids E a && classAvoids E b
  | .equivalentClasses cs | .disjointClasses cs => cs.all (classAvoids E)
  | .disjointUnion h cs => !E.contains h && cs.all (classAvoids E)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => classAvoids E c
  | _ => true

/-- Whether `besideAxiom ax` holds whenever every class of `E` is cleared to empty in a model of `ax`. -/
def axiomClearable (E : List IRI) (ax : Axiom) : Bool :=
  match besideAxiom ax with
  | none => true
  | some b =>
    match b with
    | .subClassOf (.named c) _ => E.contains c || (b == ax && axiomAvoids E ax)
    | .equivalentClasses cs =>
      (cs.any (· == .named nothing) &&
       cs.all fun c => c == .named nothing || match c with
         | .named n => E.contains n
         | _ => false) ||
      (b == ax && axiomAvoids E ax)
    | _ => b == ax && axiomAvoids E ax

/-- Named classes that `beside o` clears to empty while preserving every other axiom of `o`. -/
def besideClearable? (o : Ontology) : Option (List IRI) :=
  let E := ((o.filterMap fun ax =>
    match besideAxiom ax with
    | some (.equivalentClasses cs) =>
      if besideAxiom ax == some ax then none
      else if cs.any (· == .named nothing) then
        some (cs.filterMap fun
          | .named n => if n != thing && n != nothing then some n else none
          | _ => none)
      else none
    | _ => none).flatten).eraseDups
  if E.isEmpty then none
  else if E.all (fun c => c != thing && c != nothing) && o.all (axiomClearable E) then some E
  else none

/-! ## When it applies

The universal properties relate the two sides, and a datatype or a literal that the datatype map
does not know may mean something else on each side. -/

/-- Not the universal object property. -/
def roleApart : ObjectProperty → Bool
  | .named r | .inverse r => r != topObjectProperty

section
variable (knownType : IRI → Bool) (knownLit : Literal → Bool)

def rangeApart : DataRange → Bool
  | .datatype r => knownType r
  | .complement r => rangeApart r
  | .intersection a b | .union a b => rangeApart a && rangeApart b
  | .oneOf ls => ls.all knownLit
  | .restriction t _ => knownType t

def classApart : ClassExpr → Bool
  | .named _ | .oneOf _ => true
  | .complement c => classApart c
  | .intersection a b | .union a b => classApart a && classApart b
  | .objectSome r c | .objectAll r c | .objectMin _ r c | .objectMax _ r c
  | .objectExact _ r c => roleApart r && classApart c
  | .objectValue r _ | .objectSelf r => roleApart r
  | .dataSome r t | .dataAll r t | .dataMin _ r t | .dataMax _ r t | .dataExact _ r t =>
    r != topDataProperty && rangeApart knownType knownLit t
  | .dataValue r l => r != topDataProperty && knownLit l

def axiomApart : Axiom → Bool
  | .subClassOf a b => classApart knownType knownLit a && classApart knownType knownLit b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
    cs.all (classApart knownType knownLit)
  | .subObjectProperty r s => s == .named topObjectProperty || (roleApart r && roleApart s)
  | .subObjectPropertyChain rs s => s == .named topObjectProperty || (rs.all roleApart && roleApart s)
  | .equivalentObjectProperties rs | .disjointObjectProperties rs => rs.all roleApart
  | .inverseObjectProperties r s => roleApart r && roleApart s
  | .objectPropertyDomain r c | .objectPropertyRange r c =>
    roleApart r && classApart knownType knownLit c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r | .reflexiveObjectProperty r
  | .irreflexiveObjectProperty r | .symmetricObjectProperty r | .asymmetricObjectProperty r
  | .transitiveObjectProperty r => roleApart r
  | .subDataProperty r s => s == topDataProperty || (r != topDataProperty && s != topDataProperty)
  | .equivalentDataProperties rs | .disjointDataProperties rs => rs.all (· != topDataProperty)
  | .dataPropertyDomain r c => r != topDataProperty && classApart knownType knownLit c
  | .dataPropertyRange r t => r != topDataProperty && rangeApart knownType knownLit t
  | .functionalDataProperty r => r != topDataProperty
  | .datatypeDefinition _ _ => false
  | .hasKey c rs ds => classApart knownType knownLit c && rs.all roleApart && ds.all (· != topDataProperty)
  | .sameIndividuals _ | .differentIndividuals _ => true
  | .classAssertion c _ => classApart knownType knownLit c
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => roleApart r
  | .dataAssertion r _ _ | .negativeDataAssertion r _ _ => r != topDataProperty

/-- An atom reads the same with the second model beside the first. -/
def atomApart : SWRLAtom → Bool
  | .classAtom c _ => classApart knownType knownLit c
  | .objectPropertyAtom r _ _ => roleApart r
  | .dataPropertyAtom p _ _ => p != topDataProperty
  | _ => true

/-- Each data variable of the body has a value that an individual has. -/
def ruleApart (r : SWRLRule) : Bool :=
  r.body.all (atomApart knownType knownLit) && r.head.all (atomApart knownType knownLit) &&
  r.dVars.all fun v => r.body.any fun
    | .dataPropertyAtom _ _ (.var w) => w == v
    | _ => false

end

end Sabrina.OWL2.SWRL
