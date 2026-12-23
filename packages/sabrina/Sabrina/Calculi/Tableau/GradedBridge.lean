import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Logics.Graded.Search

/-! Embed the original typed graded fragment into OWL 2. The fragment treats
names as uninterpreted symbols, including strings that spell reserved OWL
IRIs. Its symbols are embedded under a fresh namespace and the logical top
and bottom constructors use their standard OWL denotations. -/

namespace Sabrina.OWL2.GradedBridge

open Sabrina.ALC (OrientedRole RoleTheory)
open Sabrina.RoleChains (Chain)

def symbolNamespace : String := "urn:sabrina:graded:"

def symbol (s : String) : IRI := symbolNamespace ++ s

def readSymbol (s : IRI) : String :=
  String.ofList (s.toList.drop symbolNamespace.toList.length)

def role (r : OrientedRole) : ObjectProperty :=
  if r.2 then .inverse (symbol r.1) else .named (symbol r.1)

def concept : Sabrina.Graded.Concept → ClassExpr
  | .top => .named thing
  | .bottom => .named nothing
  | .lit s true => .named (symbol s)
  | .lit s false => .complement (.named (symbol s))
  | .nom a true => .oneOf [.named (symbol a)]
  | .nom a false => .complement (.oneOf [.named (symbol a)])
  | .self r true => .objectSelf (.named (symbol r))
  | .self r false => .complement (.objectSelf (.named (symbol r)))
  | .conj a b => .intersection (concept a) (concept b)
  | .disj a b => .union (concept a) (concept b)
  | .some r c => .objectSome (.named (symbol r)) (concept c)
  | .all r c => .objectAll (.named (symbol r)) (concept c)
  | .min n r c => .objectMin n (.named (symbol r)) (concept c)
  | .max n r c => .objectMax n (.named (symbol r)) (concept c)

def inclusion (q : Sabrina.Graded.Inclusion) : Axiom :=
  .subClassOf (concept q.sub) (concept q.sup)

def roleInclusion (rs : OrientedRole × OrientedRole) : Axiom :=
  .subObjectProperty (role rs.1) (role rs.2)

def chain (c : Chain) : Axiom :=
  .subObjectPropertyChain (c.body.map role) (.named (symbol c.head))

def roleCharsAxioms (chars : Sabrina.Graded.RoleChars) : Ontology :=
  chars.reflexive.map (fun r => .reflexiveObjectProperty (.named (symbol r))) ++
  chars.irreflexive.map (fun r => .irreflexiveObjectProperty (.named (symbol r))) ++
  chars.asymmetric.map (fun r => .asymmetricObjectProperty (.named (symbol r))) ++
  chars.disjoint.map (fun p => .disjointObjectProperties [role p.1, role p.2])

def ontology (rules : RoleTheory) (chains : List Chain) (tbox : Sabrina.Graded.TBox)
    (chars : Sabrina.Graded.RoleChars := {}) : Ontology :=
  rules.map roleInclusion ++ chains.map chain ++ roleCharsAxioms chars ++ tbox.map inclusion

def reduct {d : DatatypeMap} (i : Interpretation d) : Sabrina.ALC.Interpretation where
  Domain := i.Object
  nonempty := i.objectNonempty
  atom s x := i.classes (symbol s) x
  role r x y := i.objectProperties (symbol r) x y

def reductNom {d : DatatypeMap} (i : Interpretation d) : String → i.Object :=
  fun a => i.individuals (.named (symbol a))

/-- Every graded object model extends to an interpretation over any fixed
    datatype map. An extra data value keeps the data domain nonempty. -/
noncomputable def extend (d : DatatypeMap) (i : Sabrina.ALC.Interpretation)
    (nom : String → i.Domain := fun _ => Classical.choice i.nonempty) : Interpretation d where
  Object := i.Domain
  objectNonempty := i.nonempty
  Data := Option d.Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes r x := if r = thing then True else if r = nothing then False else i.atom (readSymbol r) x
  objectProperties r x y :=
    if r = topObjectProperty then True else if r = bottomObjectProperty then False
    else i.role (readSymbol r) x y
  dataProperties r _ _ := r = topDataProperty
  individuals
    | .named a => nom (readSymbol a)
    | .anonymous _ _ => Classical.choice i.nonempty
  datatypes t y := t = literalDatatype ∨ ∃ v, d.valueSpace t v ∧ some v = y
  literalValue := d.lexicalValue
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
    intro _ _
    decide
  literalDatatypeExt := by simp
  datatypeAgreement := by
    intro t ht y
    have hn : t ≠ literalDatatype := fun e => d.literal_not_builtin (e ▸ ht)
    simp [hn]

def verdictClaim (d : DatatypeMap) (rules : RoleTheory) (chains : List Chain)
    (tbox : Sabrina.Graded.TBox) (q : Sabrina.Graded.Inclusion)
    (chars : Sabrina.Graded.RoleChars := {}) : Sabrina.ALC.InclusionVerdict → Prop
  | .entailed => Satisfiable d (ontology rules chains tbox chars) ∧
      Entails d (ontology rules chains tbox chars) [inclusion q]
  | .refuted => Satisfiable d (ontology rules chains tbox chars) ∧
      ¬ Satisfiable d (ontology rules chains (q :: tbox) chars)
  | .independent => ¬ Entails d (ontology rules chains tbox chars) [inclusion q] ∧
      Satisfiable d (ontology rules chains (q :: tbox) chars)
  | .inconsistent => ¬ Satisfiable d (ontology rules chains tbox chars)

end Sabrina.OWL2.GradedBridge
