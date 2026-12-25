import Sabrina.Frontend.Preprocess.Locality

/-!
Property axioms that no class axiom and no assertion can use.

An ontology that imports the OBO relations declares domains, ranges, chains and characteristics of many
properties that its classes never mention (32 of 36 in `ore_ont_10926`). Interpreting such a property as empty
satisfies all of them, so they can go: this is the ⊥-local module of the property axioms, for the properties of
the other axioms. Saturation would put every one of these domains and ranges on every node.
-/

namespace Sabrina.OWL2.ModuleExtraction

open Sabrina.OWL2
open Sabrina.OWL2.Profile

/-- Axioms about properties alone, with the class of a domain or range. -/
def isPropertyAxiom : Axiom → Bool
  | .subObjectProperty .. | .subObjectPropertyChain .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties .. | .objectPropertyDomain ..
  | .objectPropertyRange .. | .functionalObjectProperty .. | .inverseFunctionalObjectProperty ..
  | .reflexiveObjectProperty .. | .irreflexiveObjectProperty .. | .symmetricObjectProperty ..
  | .asymmetricObjectProperty .. | .transitiveObjectProperty .. | .subDataProperty ..
  | .equivalentDataProperties .. | .disjointDataProperties .. | .dataPropertyDomain ..
  | .dataPropertyRange .. | .functionalDataProperty .. => true
  | _ => false

/-- The properties of some expressions. -/
structure UsedProperties where
  obj : Std.HashSet IRI := {}
  data : Std.HashSet IRI := {}

namespace UsedProperties

def addObj (u : UsedProperties) (r : ObjectProperty) : UsedProperties :=
  let { obj, data } := u
  { obj := obj.insert (objPropIRI r), data }

def addData (u : UsedProperties) (p : IRI) : UsedProperties :=
  let { obj, data } := u
  { obj, data := data.insert p }

def addExpr : ClassExpr → UsedProperties → UsedProperties
  | .named _, u | .oneOf _, u => u
  | .complement a, u => addExpr a u
  | .intersection a b, u | .union a b, u => addExpr b (addExpr a u)
  | .objectSome r a, u | .objectAll r a, u | .objectMin _ r a, u | .objectMax _ r a, u
  | .objectExact _ r a, u => addExpr a (u.addObj r)
  | .objectValue r _, u | .objectSelf r, u => u.addObj r
  | .dataSome p _, u | .dataAll p _, u | .dataValue p _, u | .dataMin _ p _, u | .dataMax _ p _, u
  | .dataExact _ p _, u => u.addData p

/-- The properties of an axiom that is not a property axiom. -/
def addAxiom (u : UsedProperties) : Axiom → UsedProperties
  | .subClassOf a b => addExpr b (addExpr a u)
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.foldl (fun u c => addExpr c u) u
  | .hasKey c rs ds => ds.foldl addData (rs.foldl addObj (addExpr c u))
  | .classAssertion c _ => addExpr c u
  | .objectAssertion r _ _ | .negativeObjectAssertion r _ _ => u.addObj r
  | .dataAssertion p _ _ | .negativeDataAssertion p _ _ => u.addData p
  | _ => u

end UsedProperties

/-- `o` without the property axioms that are not in `kept`, which lists them in the order of `o`. The order of the
axioms decides the order of the search, so it must not change (`ore_ont_9540` takes twice as long otherwise). -/
def keepInOrder : Ontology → Ontology → Ontology → Ontology
  | [], kept, acc => acc.reverseAux kept
  | a :: o, kept, acc =>
    if isPropertyAxiom a then
      match kept with
      | k :: kept' => if a = k then keepInOrder o kept' (a :: acc) else keepInOrder o (k :: kept') acc
      | [] => keepInOrder o [] acc
    else keepInOrder o kept (a :: acc)

/-- Drop the property axioms that are local once the properties of the other axioms are fixed. -/
def dropUnusedPropertyAxioms (o : Ontology) : Ontology :=
  let props := o.filter isPropertyAxiom
  if props.isEmpty then o else
  let rest := o.filter (!isPropertyAxiom ·)
  let used := rest.foldl UsedProperties.addAxiom {}
  let seed : Sig :=
    { cls := props.flatMap fun a => (axiomSig a).cls, obj := used.obj.toList, data := used.data.toList }
  keepInOrder o (extractBotModuleFast props seed).1 []

end Sabrina.OWL2.ModuleExtraction
