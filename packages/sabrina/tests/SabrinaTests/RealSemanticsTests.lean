import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Semantics.Rules.RealTransfer

/-! # The runtime condition for the official semantics

`Ontology.realFree` and `SWRL.rulesRealFree` decide when a `datatypeMap` answer is an answer
under `realDatatypeMap` (`satisfiable_real_iff`, `entails_real_iff`,
`SWRL.satisfiableWithRules_real_iff`). -/

namespace SabrinaTests.RealSemanticsTests

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SWRL

private def A : ClassExpr := .named "http://example.org/A"
private def B : ClassExpr := .named "http://example.org/B"
private def p : IRI := "http://example.org/p"
private def xsdInteger : IRI := "http://www.w3.org/2001/XMLSchema#integer"
private def lit : Literal := ⟨"1", xsdInteger⟩

-- Object-only and ordinary data axioms are real-free.
#guard Ontology.realFree [.subClassOf A B, .dataPropertyRange p (.datatype xsdInteger),
  .subClassOf A (.dataSome p (.complement (.datatype xsdInteger))), .dataAssertion p (.named "a") lit]
-- `SubDataPropertyOf(p, owl:topDataProperty)` holds in every model, so it is allowed.
#guard Ontology.realFree [.subDataProperty p topDataProperty]
-- `owl:real` atoms, other uses of `owl:topDataProperty` and datatype definitions are not.
#guard !Ontology.realFree [.subClassOf A (.dataSome p (.datatype owlReal))]
#guard !Ontology.realFree [.subClassOf A (.dataSome p (.restriction owlReal []))]
#guard !Ontology.realFree [.subClassOf A (.dataAll topDataProperty (.datatype xsdInteger))]
#guard !Ontology.realFree [.subDataProperty topDataProperty p]
#guard !Ontology.realFree [.datatypeDefinition "http://example.org/D" (.datatype xsdInteger)]

-- Rules: object atoms and data atoms on literals are real-free; built-ins and data variables are not.
#guard rulesRealFree [⟨[.classAtom A (.var "x"), .objectPropertyAtom (.named "http://example.org/r") (.var "x") (.var "y")],
  [.classAtom B (.var "y")]⟩]
#guard rulesRealFree [⟨[.dataPropertyAtom p (.var "x") (.lit lit)], [.classAtom B (.var "x")]⟩]
#guard !rulesRealFree [⟨[.dataPropertyAtom p (.var "x") (.var "v")], [.classAtom B (.var "x")]⟩]
#guard !rulesRealFree [⟨[.builtinAtom "http://www.w3.org/2003/11/swrlb#greaterThan" [.lit lit, .lit lit]],
  [.classAtom B (.ind (.named "a"))]⟩]

-- The bridge itself.
example (o : Ontology) (h : o.realFree = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o := satisfiable_real_iff h

end SabrinaTests.RealSemanticsTests
