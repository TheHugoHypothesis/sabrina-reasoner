import SabrinaTests.SWRL.Base

/-! Classification with rules of many variables, SQWRL queries, SWRLTab. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### 12. Lazy CEGAR Classification for High-Arity Multi-Variable SWRL Rules -/

-- 12a. Consistent ontology with 30 individuals and a 4-variable cyclic SWRL rule
--      (30^4 = 810,000 groundings, exceeding the 20,000 eager budget):
--      `runClassifyDocument` automatically engages `classifyWithSWRLCEGAR` and certifies it.
private def cegarConsistentDoc : String :=
  let indDecls := String.intercalate "\n  " ((List.range 30).map fun k => s!"ClassAssertion(ex:Node ex:n{k})")
  s!"
Prefix(ex:=<http://example.org/cegar#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/cegar/consistent>
  Declaration(Class(ex:Node))
  Declaration(Class(ex:Special))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  SubClassOf(ex:Special ex:Node)
  {indDecls}
  ObjectPropertyAssertion(ex:r ex:n0 ex:n1)
  ObjectPropertyAssertion(ex:r ex:n1 ex:n2)
  ObjectPropertyAssertion(ex:r ex:n2 ex:n3)
  ObjectPropertyAssertion(ex:r ex:n3 ex:n0)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:a))
    )
    Head(
      ObjectPropertyAtom(ex:s Variable(var:a) Variable(var:c))
      ObjectPropertyAtom(ex:s Variable(var:b) Variable(var:d))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.runClassifyDocument "cegar-consistent" cegarConsistentDoc [] false 2 true
  c == 0 && jsonFieldStr j "verdict" == "CLASSIFIED"

-- 12b. Base-consistent ontology made INCONSISTENT by a 4-variable cyclic SWRL rule
--      over 30 individuals (exceeding the 20,000 eager budget):
--      CEGAR lazily discovers the single violated 4-cycle and proves INCONSISTENT_ONTOLOGY.
private def cegarInconsistentDoc : String :=
  let indDecls := String.intercalate "\n  " ((List.range 30).map fun k => s!"ClassAssertion(ex:Node ex:n{k})")
  s!"
Prefix(ex:=<http://example.org/cegar#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/cegar/inconsistent>
  Declaration(Class(ex:Node))
  Declaration(Class(ex:Flagged))
  Declaration(Class(ex:Safe))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  DisjointClasses(ex:Flagged ex:Safe)
  {indDecls}
  ClassAssertion(ex:Safe ex:n0)
  ObjectPropertyAssertion(ex:r ex:n0 ex:n1)
  ObjectPropertyAssertion(ex:r ex:n1 ex:n2)
  ObjectPropertyAssertion(ex:r ex:n2 ex:n3)
  ObjectPropertyAssertion(ex:r ex:n3 ex:n0)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:a))
    )
    Head(
      ClassAtom(ex:Flagged Variable(var:a))
      ObjectPropertyAtom(ex:s Variable(var:b) Variable(var:d))
    )
  )
)
"

#guard
  let (c, j) := OFNQuery.runClassifyDocument "cegar-inconsistent" cegarInconsistentDoc [] false 2 true
  c == 0 && jsonFieldStr j "verdict" == "INCONSISTENT_ONTOLOGY"

-- 12c. Lazy CEGAR discovers a new TBox subsumption (`Anchor ⊑ Target`) induced by a
--      4-variable cyclic SWRL rule over 30 individuals.
private def cegarSubsumptionDoc : String :=
  let indDecls := String.intercalate "\n  " ((List.range 30).map fun k => s!"ClassAssertion(ex:Node ex:n{k})")
  s!"
Prefix(ex:=<http://example.org/cegar#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/cegar/subsumption>
  Declaration(Class(ex:Node))
  Declaration(Class(ex:Anchor))
  Declaration(Class(ex:Target))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  EquivalentClasses(ex:Anchor ObjectOneOf(ex:n0))
  {indDecls}
  ObjectPropertyAssertion(ex:r ex:n0 ex:n1)
  ObjectPropertyAssertion(ex:r ex:n1 ex:n2)
  ObjectPropertyAssertion(ex:r ex:n2 ex:n3)
  ObjectPropertyAssertion(ex:r ex:n3 ex:n0)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:a))
    )
    Head(
      ClassAtom(ex:Target Variable(var:a))
      ObjectPropertyAtom(ex:s Variable(var:b) Variable(var:d))
    )
  )
)
"

#guard
  match parseDocument cegarSubsumptionDoc with
  | .ok doc =>
    match Sabrina.OWL2.SWRL.classifyRulesCEGAR doc.ontology doc.declarations doc.rules 2 false with
    | some (h, _) =>
      h.consistent &&
      h.subsumptions.contains ("http://example.org/cegar#Anchor", "http://example.org/cegar#Target") &&
      !h.subsumptions.contains ("http://example.org/cegar#Target", "http://example.org/cegar#Anchor")
    | none => false
  | .error _ => false

/-! SQWRL queries (`sqwrl:select` and friends) are dropped before reasoning and counted
    in `ignored_sqwrl_queries`; ordinary rules in the same document are kept. -/
private def sqwrlDoc : String := "Prefix(:=<http://example.org/sqwrl#>)
Prefix(sqwrl:=<http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#>)
Ontology(<http://example.org/sqwrl>
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(NamedIndividual(:a))
ClassAssertion(:A :a)
DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(BuiltInAtom(sqwrl:select Variable(:x)) ClassAtom(:B Variable(:x))))
DLSafeRule(Body(ClassAtom(:B Variable(:x))) Head(ClassAtom(:A Variable(:x))))
)
"

#guard
  match parseDocument sqwrlDoc with
  | .ok doc => (doc.rules.filter Sabrina.CLI.isSQWRLQuery).length == 1 &&
      (doc.rules.filter (!Sabrina.CLI.isSQWRLQuery ·)).length == 1
  | .error _ => false

#guard
  let (code, j) := OFNQuery.runClassifyDocument "sqwrl" sqwrlDoc [] false 2 true
  code == 0 &&
  (j.getObjValAs? String "verdict").toOption == some "CLASSIFIED" &&
  (j.getObjValAs? Nat "ignored_sqwrl_queries").toOption == some 1 &&
  (j.getObjValAs? Nat "swrl_rules").toOption == some 1

/-! SWRL profiles: SWRLTab meta built-ins are rejected by name under `dl-safe` and given
    the stratified semantics under `swrltab`; `bounded-successor` is classification-only. -/
#guard SWRLProfile.names.all fun n => (SWRLProfile.ofName? n).map (·.name) == some n
#guard DLProfile.names.all fun n => (DLProfile.ofName? n).map (·.name) == some n

private def swrltabDoc : String := "Prefix(:=<http://example.org/tab#>)
Prefix(abox:=<http://swrl.stanford.edu/ontologies/built-ins/3.3/abox.owl#>)
Prefix(tbox:=<http://swrl.stanford.edu/ontologies/built-ins/3.3/tbox.owl#>)
Ontology(<http://example.org/tab>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:Q))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:x)) Declaration(NamedIndividual(:y)) Declaration(NamedIndividual(:z)) Declaration(NamedIndividual(:w))
SubClassOf(:B :A)
ClassAssertion(:B :x) ClassAssertion(:A :y) ObjectPropertyAssertion(:r :x :y)
ClassAssertion(:C :z) ClassAssertion(:D :w) ObjectPropertyAssertion(:r :z :w)
DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:e1) Variable(:e2)) BuiltInAtom(abox:hasClass Variable(:e1) Variable(:H1)) BuiltInAtom(abox:hasClass Variable(:e2) Variable(:H2)) BuiltInAtom(tbox:isSubClassOf Variable(:H1) Variable(:H2))) Head(ClassAtom(:Q Variable(:e1))))
)
"

private def jsonStrContains (j : Json) (key sub : String) : Bool :=
  match j.getObjValAs? String key with
  | .ok v => (v.splitOn sub).length > 1
  | .error _ => false

#guard
  let (code, j) := OFNQuery.runClassifyDocument "tab" swrltabDoc [] false 2 true (swrlProfile := .dlSafe)
  code == 2 && jsonStrContains j "reason" "needs the swrltab SWRL profile"

#guard
  let (code, _, out?) := OFNQuery.runMaterializeDocument "tab" swrltabDoc [] false .ofn {} 2 {} .swrltab
  code == 0 &&
  match out? with
  | some txt =>
    (txt.splitOn "ClassAssertion(<http://example.org/tab#Q> <http://example.org/tab#x>)").length > 1 &&
    (txt.splitOn "ClassAssertion(<http://example.org/tab#Q> <http://example.org/tab#z>)").length == 1
  | none => false

#guard
  let (code, j) := OFNQuery.runClassifyDocument "tab" swrltabDoc [] false 2 true (swrlProfile := .swrltab)
  code == 0 && (j.getObjValAs? Nat "swrltab_meta_rules").toOption == some 1

#guard
  let (code, j, _) := OFNQuery.runMaterializeDocument "tab" swrltabDoc [] false .ofn {} 2 {} .boundedSuccessor
  code == 2 && jsonStrContains j "reason" "needs the swrltab SWRL profile"

end SabrinaTests.SWRL
