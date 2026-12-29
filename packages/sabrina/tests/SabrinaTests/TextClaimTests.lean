import Lean.Data.Json
import Sabrina.CLI.OFNQuery
import Sabrina.CLI.SessionMain

/-! End-to-end tests that `Claim.ofText` ties `lean_verified: true` and `text_verified: true`
    to the raw `.ofn` text via `FunctionalSyntaxFast.parseDocumentWithId_sound` and
    `FunctionalSyntaxSpec.Reads`, and leaves `text_verified: false` when parsing is not proved
    (RDF/XML, Turtle, multi-file `Import(...)`), when the document is rewritten (invalid
    restrictions, dropped SQWRL queries), or when session assertions modify the loaded TBox. -/

namespace SabrinaTests.TextClaimTests

open Lean Sabrina.OWL2 Sabrina.CLI

private def ofnDoc : String :=
  "Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/o>\n" ++
  "Declaration(Class(:A))\nDeclaration(Class(:B))\nDeclaration(NamedIndividual(:a))\n" ++
  "SubClassOf(:A :B)\nClassAssertion(:A :a)\n)"

private def unsatOfnDoc : String :=
  "Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/u>\n" ++
  "DisjointClasses(:A :B)\nClassAssertion(:A :a)\nClassAssertion(:B :a)\n)"

private def ttlDoc : String :=
  "@prefix : <http://ex.org/> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n" ++
  "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n" ++
  "<http://ex.org/o> a owl:Ontology .\n:A a owl:Class ; rdfs:subClassOf :B .\n:B a owl:Class .\n"

private def rdfDoc : String :=
  "<?xml version=\"1.0\"?>\n" ++
  "<rdf:RDF xmlns=\"http://ex.org/\" xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" " ++
  "xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\">\n" ++
  "<owl:Ontology rdf:about=\"http://ex.org/o\"/>\n" ++
  "<owl:Class rdf:about=\"http://ex.org/A\"><rdfs:subClassOf rdf:resource=\"http://ex.org/B\"/></owl:Class>\n" ++
  "<owl:Class rdf:about=\"http://ex.org/B\"/>\n</rdf:RDF>\n"

private def flags (j : Json) : String × Option Bool × Option Bool :=
  ((j.getObjValAs? String "verdict").toOption.getD "",
   (j.getObjValAs? Bool "lean_verified").toOption,
   (j.getObjValAs? Bool "text_verified").toOption)

-- 1. Self-contained `.ofn`: consistency, query, classify (full & summary), realize, materialize, explain
#guard flags (OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "o", toJson ofnDoc])).2 ==
  ("SATISFIABLE", some true, some true)

#guard flags (OFNQuery.run (Json.arr #[toJson OFNQuery.requestFormat, toJson "o", toJson ofnDoc,
    toJson "ClassAssertion(:B :a)"])).2 ==
  ("ENTAILED", some true, some true)

#guard flags (OFNQuery.runClassifyDocument "o" ofnDoc [] false 2 false).2 ==
  ("CLASSIFIED", some true, some true)

#guard flags (OFNQuery.runClassifyDocument "o" ofnDoc [] false 2 true).2 ==
  ("CLASSIFIED", some true, some true)

#guard flags (OFNQuery.runRealize (Json.arr #[toJson OFNQuery.realizeFormat, toJson "o", toJson ofnDoc])).2 ==
  ("REALIZED", some true, some true)

#guard flags (OFNQuery.runMaterializeDocument "o" ofnDoc [] false .ofn {} 2).2.1 ==
  ("MATERIALIZED", some true, some true)

#guard flags (OFNQuery.runExplainDocument "o" ofnDoc (some "ClassAssertion(:B :a)") [] false (some 5)).2 ==
  ("EXPLAINED", some true, some true)

#guard flags (OFNQuery.runExplainDocument "u" unsatOfnDoc none [] false (some 5)).2 ==
  ("EXPLAINED", some true, some true)

-- 2. Turtle & RDF/XML: verified for the parsed document, not yet for the raw text
#guard flags (OFNQuery.runClassifyDocument "o" ttlDoc [] false 2 true).2 ==
  ("CLASSIFIED", some true, some false)

#guard flags (OFNQuery.runClassifyDocument "o" rdfDoc [] false 2 true).2 ==
  ("CLASSIFIED", some true, some false)

-- 3. Multi-document `.ofn` with `Import(...)`: verified for the resolved closure, not single-text
#guard
  let base := "Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/base>\nSubClassOf(:A :B)\n)"
  let root := "Prefix(:=<http://ex.org/>)\nOntology(<http://ex.org/root>\nImport(<http://ex.org/base>)\nSubClassOf(:B :C)\n)"
  flags (OFNQuery.runClassifyDocument "root" root [("http://ex.org/base", base)] false 2 true).2 ==
    ("CLASSIFIED", some true, some false)

-- 4. Invalid restriction in `.ofn`: both `lean_verified` and `text_verified` are false
#guard
  let bad := "Prefix(:=<http://ex.org/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n" ++
    "Ontology(<http://ex.org/b>\n" ++
    "SubClassOf(:A DataSomeValuesFrom(:p DatatypeRestriction(xsd:float xsd:maxInclusive \"7.3\"^^xsd:double)))\n)"
  flags (OFNQuery.runClassifyDocument "b" bad [] false 2 true).2 ==
    ("CLASSIFIED", some false, some false)

-- 4b. Dropped SQWRL query in `.ofn`: verified for the remaining rules, not the unchanged raw text
#guard
  let sqwrl :=
    "Prefix(:=<http://ex.org/>)\nPrefix(swrl:=<http://www.w3.org/2003/11/swrl#>)\n" ++
    "Prefix(sqwrl:=<http://sqwrl.stanford.edu/ontologies/built-ins/3.4/sqwrl.owl#>)\n" ++
    "Ontology(<http://ex.org/s>\nSubClassOf(:A :B)\n" ++
    "DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(BuiltInAtom(sqwrl:select Variable(:x))))\n)"
  flags (OFNQuery.runClassifyDocument "s" sqwrl [] false 2 true).2 ==
    ("CLASSIFIED", some true, some false)

-- 5. Session: `text_verified: true` on unchanged `.ofn` TBox, `false` while an assertion is active,
--    and `true` again once that assertion is retracted
#guard
  let line := fun (fields : List (String × String)) =>
    (Json.mkObj (fields.map fun (k, v) => (k, toJson v))).compress
  let rs := SessionMain.replies [
    line [("cmd", "load_tbox"), ("ofn", ofnDoc)],
    line [("cmd", "check_consistency")],
    line [("cmd", "query"), ("ofn", "ClassAssertion(:B :a)")],
    line [("cmd", "classify")],
    line [("cmd", "realize")],
    line [("cmd", "explain"), ("ofn", "ClassAssertion(:B :a)")],
    line [("cmd", "assert"), ("id", "f1"), ("ofn", "ClassAssertion(:A :b)")],
    line [("cmd", "query"), ("ofn", "ClassAssertion(:B :b)")],
    line [("cmd", "retract"), ("id", "f1")],
    line [("cmd", "query"), ("ofn", "ClassAssertion(:B :a)")]]
  let answers := rs.filterMap fun j =>
    if (j.getObjVal? "verdict").toOption.isSome then some (flags j) else none
  answers == [
    ("SATISFIABLE", some true, some true),
    ("ENTAILED", some true, some true),
    ("CLASSIFIED", some true, some true),
    ("REALIZED", some true, some true),
    ("EXPLAINED", some true, some true),
    ("ENTAILED", some true, some false),
    ("ENTAILED", some true, some true)]

end SabrinaTests.TextClaimTests
