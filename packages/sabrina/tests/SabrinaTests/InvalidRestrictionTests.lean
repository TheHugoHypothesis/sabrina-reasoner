import Lean.Data.Json
import Sabrina.CLI.OFNQuery
import Sabrina.CLI.SessionMain

/-! Datatype restrictions that OWL 2 does not allow are read as unknown datatypes, with a warning and without
    verification; the strict profile refuses them. -/

namespace SabrinaTests.InvalidRestrictionTests

open Lean Sabrina.OWL2 Sabrina.CLI

private def doc (axs : List String) : String := "Prefix(:=<http://ex.org/>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Ontology(<http://ex.org/o>\n" ++ "\n".intercalate axs ++ ")"

/-- A malformed pattern: XSD has no escape `\~`. -/
private def badPattern : String := "DatatypeRestriction(xsd:string xsd:pattern \"\\\\~[0-9]*\")"
/-- A bound of another datatype. -/
private def badBound : String := "DatatypeRestriction(xsd:float xsd:maxInclusive \"7.3\"^^xsd:double)"
private def goodBound : String := "DatatypeRestriction(xsd:float xsd:maxInclusive \"7.3\"^^xsd:float)"

/-- Verdict, `lean_verified` and the number of warnings. -/
private def shown (j : Json) : String × Option Bool × Nat :=
  ((j.getObjValAs? String "verdict").toOption.getD "", (j.getObjValAs? Bool "lean_verified").toOption,
    ((j.getObjValAs? (Array String) "warnings").toOption.getD #[]).size)

private def ask (axs : List String) (query : List String) : String × Option Bool × Nat :=
  shown (OFNQuery.run (Json.arr (#[toJson OFNQuery.requestFormat, toJson "o", toJson (doc axs)] ++
    (query.map toJson).toArray))).2

private def classify (strict : Bool) (axs : List String) : String × Option Bool × Nat :=
  shown (OFNQuery.runClassifyDocument "o" (doc axs) [] strict 2 true).2

private def gene : List String := [s!"DataPropertyRange(:code {badPattern})",
  "SubClassOf(:Gene DataSomeValuesFrom(:code rdfs:Literal))"]
private def small (r : String) : List String := [s!"SubClassOf(:A DataSomeValuesFrom(:size {r}))",
  s!"SubClassOf(DataSomeValuesFrom(:size {r}) :Small)"]

#guard classify false (gene ++ small badBound) == ("CLASSIFIED", some false, 2)
#guard classify true ("Declaration(Class(:Gene)) Declaration(DataProperty(:code))" :: gene) == ("UNSUPPORTED", some false, 0)
-- No class is impossible because of the restriction
#guard (ask gene ["SubClassOf(:Gene <http://www.w3.org/2002/07/owl#Nothing>)"]).1 != "ENTAILED"
-- The same restriction is the same datatype, in the document and in a question
#guard ask (small badBound) ["SubClassOf(:A :Small)"] == ("ENTAILED", some false, 1)
#guard ask (small badBound) [s!"SubClassOf(:A DataSomeValuesFrom(:size {badBound}))"] == ("ENTAILED", some false, 1)
-- Another one is not
#guard (ask (small badBound) [s!"SubClassOf(:A DataSomeValuesFrom(:size {badBound.replace "7.3" "7.4"}))"]).1 !=
  "ENTAILED"
-- What it restricts is still known: no string is an integer
#guard ask (gene ++ ["DataPropertyAssertion(:code :a \"5\"^^xsd:integer)"]) [] == ("INCONSISTENT_ONTOLOGY", some false, 1)
-- And so are its valid facets
#guard ask [s!"DataPropertyRange(:size DatatypeRestriction(xsd:float xsd:minInclusive \"8\"^^xsd:float " ++
    "xsd:maxInclusive \"9\"^^xsd:double))", "DataPropertyAssertion(:size :a \"7\"^^xsd:float)"] [] ==
  ("INCONSISTENT_ONTOLOGY", some false, 1)
-- A valid document has no warning
#guard classify false (small goodBound) == ("CLASSIFIED", some true, 0)
#guard ask (small goodBound) ["SubClassOf(:A :Small)"] == ("ENTAILED", some true, 0)
-- A question alone can hold such a restriction
#guard ask (small goodBound) [s!"SubClassOf(ObjectIntersectionOf(:A DataSomeValuesFrom(:size {badBound})) :Small)"] ==
  ("ENTAILED", some false, 1)

private def session (axs : List String) (cmds : List (List (String × String))) : List (String × Option Bool × Nat) :=
  let line := fun (fields : List (String × String)) => (Json.mkObj (fields.map fun (k, v) => (k, toJson v))).compress
  ((SessionMain.replies (line [("cmd", "load_tbox"), ("ofn", doc axs)] :: cmds.map line)).drop 1).filterMap
    fun j => if (j.getObjVal? "verdict").toOption.isSome then some (shown j) else none

-- In a session a question takes the label only from its own answer, an assertion from all that follow
#guard session (small goodBound) [[("cmd", "query"), ("ofn", s!"SubClassOf(ObjectIntersectionOf(:A DataSomeValuesFrom(:size {badBound})) :Small)")],
    [("cmd", "query"), ("ofn", "SubClassOf(:A :Small)")],
    [("cmd", "assert"), ("id", "f"), ("ofn", s!"ClassAssertion(DataSomeValuesFrom(:size {badBound}) :a)")],
    [("cmd", "query"), ("ofn", "SubClassOf(:A :Small)")]] ==
  [("ENTAILED", some false, 1), ("ENTAILED", some true, 0), ("ENTAILED", some false, 1)]

private def hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

private def explainJusts (axs : List String) (q? : Option String) : String × Option Bool × String :=
  let j := (OFNQuery.runExplainDocument "o" (doc axs) q? [] false (some 5)).2
  let (v, lv, _) := shown j
  let js := (j.getObjVal? "justifications").toOption.map Json.compress |>.getD ""
  (v, lv, js)

-- `--explain` prints the original restriction axiom rather than `urn:sabrina:unknown-restriction:`
#guard
  let (v, lv, js) := explainJusts (small badBound) (some "SubClassOf(:A :Small)")
  v == "EXPLAINED" && lv == some false &&
    !hasSubstr js "urn:sabrina:unknown-restriction:" &&
    hasSubstr js "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#float>"

#guard
  let (v, lv, js) := explainJusts (gene ++ ["DataPropertyAssertion(:code :a \"5\"^^xsd:integer)"]) none
  v == "EXPLAINED" && lv == some false &&
    !hasSubstr js "urn:sabrina:unknown-restriction:" &&
    hasSubstr js "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#string>"

-- Session `explain` also prints original axioms for both TBox and asserted invalid restrictions
#guard
  let line := fun (fields : List (String × String)) => (Json.mkObj (fields.map fun (k, v) => (k, toJson v))).compress
  let rs := SessionMain.replies [
    line [("cmd", "load_tbox"), ("ofn", doc (small badBound))],
    line [("cmd", "assert"), ("id", "f1"), ("ofn", s!"ClassAssertion(DataSomeValuesFrom(:size {badBound}) :a)")],
    line [("cmd", "explain"), ("ofn", "ClassAssertion(:Small :a)")]]
  match rs.getLast? with
  | some j =>
    let js := (j.getObjVal? "justifications").toOption.map Json.compress |>.getD ""
    (j.getObjValAs? String "verdict").toOption == some "EXPLAINED" &&
      !hasSubstr js "urn:sabrina:unknown-restriction:" &&
      hasSubstr js "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#float>"
  | none => false

-- Counting over an invalid restriction in `--explain` (both UNSAT and SAT)
#guard
  let axs : List String := [
    s!"ClassAssertion(DataMinCardinality(2 :size {badBound}) :a)",
    s!"ClassAssertion(DataMaxCardinality(1 :size {badBound}) :a)"]
  let (v, lv, js) := explainJusts axs none
  v == "EXPLAINED" && lv == some false &&
    !hasSubstr js "urn:sabrina:unknown-restriction:" &&
    hasSubstr js "DatatypeRestriction(<http://www.w3.org/2001/XMLSchema#float>"

#guard
  let axs : List String := [s!"ClassAssertion(DataMinCardinality(2 :size {badBound}) :a)"]
  let (v, lv, _) := explainJusts axs none
  v == "SATISFIABLE" && lv == some false

end SabrinaTests.InvalidRestrictionTests
