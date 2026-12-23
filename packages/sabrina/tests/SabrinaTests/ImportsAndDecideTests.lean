import Proofs.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.ImportsAndDecide

/-! Checks of `Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.ImportsAndDecide` on concrete inputs. -/

namespace SabrinaTests.ImportsAndDecide

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.SourceImport
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

-- 8. Canonical OFN serializer round-trip check on an ontology with multiple constructors
private def sampleOnt : Ontology := [
  .subClassOf (.named "http://example.org/A")
    (.objectSome (.inverse "http://example.org/r")
      (.dataMin 2 "http://example.org/d"
        (.restriction (xsd "decimal") [⟨xsd "minExclusive", ⟨"0.5", xsd "decimal"⟩⟩]))),
  .hasKey (.named "http://example.org/A") [.named topObjectProperty] ["http://example.org/d"],
  .classAssertion (.named "http://example.org/A") (.anonymous "doc:0" "b1")
]

private def exPrefix : String :=
  "Prefix(:=<http://example.org/>)\n" ++
  "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n" ++
  "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n" ++
  "Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n"

-- 1. Single-document wider decimal range + annotation/declaration skipping
private def docDecimalSat : String :=
  exPrefix ++
  "Ontology(<http://example.org/dec>\n" ++
  "  Declaration(Class(:Sensor))\n" ++
  "  AnnotationAssertion(<http://example.org/label> :Sensor \"Sensor\"@en)\n" ++
  "  SubClassOf(Annotation(<http://example.org/note> \"ok\") :Sensor\n" ++
  "    DataSomeValuesFrom(:temp DatatypeRestriction(xsd:decimal xsd:minExclusive \"0.0\"^^xsd:decimal xsd:maxExclusive \"1.0\"^^xsd:decimal)))\n" ++
  "  ClassAssertion(:Sensor :s1)\n" ++
  ")\n"

-- 2. Same-document anonymous individual _:x collides (UNSAT)
private def docSameBnodeUnsat : String :=
  exPrefix ++
  "Ontology(<http://example.org/sameBnode>\n" ++
  "  ClassAssertion(:A _:x)\n" ++
  "  ClassAssertion(ObjectComplementOf(:A) _:x)\n" ++
  ")\n"

-- 3. Cross-document anonymous individual _:x does NOT collide (SAT per W3C OWL 2 §5.6.2!)
private def docBnodeRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/rootBnode>\n" ++
  "  Import(<http://example.org/importedBnode>)\n" ++
  "  ClassAssertion(:A _:x)\n" ++
  ")\n"

private def docBnodeImp : String :=
  exPrefix ++
  "Ontology(<http://example.org/importedBnode>\n" ++
  "  ClassAssertion(ObjectComplementOf(:A) _:x)\n" ++
  ")\n"

-- 4. Diamond + cyclic imports matched by versionIRI and ontologyIRI
private def docCycleRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/cycRoot> <http://example.org/cycRoot/v1>\n" ++
  "  Import(<http://example.org/modA/v2>)\n" ++
  "  Import(<http://example.org/modB>)\n" ++
  "  ClassAssertion(:Root :a)\n" ++
  ")\n"

private def docModA : String :=
  exPrefix ++
  "Ontology(<http://example.org/modA> <http://example.org/modA/v2>\n" ++
  "  Import(<http://example.org/shared>)\n" ++
  "  Import(<http://example.org/cycRoot/v1>)\n" ++
  "  SubClassOf(:Root DataSomeValuesFrom(:score DatatypeRestriction(xsd:decimal xsd:minInclusive \"1.5\"^^xsd:decimal)))\n" ++
  ")\n"

private def docModB : String :=
  exPrefix ++
  "Ontology(<http://example.org/modB>\n" ++
  "  Import(<http://example.org/shared>)\n" ++
  "  SubClassOf(:Root DataAllValuesFrom(:score DatatypeRestriction(xsd:decimal xsd:maxExclusive \"1.5\"^^xsd:decimal)))\n" ++
  ")\n"

private def docShared : String :=
  exPrefix ++
  "Ontology(<http://example.org/shared>\n" ++
  "  FunctionalDataProperty(:score)\n" ++
  ")\n"

private def cycleLib : List (IRI × String) := [
  ("http://example.org/keyA", docModA),
  ("http://example.org/keyB", docModB),
  ("http://example.org/keyShared", docShared)
]

-- 6. Cross-import HasKey + decimal interval + owl:topObjectProperty + canonical rdf:XMLLiteral
private def docFullRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/fullRoot>\n" ++
  "  Import(<http://example.org/fullBase>)\n" ++
  "  ClassAssertion(:Item :i1)\n" ++
  "  ClassAssertion(:Item :i2)\n" ++
  "  DifferentIndividuals(:i1 :i2)\n" ++
  "  DataPropertyAssertion(:code :i1 \"0.5\"^^xsd:decimal)\n" ++
  "  DataPropertyAssertion(:code :i2 \"0.50\"^^xsd:decimal)\n" ++
  "  DataPropertyAssertion(:xml :i1 \"<doc a=\\\"1\\\" b=\\\"2\\\"></doc>\"^^rdf:XMLLiteral)\n" ++
  ")\n"

private def docFullBase : String :=
  exPrefix ++
  "Ontology(<http://example.org/fullBase>\n" ++
  "  HasKey(:Item (owl:topObjectProperty) (:code))\n" ++
  ")\n"

-- 7. The stricter XML gate rejects non-canonical <doc/> in imported document
private def docBadXMLImp : String :=
  exPrefix ++
  "Ontology(<http://example.org/badXML>\n" ++
  "  DataPropertyAssertion(:xml :i1 \"<doc/>\"^^rdf:XMLLiteral)\n" ++
  ")\n"

private def docBadXMLRoot : String :=
  exPrefix ++
  "Ontology(<http://example.org/badXMLRoot>\n" ++
  "  Import(<http://example.org/badXML>)\n" ++
  ")\n"

private def nonSimpleCardinalityABox : String :=
  exPrefix ++ r#"Ontology(
    TransitiveObjectProperty(:r)
    ClassAssertion(ObjectMaxCardinality(1 :r) :a)
  )"#

-- The inverse-square chain forces r(a,b) from r(b,a) and r(b,b).
private def converseChainCase (extra : String) : String :=
  exPrefix ++ r#"Ontology(
    SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:r) ObjectInverseOf(:r)) :r)
    ObjectPropertyAssertion(:r :b :a)
    ObjectPropertyAssertion(:r :b :b)
    DifferentIndividuals(:a :b)
    "# ++ extra ++ ")"

private def inverseHeadCase : String :=
  exPrefix ++ r#"Ontology(
    SubObjectPropertyOf(ObjectPropertyChain(:r :r) ObjectInverseOf(:r))
    ObjectPropertyAssertion(:r :b :a)
    ObjectPropertyAssertion(:r :b :b)
    NegativeObjectPropertyAssertion(ObjectInverseOf(:r) :b :a)
  )"#

private def converseImport : String :=
  exPrefix ++ r#"Ontology(<http://example.org/chains>
    SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(:r) ObjectInverseOf(:r)) :r)
    ClassAssertion(ObjectComplementOf(:C) _:x)
  )"#

private def unrankedScopedRoot (extra : String) : String :=
  exPrefix ++ r#"Ontology(
    Import(<http://example.org/chains>)
    ClassAssertion(:C _:x)
    "# ++ extra ++ ")"

private def converseCatalog : List (IRI × String) :=
  [("http://example.org/chains", converseImport)]

private def subtypeLengthCase (count range : String) : String :=
  exPrefix ++ "Ontology(Declaration(DataProperty(:p)) Declaration(NamedIndividual(:a)) " ++
    "ClassAssertion(DataMinCardinality(" ++ count ++ " :p " ++ range ++ ") :a))"

private def bothSubtypeLengthSpellings (subtype facets count : String)
    (wrap : String → String) (expected : Bool) : Bool :=
  let direct := "DatatypeRestriction(xsd:" ++ subtype ++ " " ++ facets ++ ")"
  let rewritten := "DataIntersectionOf(xsd:" ++ subtype ++
    " DatatypeRestriction(xsd:string " ++ facets ++ "))"
  [direct, rewritten].all fun range =>
    (decideWellFormedSourceClosure? (subtypeLengthCase count (wrap range)) []).map Prod.snd ==
      some expected

-- The only one-character Name outside NCName is ":". It cannot fill two slots.
private def outsideNCName (range : String) : String :=
  "DataIntersectionOf(" ++ range ++ " DataComplementOf(xsd:NCName))"

private def namePatternRestriction (base pattern : String) (facets : String := "") : String :=
  "DatatypeRestriction(xsd:" ++ base ++ " xsd:pattern \"" ++ pattern ++ "\"^^xsd:string " ++ facets ++ ")"

private def decideStringRange (count range : String) : Option Bool :=
  (decideWellFormedSourceClosure? (subtypeLengthCase count range) []).map Prod.snd

private def namePatternOver (pattern values : String) : String :=
  "DataIntersectionOf(" ++ namePatternRestriction "string" pattern ++ " DataOneOf(" ++ values ++ "))"

private def irrationalRange : String :=
  "DataIntersectionOf(owl:real DataComplementOf(owl:rational))"

private def boundedIrrationalRange (facets : String) : String :=
  "DataIntersectionOf(DatatypeRestriction(owl:real " ++ facets ++
    ") DataComplementOf(owl:rational))"

private def openRealUnit : String :=
  boundedIrrationalRange r#"xsd:minExclusive "0"^^xsd:integer xsd:maxExclusive "1"^^xsd:integer"#

private def realKeyCase (range : String) : String :=
  exPrefix ++ r#"Ontology(
    Declaration(Class(:A))
    Declaration(NamedIndividual(:a))
    Declaration(NamedIndividual(:b))
    Declaration(NamedIndividual(:owner))
    Declaration(ObjectProperty(:ownedBy))
    Declaration(DataProperty(:p))
    DifferentIndividuals(:a :b)
    ClassAssertion(:A :a)
    ClassAssertion(:A :b)
    ObjectPropertyAssertion(:ownedBy :a :owner)
    ObjectPropertyAssertion(:ownedBy :b :owner)
    HasKey(:A (:ownedBy) (:p))
    SubClassOf(:A DataSomeValuesFrom(:p "# ++ range ++ ")))"

private def realImport : String :=
  exPrefix ++ "Ontology(<http://example.org/real-ranges> Declaration(Datatype(:Irrational)) " ++
    "DatatypeDefinition(:Irrational " ++ irrationalRange ++ "))"

private def realImportRoot : String :=
  exPrefix ++ r#"Ontology(
    Import(<http://example.org/real-ranges>)
    Declaration(DataProperty(:p))
    Declaration(NamedIndividual(:a))
    ClassAssertion(DataMinCardinality(2 :p :Irrational) :a)
  )"#

private def decideOrderedRange (count range : String) : Option Bool :=
  (decideRealSourceClosure? (subtypeLengthCase count range) []).map Prod.snd

private def adjacentFloatRange : String :=
  r#"DatatypeRestriction(xsd:float xsd:minInclusive "1"^^xsd:float
    xsd:maxInclusive "1.00000011920928955078125"^^xsd:float)"#

private def adjacentDoubleRange : String :=
  r#"DatatypeRestriction(xsd:double xsd:minInclusive "1"^^xsd:double
    xsd:maxInclusive "1.0000000000000002220446049250313080847263336181640625"^^xsd:double)"#

private def signedZeroRange : String :=
  r#"DatatypeRestriction(xsd:float xsd:minInclusive "-0.0"^^xsd:float xsd:maxInclusive "0.0"^^xsd:float)"#

private def nanRange : String :=
  r#"DataIntersectionOf(xsd:double DataComplementOf(
    DatatypeRestriction(xsd:double xsd:maxInclusive "INF"^^xsd:double)))"#

private def localSingletonRange : String :=
  r#"DatatypeRestriction(xsd:dateTime xsd:minInclusive "2000-01-01T12:00:00"^^xsd:dateTime
    xsd:maxInclusive "2000-01-01T12:00:00"^^xsd:dateTime)"#

private def dateAtMixedBound (localSeconds : String) : String :=
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:dateTime xsd:minInclusive "2000-01-01T00:00:00Z"^^xsd:dateTime)
    DataOneOf("2000-01-01T14:00:"# ++ localSeconds ++ r#""^^xsd:dateTime))"#

private def tinyLocalInterval : String :=
  r#"DatatypeRestriction(xsd:dateTime xsd:minExclusive "2000-01-01T12:00:00"^^xsd:dateTime
    xsd:maxExclusive "2000-01-01T12:00:00.0001"^^xsd:dateTime)"#

private def sameZonedInstant : String :=
  r#"DatatypeRestriction(xsd:dateTimeStamp
    xsd:minInclusive "2000-01-01T12:00:00Z"^^xsd:dateTimeStamp
    xsd:maxInclusive "2000-01-01T13:00:00+01:00"^^xsd:dateTimeStamp)"#

private def finitePatternRange : String :=
  r#"DataIntersectionOf(DataOneOf("ab"^^xsd:string "ac"^^xsd:string "za"^^xsd:string)
    DatatypeRestriction(xsd:string xsd:pattern "a[b-c]"^^xsd:string))"#

private def finiteLanguageRange : String :=
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral xsd:length "3"^^xsd:integer rdf:langRange "EN"^^xsd:string)
    DataOneOf("cat@en-US"^^rdf:PlainLiteral "dog@en"^^rdf:PlainLiteral
      "perro@es"^^rdf:PlainLiteral "fish@en-GB"^^rdf:PlainLiteral))"#

private def finiteUnicodePatternRange : String :=
  r#"DataIntersectionOf(
    DataOneOf("é1"^^xsd:string "𐐀2"^^xsd:string "ab"^^xsd:string)
    DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "[a-z]+"^^xsd:string)))"#

#guard (decideSourceClosure? docDecimalSat []).map Prod.snd == some true

#guard (decideWellFormedSourceClosure? docDecimalSat []).map Prod.snd == some true

#guard (decideSourceClosure? docSameBnodeUnsat []).map Prod.snd == some false

-- A bare string is the OWL 2 shorthand for rdf:PlainLiteral with no language tag.
#guard (parseSourceDocument "doc:0"
    r#"Ontology(DataPropertyAssertion(<http://example.org/p> <http://example.org/a> "abc"))"#).map
    (·.ontology) ==
  some [.dataAssertion "http://example.org/p" (.named "http://example.org/a") ⟨"abc@", rdf "PlainLiteral"⟩]

#guard (decideSourceClosure? docBnodeRoot [("http://example.org/importedBnode", docBnodeImp)]).map Prod.snd == some true

-- Conflict across cyclic diamond imports (score ≥ 1.5 ∧ score < 1.5) -> UNSAT
#guard (decideSourceClosure? docCycleRoot cycleLib).map Prod.snd == some false

-- Closure contains all 4 unique documents
#guard (resolveSourceImports docCycleRoot cycleLib).map (fun c => c.docs.length) == some 4

-- 5. Missing import rejected with none
#guard (decideSourceClosure? docCycleRoot [("http://example.org/keyA", docModA)]).isNone == true

-- "0.5" and "0.50" denote the same decimal + HasKey(Item, (topObjectProperty), (code)) forces i1 = i2 -> UNSAT
#guard (decideSourceClosure? docFullRoot [("http://example.org/fullBase", docFullBase)]).map Prod.snd == some false

#guard (decideSourceClosure? docBadXMLRoot [("http://example.org/badXML", docBadXMLImp)]).isNone == true

#guard (parseSourceDocument "doc:0"
  (renderCanonicalOFN sampleOnt (some "http://example.org/o") (some "http://example.org/o/v1")
    ["http://example.org/imp"])).map (fun d => (d.ontologyIRI, d.versionIRI, d.imports, d.ontology)) ==
  some (some "http://example.org/o", some "http://example.org/o/v1", ["http://example.org/imp"], sampleOnt)

-- Both source adapters keep unsupported input separate from contradictory ABoxes.
#guard (decideWellFormedSourceClosure? docSameBnodeUnsat []).map Prod.snd == some false

#guard (decideWellFormedSourceClosure? docBnodeRoot
    [("http://example.org/importedBnode", docBnodeImp)]).map Prod.snd == some true

#guard (decideWellFormedSourceClosure? docBnodeRoot []).isNone

#guard (decideWellFormedSourceClosure? docBadXMLRoot [("http://example.org/badXML", docBadXMLImp)]).isNone

#guard (decideSourceClosure? nonSimpleCardinalityABox []).isNone

#guard (decideWellFormedSourceClosure? nonSimpleCardinalityABox []).isNone

#guard (decideSourceClosure? (exPrefix ++ "Ontology(ClassAssertion(:A))") []).isNone

#guard (decideUniversalSourceClosure? (converseChainCase "") []).map Prod.snd == some true

#guard (decideSourceClosure? (converseChainCase "") []).map Prod.snd == some true

#guard (decideSourceClosure?
  (converseChainCase "ClassAssertion(ObjectAllValuesFrom(:r owl:Nothing) :a)") []).map Prod.snd == some false

#guard (decideUniversalSourceClosure?
  (converseChainCase "ClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :a)") []).isNone

#guard (decideSourceClosure?
  (converseChainCase "ClassAssertion(ObjectSomeValuesFrom(:r owl:Thing) :a)") []).map Prod.snd == some true

#guard (decideWellFormedSourceClosure? (converseChainCase "") []).isNone

#guard (decideUniversalSourceClosure? inverseHeadCase []).map Prod.snd == some false

#guard (decideSourceClosure? (unrankedScopedRoot "") converseCatalog).map Prod.snd == some true

#guard (decideSourceClosure?
  (unrankedScopedRoot "ClassAssertion(ObjectComplementOf(:C) _:x)") converseCatalog).map Prod.snd == some false

#guard (decideSourceClosure? (unrankedScopedRoot "") []).isNone

-- All six string subtypes support direct length bounds through the strict source adapter.
#guard ["normalizedString", "token", "language", "NMTOKEN", "Name", "NCName"].all fun subtype =>
  bothSubtypeLengthSpellings subtype
    "xsd:minLength \"1\"^^xsd:integer xsd:maxLength \"2\"^^xsd:integer" "2" id true

#guard bothSubtypeLengthSpellings "Name" "xsd:length \"1\"^^xsd:integer" "1" outsideNCName true

#guard bothSubtypeLengthSpellings "Name" "xsd:length \"1\"^^xsd:integer" "2" outsideNCName false

-- A restriction nested inside a complement excludes the one-character candidate.
#guard bothSubtypeLengthSpellings "Name" "xsd:length \"1\"^^xsd:integer" "1" (fun range =>
  "DataIntersectionOf(DataOneOf(\":\"^^xsd:string) DataComplementOf(" ++ range ++ "))") false

-- Latin-1 and supplementary-plane starts count as distinct values.
#guard decideStringRange "2" (namePatternOver r"\\i" r#""é"^^xsd:NCName "𐐀"^^xsd:Name"#) == some true

#guard decideStringRange "3" (namePatternOver r"\\i" r#""é"^^xsd:NCName "𐐀"^^xsd:Name"#) == some false

-- U+00B7 is a continuation character. U+037E is in a gap in the XML tables.
#guard decideStringRange "1" (namePatternOver r"\\i" r#""·"^^xsd:string"#) == some false

#guard decideStringRange "1" (namePatternOver r"\\c" r#""·"^^xsd:string"#) == some true

#guard decideStringRange "1" (namePatternOver r"\\c" r#"";"^^xsd:string"#) == some false

#guard decideStringRange "1" (namePatternOver r"\\c+" r#""·é"^^xsd:string"#) == some true

-- An NCName constraint still excludes colons, and the pattern combines with length.
#guard decideStringRange "1" ("DataIntersectionOf(" ++ namePatternRestriction "NCName" r"\\i\\c*"
    r#"xsd:length "2"^^xsd:integer"# ++ r#" DataOneOf("é·"^^xsd:string))"#) == some true

#guard decideStringRange "1" ("DataIntersectionOf(" ++ namePatternRestriction "NCName" r"\\i\\c*"
    r#"xsd:length "2"^^xsd:integer"# ++ r#" DataOneOf(":é"^^xsd:string))"#) == some false

-- Among single-character ASCII NCNames, only "_" fails xsd:language.
-- The second witness therefore needs the Unicode character sampler.
#guard decideStringRange "2" ("DataIntersectionOf(" ++ namePatternRestriction "NCName" r"\\i" ++
    " DataComplementOf(xsd:language))") == some true

-- General XSD patterns are now admitted by the exact cyclic solver; malformed patterns return none.
#guard decideStringRange "1" (namePatternRestriction "string" "[a-z]+") == some true

#guard decideStringRange "1" (namePatternRestriction "string" "[a-z") == none

-- Irrational values are usable in Boolean ranges without having literal spellings.
#guard decideStringRange "1" irrationalRange == some true

#guard decideStringRange "3" openRealUnit == some true

#guard decideStringRange "1" (boundedIrrationalRange
  r#"xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer"#) == some false

#guard decideStringRange "2" ("DataIntersectionOf(" ++ openRealUnit ++
  r#" DataComplementOf(DatatypeRestriction(owl:real xsd:minExclusive "0.5"^^xsd:decimal)))"#) ==
  some true

#guard decideStringRange "1" ("DataIntersectionOf(" ++ irrationalRange ++
  r#" DataOneOf("1/2"^^owl:rational "0.6"^^xsd:decimal))"#) == some false

-- Two distinct irrational values satisfy the mixed key. One rational value cannot.
#guard (decideWellFormedSourceClosure? (realKeyCase openRealUnit) []).map Prod.snd == some true

#guard (decideWellFormedSourceClosure? (realKeyCase
  r#"DatatypeRestriction(owl:real xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer)"#)
  []).map Prod.snd == some false

-- The cut-semantics entry point exercises the verified datatype reduction.
#guard (decideRealSourceClosure? (subtypeLengthCase "3" openRealUnit) []).map Prod.snd == some true

#guard (decideRealSourceClosure? (realKeyCase openRealUnit) []).map Prod.snd == some true

#guard (decideRealSourceClosure? (realKeyCase
  r#"DatatypeRestriction(owl:real xsd:minInclusive "1"^^xsd:integer xsd:maxInclusive "1"^^xsd:integer)"#)
  []).map Prod.snd == some false

#guard (decideRealSourceClosure? realImportRoot
  [("http://example.org/real-ranges", realImport)]).map Prod.snd == some true

#guard decideOrderedRange "2" adjacentFloatRange == some true

#guard decideOrderedRange "3" adjacentFloatRange == some false

#guard decideOrderedRange "2" adjacentDoubleRange == some true

#guard decideOrderedRange "3" adjacentDoubleRange == some false

#guard decideOrderedRange "2" signedZeroRange == some true

#guard decideOrderedRange "3" signedZeroRange == some false

#guard decideOrderedRange "1" nanRange == some true

#guard decideOrderedRange "2" nanRange == some false

#guard decideOrderedRange "1" localSingletonRange == some true

#guard decideOrderedRange "2" localSingletonRange == some false

#guard decideOrderedRange "1" (dateAtMixedBound "00") == some false

#guard decideOrderedRange "1" (dateAtMixedBound "00.0001") == some true

#guard decideOrderedRange "3" tinyLocalInterval == some true

-- Timezone offsets contribute distinct values even at the same ordered instant.
#guard decideOrderedRange "2" sameZonedInstant == some true

#guard decideOrderedRange "2" finitePatternRange == some true

#guard decideOrderedRange "3" finitePatternRange == some false

#guard decideOrderedRange "2" finiteLanguageRange == some true

#guard decideOrderedRange "3" finiteLanguageRange == some false

#guard decideOrderedRange "2" finiteUnicodePatternRange == some true

#guard decideOrderedRange "3" finiteUnicodePatternRange == some false

-- Unbounded xsd:pattern, rdf:langRange, length, subtype, and Boolean combinations.
#guard decideOrderedRange "2" r#"DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)"# == some true

#guard decideOrderedRange "3" r#"DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)"# == some false

#guard decideOrderedRange "3"
  r#"DatatypeRestriction(xsd:string xsd:pattern "a*"^^xsd:string xsd:maxLength "2"^^xsd:integer)"# == some true

#guard decideOrderedRange "4"
  r#"DatatypeRestriction(xsd:string xsd:pattern "a*"^^xsd:string xsd:maxLength "2"^^xsd:integer)"# == some false

#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:string xsd:pattern "a.*"^^xsd:string)
    DatatypeRestriction(xsd:string xsd:pattern "b.*"^^xsd:string))"# == some false

-- Complement of patterns: {"a","b","c"} \ {"a","b"} has exactly 1 value.
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:string xsd:pattern "a|b|c"^^xsd:string)
    DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)))"# == some true

#guard decideOrderedRange "2"
  r#"DataIntersectionOf(
    DatatypeRestriction(xsd:string xsd:pattern "a|b|c"^^xsd:string)
    DataComplementOf(DatatypeRestriction(xsd:string xsd:pattern "a|b"^^xsd:string)))"# == some false

-- String subtypes combined with general xsd:pattern.
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(xsd:NCName DatatypeRestriction(xsd:string xsd:pattern "[0-9]+"^^xsd:string))"# == some false

#guard decideOrderedRange "1"
  r#"DatatypeRestriction(xsd:token xsd:pattern " a|a  b"^^xsd:string)"# == some false

#guard decideOrderedRange "1"
  r#"DatatypeRestriction(xsd:token xsd:pattern "a b|a  b"^^xsd:string)"# == some true

#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:token xsd:pattern "a b|a  b"^^xsd:string)"# == some false

#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:language xsd:pattern "[a-z]{2}-[A-Z]{2}"^^xsd:string)"# == some true

#guard decideOrderedRange "1"
  r#"DatatypeRestriction(xsd:language xsd:pattern "[0-9]+"^^xsd:string)"# == some false

-- rdf:langRange on rdf:PlainLiteral: subsumption, disjointness, complements, and length/pattern mixes.
#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en-US"^^xsd:string)
    DataComplementOf(DatatypeRestriction(rdf:PlainLiteral rdf:langRange "EN"^^xsd:string)))"# == some false

#guard decideOrderedRange "2"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en"^^xsd:string)
    DataComplementOf(DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en-US"^^xsd:string)))"# == some true

#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en"^^xsd:string)
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "fr"^^xsd:string))"# == some false

#guard decideOrderedRange "1"
  r#"DataIntersectionOf(
    DatatypeRestriction(rdf:PlainLiteral rdf:langRange "en"^^xsd:string)
    xsd:string)"# == some false

#guard decideOrderedRange "3"
  r#"DatatypeRestriction(rdf:PlainLiteral xsd:length "0"^^xsd:integer rdf:langRange "en"^^xsd:string)"# == some true

#guard decideOrderedRange "2"
  r#"DatatypeRestriction(rdf:PlainLiteral xsd:pattern "hi|ok"^^xsd:string rdf:langRange "en"^^xsd:string)"# == some true

-- xsd:anyURI with xsd:pattern and length facets.
#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:anyURI xsd:pattern "http://(a|b)"^^xsd:string)"# == some true

#guard decideOrderedRange "3"
  r#"DatatypeRestriction(xsd:anyURI xsd:pattern "http://(a|b)"^^xsd:string)"# == some false

#guard decideOrderedRange "2"
  r#"DatatypeRestriction(xsd:anyURI xsd:pattern "https://[a-z]+"^^xsd:string xsd:maxLength "10"^^xsd:integer)"# == some true

-- Mixed HasKey with xsd:pattern: singleton pattern forces a = b (UNSAT), two-value pattern is SAT.
#guard (decideRealSourceClosure? (realKeyCase
  r#"DatatypeRestriction(xsd:string xsd:pattern "only"^^xsd:string)"#) []).map Prod.snd == some false

#guard (decideRealSourceClosure? (realKeyCase
  r#"DatatypeRestriction(xsd:string xsd:pattern "one|two"^^xsd:string)"#) []).map Prod.snd == some true

end SabrinaTests.ImportsAndDecide
