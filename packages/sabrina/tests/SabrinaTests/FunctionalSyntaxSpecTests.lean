import Sabrina.Frontend.IO.FunctionalSyntax
import Sabrina.Frontend.IO.FunctionalSyntaxFast

/-! Regression tests for Stage 2 Functional-Style Syntax conformance:
    - Extensions E1–E5 accepted identically by `FunctionalSyntax` and `FunctionalSyntaxFast`
    - Item C fixes (`#` comment outside `<...>`/`"..."`, `\r`-terminated comment)
    - Item D newly rejected inputs (invalid escapes, non-XML chars, `@ en` and non-BCP47
      language tags, missing Step-6 separators, minimum arities, relative `<IRI>`, empty `_:`). -/

namespace SabrinaTests.FunctionalSyntaxSpecTests

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax (ParsedDocument)

private def docEq (a b : ParsedDocument) : Bool :=
  a.prefixes == b.prefixes &&
  a.ontologyIRI == b.ontologyIRI &&
  a.versionIRI == b.versionIRI &&
  a.imports == b.imports &&
  a.declarations == b.declarations &&
  a.annotationAxioms == b.annotationAxioms &&
  a.ontology == b.ontology &&
  a.rules == b.rules

private def bothOkEq (src : String) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .ok d1, .ok d2 => docEq d1 d2
  | _, _ => false

private def bothErr (src : String) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .error _, .error _ => true
  | _, _ => false

private def bothOkCheck (src : String) (p : ParsedDocument → Bool) : Bool :=
  match FunctionalSyntax.parseDocument src, FunctionalSyntaxFast.parseDocument src with
  | .ok d1, .ok d2 => docEq d1 d2 && p d1
  | _, _ => false

/-! ### Extensions E1–E5 -/

-- E1: redeclaring standard or user prefix with the same IRI succeeds
#guard bothOkEq
  "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
   Prefix(ex:=<http://ex.org/>)
   Prefix(ex:=<http://ex.org/>)
   Ontology(SubClassOf(ex:A owl:Thing))"

-- E1: redeclaring standard or user prefix with a different IRI shadows earlier bindings
#guard bothOkCheck
  "Prefix(owl:=<http://alt.org/#>)
   Ontology(Declaration(Class(owl:C)))"
  (fun d => d.declarations == [⟨.cls, "http://alt.org/#C"⟩])
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/1#>)
   Prefix(ex:=<http://ex.org/2#>)
   Ontology(Declaration(Class(ex:A)))"
  (fun d => d.declarations == [⟨.cls, "http://ex.org/2#A"⟩])

-- E2: empty local names and extended local-name characters (trailing '.', ':', '%', '/')
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)
   Ontology(
     Declaration(Class(ex:))
     SubClassOf(ex:a. ex:b:c%20/d)
   )"
  (fun d =>
    d.declarations == [⟨.cls, "http://ex.org/"⟩] &&
    d.ontology == [.subClassOf (.named "http://ex.org/a.") (.named "http://ex.org/b:c%20/d")])

-- E3: balanced sequence of valid terminals inside Annotation(...) is discarded
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)
   Ontology(SubClassOf(Annotation(rdfs:label \"hi\" (123 @en)) ex:A ex:B))"
  (fun d => d.ontology == [.subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B")])

-- E4: Import(...) and Annotation(...) interleaved between axioms
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)
   Ontology(
     SubClassOf(ex:A ex:B)
     Import(<http://ex.org/imp>)
     Annotation(rdfs:comment \"mid\")
     SubClassOf(ex:B ex:C)
   )"
  (fun d =>
    d.imports == ["http://ex.org/imp"] &&
    d.ontology == [
      .subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B"),
      .subClassOf (.named "http://ex.org/B") (.named "http://ex.org/C")
    ])

-- E5: RFC 5646 Language-Tag including standalone privateuse (@x-all) and grandfathered tags
#guard bothOkCheck
  "Ontology(
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"all\"@x-all)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"priv\"@X-foo-123)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"tlh\"@i-klingon)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"oed\"@en-GB-oed)
     AnnotationAssertion(rdfs:label <http://ex.org/a> \"sgn\"@sgn-BE-FR)
   )"
  (fun d => d.annotationAxioms.length == 5)

/-! ### Item C: `#` comments and `\r` comment termination -/

-- '#' immediately after a prefixed name starts a comment, not part of the local name
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)\nOntology(SubClassOf(ex:A#comment\n ex:B))"
  (fun d => d.ontology == [.subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B")])

-- '\r' terminates a '#' comment
#guard bothOkCheck
  "Prefix(ex:=<http://ex.org/>)\rOntology(# comment\rSubClassOf(ex:A ex:B))"
  (fun d => d.ontology == [.subClassOf (.named "http://ex.org/A") (.named "http://ex.org/B")])

/-! ### Item D: Newly rejected inputs -/

-- D #4: invalid escape sequence in string literal
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"bad\\nesc\"))"

-- D #4: non-XML control character in string literal
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"\x01\"))"

-- D #5: whitespace after '@' and non-BCP 47 language tags
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"hi\"@ en))"
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"hi\"@123))"
#guard bothErr
  "Ontology(AnnotationAssertion(rdfs:label <http://ex.org/a> \"hi\"@en_US))"

-- D #6: missing whitespace or delimiter between tokens
#guard bothErr
  "Ontology(DataPropertyAssertion(<http://ex.org/p> <http://ex.org/a> \"a\"\"b\"))"
#guard bothErr
  "Prefix(ex:=<http://ex.org/>) Ontology(AnnotationAssertion(rdfs:label ex:a\"hi\"))"
#guard bothErr
  "Ontology(SubClassOf(<http://ex.org/A> ObjectMinCardinality(10abc <http://ex.org/r>)))"

-- D #10: minimum arity >= 2
#guard bothErr "Ontology(SubClassOf(<http://ex.org/A> ObjectIntersectionOf(<http://ex.org/B>)))"
#guard bothErr "Ontology(SubClassOf(<http://ex.org/A> ObjectUnionOf(<http://ex.org/B>)))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DataIntersectionOf(xsd:integer)))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DataUnionOf(xsd:integer)))"
#guard bothErr "Ontology(EquivalentClasses(<http://ex.org/A>))"
#guard bothErr "Ontology(DisjointClasses(<http://ex.org/A>))"
#guard bothErr "Ontology(DisjointUnion(<http://ex.org/A> <http://ex.org/B>))"
#guard bothErr "Ontology(SubObjectPropertyOf(ObjectPropertyChain(<http://ex.org/r>) <http://ex.org/s>))"
#guard bothErr "Ontology(EquivalentObjectProperties(<http://ex.org/r>))"
#guard bothErr "Ontology(DisjointObjectProperties(<http://ex.org/r>))"
#guard bothErr "Ontology(EquivalentDataProperties(<http://ex.org/p>))"
#guard bothErr "Ontology(DisjointDataProperties(<http://ex.org/p>))"
#guard bothErr "Ontology(SameIndividual(<http://ex.org/a>))"
#guard bothErr "Ontology(DifferentIndividuals(<http://ex.org/a>))"

-- D #10: minimum arity >= 1
#guard bothErr "Ontology(SubClassOf(<http://ex.org/A> ObjectOneOf()))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DataOneOf()))"
#guard bothErr "Ontology(DataPropertyRange(<http://ex.org/p> DatatypeRestriction(xsd:string)))"

-- D #12: relative <IRI>
#guard bothErr "Ontology(Declaration(Class(<RelativeClass>)))"
#guard bothErr "Prefix(:=<relative/iri>) Ontology()"

-- Empty blank node _:
#guard bothErr "Ontology(ClassAssertion(<http://ex.org/A> _:))"

/-! ### Stage 3 B1: Parallel cross-chunk IRI budget fallback -/

/-- Build a valid ~2.2 MB document with 200 names under one ~40,000-char prefix IRI,
    all used throughout the file. Total distinct expansion is ~8 MB (well within the
    ~22 MB budget), while 4 independent parallel chunks would sum to ~32 MB (> 22 MB). -/
private def mkB1ParallelBudgetDoc : String := Id.run do
  let longPfx := "http://ex.org/" ++ String.ofList (List.replicate 39985 'a') ++ "/"
  let mut block := ""
  for i in List.range 200 do
    let j := (i + 1) % 200
    block := block ++ s!"SubClassOf(p:c{i} p:c{j})\n"
  let mut body := ""
  for _ in List.range 460 do
    body := body ++ block
  return s!"Prefix(p:=<{longPfx}>)\nOntology(\n{body})"

-- Verify the real 2.2 MB document exceeds parallelMinBytes and parses identically with 1 and 4 workers
#guard
  let doc := mkB1ParallelBudgetDoc
  doc.utf8ByteSize > 2000000 &&
  match FunctionalSyntaxFast.parseDocumentWithId "doc:0" doc 1,
        FunctionalSyntaxFast.parseDocumentWithId "doc:0" doc 4 with
  | .ok d1, .ok d4 =>
    d1.ontology.length == 92000 &&
    d4.ontology.length == 92000 &&
    d1.prefixes == d4.prefixes &&
    d1.ontology.head? == d4.ontology.head?
  | _, _ => false

/-- Compact version (~305 KB) exercising the exact same cross-chunk budget fallback
    against the reference parser as well (20 names * 300 KB = 6 MB <= 10 MB budget,
    while 4 chunks sum to 24 MB > 10 MB). -/
private def mkB1CompactBudgetDoc : String := Id.run do
  let longPfx := "http://ex.org/" ++ String.ofList (List.replicate 299985 'a') ++ "/"
  let mut block := ""
  for i in List.range 20 do
    let j := (i + 1) % 20
    block := block ++ s!"SubClassOf(p:c{i} p:c{j})\n"
  let mut body := ""
  for _ in List.range 8 do
    body := body ++ block
  return s!"Prefix(p:=<{longPfx}>)\nOntology(\n{body})"

#guard
  let doc := mkB1CompactBudgetDoc
  match FunctionalSyntax.parseDocumentWithId "doc:0" doc,
        FunctionalSyntaxFast.parseDocumentWithIdWith "doc:0" doc 4 500 200 with
  | .ok dRef, .ok dFast => docEq dRef dFast && dRef.ontology.length == 160
  | _, _ => false

/-! ### Stage 3 B5: Small-document parallel chunk-splitting tests -/

/-- Check that `parseDocumentWithIdWith` actually produces >= 2 parallel chunks on `s`
    for the given `(numWorkers, minBytes, minChunkBytes)`. -/
private def actuallySplits (s : String) (numWorkers minBytes minChunkBytes : Nat) : Bool :=
  let len := s.utf8ByteSize
  let initSt : FunctionalSyntaxFast.ParseState :=
    { docId := "doc:0"
      prefixIndex := Std.HashMap.ofList FunctionalSyntax.defaultPrefixes.reverse
      iriBudget := FunctionalSyntax.iriExpansionBudget len }
  match FunctionalSyntaxFast.parseHeader s len initSt (fun _ h => by cases h) with
  | .error _ => false
  | .ok (_, stHdr) =>
    let bodyStart := stHdr.pos
    let remaining := len - bodyStart
    let maxChunks := min numWorkers FunctionalSyntaxFast.maxParallelChunks
    if maxChunks >= 2 && remaining >= minBytes then
      let targetChunks := max 1 (min maxChunks (remaining / max 1 minChunkBytes))
      let chunkBytes := max 1 (remaining / targetChunks)
      match FunctionalSyntaxFast.scanChunkBoundaries s len bodyStart chunkBytes with
      | some (splits, bodyEnd) =>
        !splits.isEmpty && (FunctionalSyntaxFast.buildChunkRanges splits bodyStart bodyEnd).size >= 2
      | none => false
    else false

/-- Verify that `s` genuinely splits for 2, 4, and 16 workers and that 1, 2, 4, and 16 workers
    all agree exactly with `FunctionalSyntax.parseDocumentWithId`. -/
private def splitOkAllWorkers (s : String) (minBytes minChunkBytes : Nat) : Bool :=
  actuallySplits s 2 minBytes minChunkBytes &&
  actuallySplits s 4 minBytes minChunkBytes &&
  actuallySplits s 16 minBytes minChunkBytes &&
  match FunctionalSyntax.parseDocumentWithId "doc:0" s with
  | .error _ => false
  | .ok dRef =>
    [1, 2, 4, 16].all fun w =>
      match FunctionalSyntaxFast.parseDocumentWithIdWith "doc:0" s w minBytes minChunkBytes with
      | .ok dFast => docEq dRef dFast
      | .error _ => false

/-- Verify that an invalid document fails identically across the reference parser and
    1, 2, 4, and 16 workers under small chunk thresholds. -/
private def splitErrAllWorkers (s : String) (minBytes minChunkBytes : Nat) : Bool :=
  match FunctionalSyntax.parseDocumentWithId "doc:0" s with
  | .ok _ => false
  | .error _ =>
    [1, 2, 4, 16].all fun w =>
      match FunctionalSyntaxFast.parseDocumentWithIdWith "doc:0" s w minBytes minChunkBytes with
      | .ok _ => false
      | .error _ => true

-- 1. `)`, `#`, `"`, `\\`, `<` inside quoted strings near every chunk cut
private def splitStringsDoc : String :=
  "Prefix(:=<http://ex.org/>)\n" ++
  "Ontology(<http://ex.org/ont>\n" ++
  "  Declaration(Class(:A))\n" ++
  "  AnnotationAssertion(rdfs:label :A \"close ) paren and # hash\")\n" ++
  "  AnnotationAssertion(rdfs:comment :A \"quote \\\" and slash \\\\ and <iri> and )\")\n" ++
  "  DataPropertyAssertion(:dp :i1 \"x)y#z<w>\\\"q\"^^xsd:string)\n" ++
  "  DataPropertyAssertion(:dp :i2 \"a)b)c)d\"@en-US)\n" ++
  "  SubClassOf(:A :B)\n" ++
  "  SubClassOf(:B :C)\n" ++
  ")"

#guard [1, 8, 16, 32, 64].all fun c => splitOkAllWorkers splitStringsDoc 1 c

-- 2. `)` and `#` inside full IRIs (fragment identifiers & legal IRI chars) near cuts
private def splitIRIsDoc : String :=
  "Prefix(:=<http://ex.org/ns#>)\n" ++
  "Ontology(\n" ++
  "  Declaration(Class(<http://ex.org/a)b#c>))\n" ++
  "  Declaration(Class(<http://ex.org/x(y)z#frag)>))\n" ++
  "  SubClassOf(<http://ex.org/a)b#c> <http://ex.org/x(y)z#frag)>)\n" ++
  "  SubClassOf(:C1 <http://ex.org/p#q)r>)\n" ++
  "  ClassAssertion(<http://ex.org/a)b#c> <http://ex.org/ind#1)>)\n" ++
  "  SubClassOf(:C2 :C3)\n" ++
  ")"

#guard [1, 8, 16, 32, 64].all fun c => splitOkAllWorkers splitIRIsDoc 1 c

-- 3. `)`, `"`, `<`, `(` inside `# ... \n` and `# ... \r` comments right at chunk cuts
private def splitCommentsDoc : String :=
  "Prefix(:=<http://ex.org/>)\n" ++
  "Ontology(\n" ++
  "  # comment with ) and \"unclosed and <unclosed\n" ++
  "  Declaration(Class(:A))# inline comment with )))) and \"\r" ++
  "  SubClassOf(:A :B)\n" ++
  "  # CR-terminated comment ) < \" (\r" ++
  "  SubClassOf(:B :C)\n" ++
  "  Annotation(rdfs:comment \"val ) # <\")\n" ++
  "  SubClassOf(:C :D) # trailing comment ) # \" <\n" ++
  ")"

#guard [1, 8, 16, 32, 64].all fun c => splitOkAllWorkers splitCommentsDoc 1 c

-- 4. Non-ASCII UTF-8 characters (`αβγ`, `日本語`, `🦉`), imports, rules, annotations, and prefix shadowing
private def splitMixedUnicodeDoc : String :=
  "Prefix(:=<http://wrong.example/>)\n" ++
  "Prefix(:=<http://ex.org/>)\n" ++
  "Ontology(<http://ex.org/u> <http://ex.org/u/v1>\n" ++
  "  Import(<http://ex.org/imp1>)\n" ++
  "  Declaration(Class(:αβγ))\n" ++
  "  AnnotationAssertion(rdfs:label :αβγ \"日本語 ) # < \\\" 🦉\"@ja)\n" ++
  "  # comment with 日本語 and ) and \"\n" ++
  "  SubClassOf(:αβγ ObjectSomeValuesFrom(:p :δ))\n" ++
  "  DLSafeRule(Body(ClassAtom(:αβγ Variable(:x))) Head(ClassAtom(:δ Variable(:x))))\n" ++
  "  Import(<http://ex.org/imp2>)\n" ++
  "  SubClassOf(:δ :ε)\n" ++
  ")"

#guard [1, 8, 16, 32, 64].all fun c => splitOkAllWorkers splitMixedUnicodeDoc 1 c

-- 5. Error cases near cuts: trailing tokens, unclosed string, invalid escape, unbalanced parens
#guard [1, 8, 16].all fun c =>
  splitErrAllWorkers
    "Prefix(:=<http://ex.org/>)\nOntology(\nSubClassOf(:A :B)\nSubClassOf(:B :C)\n) SubClassOf(:C :D)"
    1 c
#guard [1, 8, 16].all fun c =>
  splitErrAllWorkers
    "Prefix(:=<http://ex.org/>)\nOntology(\nSubClassOf(:A :B)\nAnnotationAssertion(rdfs:label :A \"unterminated))\nSubClassOf(:B :C)\n)"
    1 c
#guard [1, 8, 16].all fun c =>
  splitErrAllWorkers
    "Prefix(:=<http://ex.org/>)\nOntology(\nSubClassOf(:A :B)\nAnnotationAssertion(rdfs:label :A \"bad \\x escape\")\nSubClassOf(:B :C)\n)"
    1 c

end SabrinaTests.FunctionalSyntaxSpecTests
