import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Frontend.IO.RDF.Graph
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.TurtleParser
import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Semantics.Rules.SWRL

namespace Sabrina.OWL2.RDF.StreamingXML

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping

/-! ### 1. Zero-Copy UTF-8 Byte Helpers -/

@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

@[inline] def rawExtract (s : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract s ⟨start⟩ ⟨stop⟩

@[inline] private def isAsciiWS (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

@[inline] def isXmlNameByte (b : UInt8) : Bool :=
  (b >= 0x61 && b <= 0x7A) ||
  (b >= 0x41 && b <= 0x5A) ||
  (b >= 0x30 && b <= 0x39) ||
  b == 0x3A || b == 0x5F || b == 0x2D || b == 0x2E ||
  b >= 0x80

@[inline] def bytesEqLit (s : String) (pos : Nat) (lit : String) : Bool :=
  let litLen := lit.utf8ByteSize
  if pos + litLen > s.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < litLen do
      if byteAt s (pos + k) != byteAt lit k then return false
      k := k + 1
    return true

@[inline] def bytesEqRange (s : String) (aStart aEnd bStart bEnd : Nat) : Bool :=
  let n := aEnd - aStart
  if n != bEnd - bStart then false
  else Id.run do
    let mut k := 0
    while k < n do
      if byteAt s (aStart + k) != byteAt s (bStart + k) then return false
      k := k + 1
    return true

@[inline] def rangeEqLit (s : String) (start stop : Nat) (lit : String) : Bool :=
  let n := stop - start
  if n != lit.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < n do
      if byteAt s (start + k) != byteAt lit k then return false
      k := k + 1
    return true

@[inline] def skipWSAt (s : String) (len : Nat) (pos0 : Nat) : Nat := Id.run do
  let mut pos := pos0
  while pos < len do
    if isAsciiWS (byteAt s pos) then pos := pos + 1
    else break
  return pos

def isAllWSRange (s : String) (start stop : Nat) : Bool := Id.run do
  let mut i := start
  while i < stop do
    let b := byteAt s i
    if b < 0x80 then
      if !isAsciiWS b then return false
      i := i + 1
    else
      return (rawExtract s start stop).toList.all (·.isWhitespace)
  return true

/-! ### 2. Zero-Copy Syntax Auto-Detection -/

/-- `Prefix` or `Ontology` at `pos`, then optional whitespace and `(`: the start of a
    Functional-Style document. (Turtle's `PREFIX` is case-insensitive, so `Prefix ex: <…>` is
    Turtle; the parenthesis tells them apart.) -/
private def fssStartAt (input : String) (len pos : Nat) : Bool :=
  let after :=
    if bytesEqLit input pos "Prefix" then some (pos + 6)
    else if bytesEqLit input pos "Ontology" then some (pos + 8)
    else none
  match after with
  | some p => let q := skipWSAt input len p; q < len && byteAt input q == 0x28
  | none => false

/-- Zero-copy equivalent of `OWLMapping.detectSyntax`. -/
def detectSyntaxFast (input : String) : InputSyntax := Id.run do
  let len := input.utf8ByteSize
  let mut pos := 0
  -- Skip UTF-8 BOM (EF BB BF)
  if len >= 3 && byteAt input 0 == 0xEF && byteAt input 1 == 0xBB && byteAt input 2 == 0xBF then
    pos := 3
  pos := skipWSAt input len pos
  if bytesEqLit input pos "<?xml" || bytesEqLit input pos "<!DOCTYPE" ||
     bytesEqLit input pos "<rdf:RDF" || bytesEqLit input pos "<RDF" then
    return .rdfxml
  if fssStartAt input len pos then
    return .fss
  if bytesEqLit input pos "@prefix" || bytesEqLit input pos "@base" ||
     bytesEqLit input pos "PREFIX" || bytesEqLit input pos "prefix" ||
     bytesEqLit input pos "BASE" || bytesEqLit input pos "base" then
    return .turtle
  if pos < len && byteAt input pos == 0x3C then -- '<'
    let p1 := pos + 1
    if bytesEqLit input p1 "http://" || bytesEqLit input p1 "https://" ||
       bytesEqLit input p1 "urn:" || bytesEqLit input p1 "file:" ||
       (p1 < len && (byteAt input p1 == 0x23 || byteAt input p1 == 0x2F)) then
      return .turtle
    else
      return .rdfxml
  if pos < len && byteAt input pos == 0x23 then -- '#'
    -- Scan first non-empty, non-comment line
    while pos < len do
      pos := skipWSAt input len pos
      if pos >= len then return .fss
      if byteAt input pos == 0x23 then
        while pos < len && byteAt input pos != 0x0A do
          pos := pos + 1
        if pos < len then pos := pos + 1
      else
        if fssStartAt input len pos then return .fss
        else if bytesEqLit input pos "<?xml" || bytesEqLit input pos "<rdf:RDF" then return .rdfxml
        else return .turtle
    return .fss
  return .turtle

/-! ### 3. Fast RFC 3986 IRI Resolution -/

private structure BaseInfo where
  raw : IRI
  /-- The base without its fragment: what the empty reference and `#frag` resolve against. -/
  noFrag : String
  /-- The base's scheme, authority and merged directory path, dot segments removed: a single
      path segment `seg` resolves to `dir ++ seg` (RFC 3986 §5.2.2–5.2.4). -/
  dir : String

private def hasSchemeFast (s : String) : Bool := Id.run do
  let len := s.utf8ByteSize
  if len == 0 then return false
  let b0 := byteAt s 0
  if !((b0 >= 0x61 && b0 <= 0x7A) || (b0 >= 0x41 && b0 <= 0x5A)) then return false
  let mut i := 1
  while i < len do
    let b := byteAt s i
    if b == 0x3A then return true -- ':'
    if !((b >= 0x61 && b <= 0x7A) || (b >= 0x41 && b <= 0x5A) ||
         (b >= 0x30 && b <= 0x39) || b == 0x2B || b == 0x2D || b == 0x2E) then
      return false
    i := i + 1
  return false

private def makeBaseInfo (base : IRI) : BaseInfo :=
  let b := IRIRef.parse base
  { raw := base
    noFrag := { b with fragment := none }.toString
    dir := { b with path := removeDotSegments (mergePaths b ""), query := none,
                    fragment := none }.toString }

/-- A single path segment other than `.` and `..`: no `/`, `?` or `#`. -/
private def isPlainSegment (s : String) : Bool := Id.run do
  let len := s.utf8ByteSize
  if s == "." || s == ".." then return false
  let mut i := 0
  while i < len do
    let b := byteAt s i
    if b == 0x2F || b == 0x3F || b == 0x23 then return false
    i := i + 1
  return true

/-- `resolveIRI` (RFC 3986 §5.2), with byte-level shortcuts for the common references:
    absolute IRIs, `#frag`, the empty reference and a single path segment. -/
@[inline] def resolveIRIFast (base? : Option BaseInfo) (ref : String) : IRI :=
  if hasSchemeFast ref then ref
  else match base? with
  | none => ref
  | some b =>
    if ref.utf8ByteSize == 0 then b.noFrag
    else if byteAt ref 0 == 0x23 then b.noFrag ++ ref -- '#'
    else if isPlainSegment ref then b.dir ++ ref
    else resolveIRI (some b.raw) ref

/-! ### 4. Fast Byte-Level XML Entity Unescaping -/

private def parseHexRange (s : String) (start stop : Nat) : Option Nat := Id.run do
  if start >= stop then return none
  let mut acc : Nat := 0
  let mut i := start
  while i < stop do
    let b := byteAt s i
    if b >= 0x30 && b <= 0x39 then acc := acc * 16 + (b.toNat - 0x30)
    else if b >= 0x61 && b <= 0x66 then acc := acc * 16 + (b.toNat - 0x61 + 10)
    else if b >= 0x41 && b <= 0x46 then acc := acc * 16 + (b.toNat - 0x41 + 10)
    else return none
    i := i + 1
  return some acc

private def parseDecRange (s : String) (start stop : Nat) : Option Nat := Id.run do
  if start >= stop then return none
  let mut acc : Nat := 0
  let mut i := start
  while i < stop do
    let b := byteAt s i
    if b >= 0x30 && b <= 0x39 then acc := acc * 10 + (b.toNat - 0x30)
    else return none
    i := i + 1
  return some acc

private def decodeEntityRange (entities : Std.HashMap String String)
    (s : String) (start stop : Nat) : Except String String := do
  let n := stop - start
  if n == 3 && rangeEqLit s start stop "amp" then return "&"
  if n == 2 && rangeEqLit s start stop "lt" then return "<"
  if n == 2 && rangeEqLit s start stop "gt" then return ">"
  if n == 4 && rangeEqLit s start stop "quot" then return "\""
  if n == 4 && rangeEqLit s start stop "apos" then return "'"
  if n >= 2 && byteAt s start == 0x23 then -- '#'
    let b1 := byteAt s (start + 1)
    if b1 == 0x78 || b1 == 0x58 then -- 'x' or 'X'
      match parseHexRange s (start + 2) stop with
      | some cp => return String.singleton (Char.ofNat cp)
      | none => throw s!"invalid hex character reference '&{rawExtract s start stop};'"
    else
      match parseDecRange s (start + 1) stop with
      | some cp => return String.singleton (Char.ofNat cp)
      | none => throw s!"invalid decimal character reference '&{rawExtract s start stop};'"
  let name := rawExtract s start stop
  match entities[name]? with
  | some v => return v
  | none => throw s!"unknown XML entity '&{name};'"

/-- Whether `&name;` at `start..stop` names a declared entity (not a predefined one or a
    character reference): those are the substitutions charged to the expansion budget. -/
private def isDeclaredEntityRange (s : String) (start stop : Nat) : Bool :=
  let n := stop - start
  !(n >= 1 && byteAt s start == 0x23) &&
  !((n == 3 && rangeEqLit s start stop "amp") || (n == 2 && rangeEqLit s start stop "lt") ||
    (n == 2 && rangeEqLit s start stop "gt") || (n == 4 && rangeEqLit s start stop "quot") ||
    (n == 4 && rangeEqLit s start stop "apos"))

/-- Expand references in `s[start..stop]`; every declared entity substituted is charged to
    `budget` (`entityExpansionBudget`), and the budget left is returned. -/
def unescapeRange (entities : Std.HashMap String String) (budget : Nat)
    (s : String) (start stop : Nat) : Except String (String × Nat) := do
  let mut i := start
  let mut segStart := start
  let mut out := ""
  let mut budget := budget
  while i < stop do
    if byteAt s i == 0x26 then -- '&'
      if i > segStart then
        out := out ++ rawExtract s segStart i
      let mut j := i + 1
      while j < stop && byteAt s j != 0x3B do -- ';'
        j := j + 1
      if j >= stop then throw "unterminated XML entity reference"
      let expanded ← decodeEntityRange entities s (i + 1) j
      if isDeclaredEntityRange s (i + 1) j then
        let k := expanded.length
        if k > budget then throw (entityExpansionError (rawExtract s (i + 1) j))
        budget := budget - k
      out := out ++ expanded
      i := j + 1
      segStart := i
    else
      i := i + 1
  if segStart == start then
    return (rawExtract s start stop, budget)
  else
    if segStart < stop then
      out := out ++ rawExtract s segStart stop
    return (out, budget)

/-! ### 5. Interned OWL/RDF/RDFS/SWRL Vocabulary Classification -/

inductive VocabTag where
  -- Node / container tags
  | rdfRDF
  | rdfDescription
  | owlOntology
  | owlClass
  | owlObjectProperty
  | owlDatatypeProperty
  | owlAnnotationProperty
  | owlNamedIndividual
  | owlRestriction
  | owlAxiom
  | owlAnnotation
  | owlAllDisjointClasses
  | owlAllDisjointProperties
  | owlAllDifferent
  | owlNegativePropertyAssertion
  | rdfsDatatype
  | swrlImp
  | swrlVariable
  -- Property tags
  | rdfType
  | owlVersionIRI
  | owlImports
  | rdfsSubClassOf
  | owlEquivalentClass
  | owlDisjointWith
  | owlDisjointUnionOf
  | owlOnProperty
  | owlSomeValuesFrom
  | owlAllValuesFrom
  | owlHasValue
  | owlHasSelf
  | owlIntersectionOf
  | owlUnionOf
  | owlComplementOf
  | owlOneOf
  | owlMinQualifiedCardinality
  | owlMaxQualifiedCardinality
  | owlQualifiedCardinality
  | owlMinCardinality
  | owlMaxCardinality
  | owlCardinality
  | owlOnClass
  | owlOnDataRange
  | owlInverseOf
  | owlPropertyChainAxiom
  | rdfsSubPropertyOf
  | owlEquivalentProperty
  | owlPropertyDisjointWith
  | rdfsDomain
  | rdfsRange
  | owlHasKey
  | owlSameAs
  | owlDifferentFrom
  | owlMembers
  | owlDistinctMembers
  | other
  deriving DecidableEq, BEq

private def classifyIRI (iri : IRI) : VocabTag :=
  if iri == rdfsSubClassOf then .rdfsSubClassOf
  else if iri == owlClass then .owlClass
  else if iri == owlAxiom then .owlAxiom
  else if iri == owlRestriction then .owlRestriction
  else if iri == owlOnProperty then .owlOnProperty
  else if iri == owlSomeValuesFrom then .owlSomeValuesFrom
  else if iri == owlEquivalentClass then .owlEquivalentClass
  else if iri == rdfDescription then .rdfDescription
  else if iri == rdfType then .rdfType
  else if iri == owlIntersectionOf then .owlIntersectionOf
  else if iri == owlDisjointWith then .owlDisjointWith
  else if iri == owlAnnotationProperty then .owlAnnotationProperty
  else if iri == owlObjectProperty then .owlObjectProperty
  else if iri == owlNamedIndividual then .owlNamedIndividual
  else if iri == owlOntology then .owlOntology
  else if iri == owlDatatypeProperty then .owlDatatypeProperty
  else if iri == owlUnionOf then .owlUnionOf
  else if iri == owlComplementOf then .owlComplementOf
  else if iri == owlAllValuesFrom then .owlAllValuesFrom
  else if iri == owlHasValue then .owlHasValue
  else if iri == owlHasSelf then .owlHasSelf
  else if iri == owlOneOf then .owlOneOf
  else if iri == owlAllDisjointClasses then .owlAllDisjointClasses
  else if iri == owlMembers then .owlMembers
  else if iri == owlDistinctMembers then .owlDistinctMembers
  else if iri == owlVersionIRI then .owlVersionIRI
  else if iri == owlImports then .owlImports
  else if iri == owlInverseOf then .owlInverseOf
  else if iri == owlPropertyChainAxiom then .owlPropertyChainAxiom
  else if iri == rdfsSubPropertyOf then .rdfsSubPropertyOf
  else if iri == owlEquivalentProperty then .owlEquivalentProperty
  else if iri == owlPropertyDisjointWith then .owlPropertyDisjointWith
  else if iri == rdfsDomain then .rdfsDomain
  else if iri == rdfsRange then .rdfsRange
  else if iri == owlDisjointUnionOf then .owlDisjointUnionOf
  else if iri == owlHasKey then .owlHasKey
  else if iri == owlSameAs then .owlSameAs
  else if iri == owlDifferentFrom then .owlDifferentFrom
  else if iri == owlMinQualifiedCardinality then .owlMinQualifiedCardinality
  else if iri == owlMaxQualifiedCardinality then .owlMaxQualifiedCardinality
  else if iri == owlQualifiedCardinality then .owlQualifiedCardinality
  else if iri == owlMinCardinality then .owlMinCardinality
  else if iri == owlMaxCardinality then .owlMaxCardinality
  else if iri == owlCardinality then .owlCardinality
  else if iri == owlOnClass then .owlOnClass
  else if iri == owlOnDataRange then .owlOnDataRange
  else if iri == owlAnnotation then .owlAnnotation
  else if iri == owlAllDisjointProperties then .owlAllDisjointProperties
  else if iri == owlAllDifferent then .owlAllDifferent
  else if iri == owlNegativePropertyAssertion then .owlNegativePropertyAssertion
  else if iri == rdfsDatatype then .rdfsDatatype
  else if iri == rdfNS ++ "RDF" then .rdfRDF
  else if iri == swrlImp then .swrlImp
  else if iri == swrlVariable then .swrlVariable
  else .other
where
  rdfDescription := rdfNS ++ "Description"

def isSpecialTypeIRI (iri : IRI) : Bool :=
  iri == owlOntology || iri == owlAxiom || iri == owlAnnotation ||
  iri == owlClass || iri == rdfsDatatype || iri == owlObjectProperty ||
  iri == owlDatatypeProperty || iri == owlAnnotationProperty ||
  iri == owlNamedIndividual || iri == swrlVariable || iri == swrlImp ||
  iri == owlAllDisjointClasses || iri == owlAllDisjointProperties ||
  iri == owlAllDifferent || iri == owlNegativePropertyAssertion ||
  iri == owlFunctionalProperty || iri == owlInverseFunctionalProperty ||
  iri == owlReflexiveProperty || iri == owlIrreflexiveProperty ||
  iri == owlSymmetricProperty || iri == owlAsymmetricProperty ||
  iri == owlTransitiveProperty

/-! ### 6. Streaming XML + Direct OWL 2 Parser State -/

structure RawAttr where
  nameStart : Nat
  nameEnd : Nat
  valStart : Nat
  valEnd : Nat
  hasAmp : Bool

structure NsScope where
  nsMap : Std.HashMap String String
  defaultNS : Option IRI := none
  base : Option BaseInfo := none
  lang : Option String := none

def defaultNsScope : NsScope := {
  nsMap := ({} : Std.HashMap String String)
    |>.insert "rdf" rdfNS
    |>.insert "rdfs" rdfsNS
    |>.insert "owl" owlNS
    |>.insert "xsd" xsdNS
    |>.insert "xml" "http://www.w3.org/XML/1998/namespace"
}

private def entityKindTag : EntityKind → Nat
  | .cls => 0
  | .datatype => 1
  | .objectProperty => 2
  | .dataProperty => 3
  | .annotationProperty => 4
  | .namedIndividual => 5

structure DeclSets where
  classes : Std.HashSet IRI := {}
  datatypes : Std.HashSet IRI := {}
  objProps : Std.HashSet IRI := {}
  dataProps : Std.HashSet IRI := {}
  annotProps : Std.HashSet IRI := {}
  namedInds : Std.HashSet IRI := {}
  declKeys : Std.HashSet (Nat × IRI) := {}

structure StreamState where
  src : String
  len : Nat
  pos : Nat := 0
  docId : String
  keepAnnotations : Bool
  entities : Std.HashMap String String := {}
  /-- Characters of declared-entity text still allowed (`entityExpansionBudget`). -/
  entityBudget : Nat := 0
  /-- The IRIs `rdf:ID` has named, with where in the source: each may be named once (RDF/XML
      §7.2.21). The position lets a decoder that backtracks read the same element again. -/
  usedIDs : Std.HashMap IRI Nat := {}
  prefixes : Array (String × String) := #[]
  rootBase : Option IRI := none
  -- Cached raw-qname -> (IRI, VocabTag) for current xmlns scope
  elemCache : Std.HashMap String (IRI × VocabTag) := {}
  /-- Raw attribute name -> IRI for the current xmlns scope, so that every use of an attribute
      name shares one string (a long namespace used n times would otherwise cost n copies). -/
  attrCache : Std.HashMap String IRI := {}
  /-- Raw relative reference -> IRI resolved against the current `xml:base`, so that every use
      of a reference shares one string (a long base used n times would otherwise cost n copies).
      Cleared whenever `xml:base` changes. -/
  baseResCache : Std.HashMap String IRI := {}
  /-- Cached raw byte ranges `[start, end)` of confirmed simple annotation-property child tags
      in the current `xmlns` scope (used to byte-skip discarded annotations when `!keepAnnotations`
      with zero `Array RawAttr` or `String` allocation). Cleared whenever `nsMap` changes. -/
  skipAnnCache : Array (Nat × Nat) := #[]
  /-- Bytes of expanded names still allowed (`iriExpansionBudget`). -/
  iriBudget : Nat := iriExpansionBudget 0
  -- Header & declarations
  headerCount : Nat := 0
  sawNonHeaderNode : Bool := false
  ontologyHeaderTerm : Option RDFTerm := none
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  imports : Array IRI := #[]
  declarations : Array EntityDecl := #[]
  declSets : DeclSets := {}
  -- Track object properties committed directly in inline restrictions
  usedAsObjProp : Std.HashSet IRI := {}
  -- Direct outputs
  directAxioms : Array Axiom := #[]
  directAnnots : Array AnnotationAxiom := #[]
  -- Residual triples (forward refs, undeclared preds, SWRL, etc.)
  residualTriples : Array RDFTriple := #[]
  nextBNode : Nat := 0
  -- Bail-out flag for rare adversarial cases (out-of-order header, illegal punning)
  needsFallback : Bool := false
  -- The number the next `rdf:li` property element of the current node element gets
  liNext : Nat := 1

abbrev StreamM (α : Type) := StateT StreamState (Except String) α

@[inline] def freshBNode : StreamM RDFTerm := do
  let st ← get
  set { st with nextBNode := st.nextBNode + 1 }
  return .bnode s!"rdfxml_b{st.nextBNode}"

/-- Run the parser of one node element: its `rdf:li` elements are numbered from 1
    (RDF/XML §7.2.11), and the enclosing element's count resumes afterwards. -/
@[inline] def withLiScope (act : StreamM α) : StreamM α := do
  let saved := (← get).liNext
  modify fun st => { st with liNext := 1 }
  let r ← act
  modify fun st => { st with liNext := saved }
  return r

/-- The predicate of a property element: `rdf:li` becomes the next `rdf:_n`. -/
def numberLi (predIRI : IRI) : StreamM IRI := do
  if predIRI != rdfNS ++ "li" then return predIRI
  let n := (← get).liNext
  modify fun st => { st with liNext := n + 1 }
  return rdfNS ++ s!"_{n}"

@[inline] def emitResidual (s : RDFTerm) (p : IRI) (o : RDFTerm) : StreamM Unit :=
  modify fun st => { st with residualTriples := st.residualTriples.push ⟨s, p, o⟩ }

@[inline] def addDirectAxiom (ax : Axiom) : StreamM Unit :=
  modify fun st => { st with directAxioms := st.directAxioms.push ax }

@[inline] def addDirectAnnot (a : AnnotationAxiom) : StreamM Unit :=
  modify fun st => { st with directAnnots := st.directAnnots.push a }

def DeclSets.insertDecl (ds : DeclSets) (kind : EntityKind) (iri : IRI)
    (decls : Array EntityDecl) : DeclSets × Array EntityDecl :=
  let { classes, datatypes, objProps, dataProps, annotProps, namedInds, declKeys } := ds
  let key := (entityKindTag kind, iri)
  let (decls', declKeys') :=
    if declKeys.contains key then (decls, declKeys)
    else (decls.push ⟨kind, iri⟩, declKeys.insert key)
  let ds' : DeclSets := match kind with
    | .cls => { classes := classes.insert iri, datatypes, objProps, dataProps, annotProps, namedInds, declKeys := declKeys' }
    | .datatype => { classes, datatypes := datatypes.insert iri, objProps, dataProps, annotProps, namedInds, declKeys := declKeys' }
    | .objectProperty => { classes, datatypes, objProps := objProps.insert iri, dataProps, annotProps, namedInds, declKeys := declKeys' }
    | .dataProperty => { classes, datatypes, objProps, dataProps := dataProps.insert iri, annotProps, namedInds, declKeys := declKeys' }
    | .annotationProperty => { classes, datatypes, objProps, dataProps, annotProps := annotProps.insert iri, namedInds, declKeys := declKeys' }
    | .namedIndividual => { classes, datatypes, objProps, dataProps, annotProps, namedInds := namedInds.insert iri, declKeys := declKeys' }
  (ds', decls')

def addDecl (kind : EntityKind) (iri : IRI) : StreamM Unit :=
  modify fun st =>
    let { src, len, pos, docId, keepAnnotations, entities, entityBudget, usedIDs, prefixes, rootBase, elemCache, attrCache, baseResCache, skipAnnCache, iriBudget,
          headerCount, sawNonHeaderNode, ontologyHeaderTerm, ontologyIRI, versionIRI, imports,
          declarations, declSets, usedAsObjProp, directAxioms, directAnnots, residualTriples,
          nextBNode, needsFallback, liNext } := st
    let needsFb := needsFallback || (kind == .dataProperty && usedAsObjProp.contains iri)
    let (declSets, declarations) := declSets.insertDecl kind iri declarations
    { src, len, pos, docId, keepAnnotations, entities, entityBudget, usedIDs, prefixes, rootBase, elemCache, attrCache, baseResCache, skipAnnCache, iriBudget,
      headerCount, sawNonHeaderNode, ontologyHeaderTerm, ontologyIRI, versionIRI, imports,
      declarations, declSets, usedAsObjProp, directAxioms, directAnnots, residualTriples,
      nextBNode, needsFallback := needsFb, liNext }

@[inline] def isAnnotPropNow (st : StreamState) (iri : IRI) : Bool :=
  isBuiltInAnnotProp iri || st.declSets.annotProps.contains iri

@[inline] def isObjPropNow (st : StreamState) (iri : IRI) : Bool :=
  isBuiltInObjProp iri || st.declSets.objProps.contains iri

@[inline] def isDataPropNow (st : StreamState) (iri : IRI) : Bool :=
  isBuiltInDataProp iri || st.declSets.dataProps.contains iri

/-! ### 7. Byte-Level XML Primitives -/

def skipWS : StreamM Unit := do
  let st ← get
  let p' := skipWSAt st.src st.len st.pos
  if p' != st.pos then set { st with pos := p' }

def skipComment : StreamM Unit := do
  let st ← get
  let s := st.src
  let len := st.len
  let mut p := st.pos + 4 -- skip "<!--"
  while p + 2 < len do
    if byteAt s p == 0x2D && byteAt s (p + 1) == 0x2D && byteAt s (p + 2) == 0x3E then
      set { st with pos := p + 3 }
      return
    p := p + 1
  throw "unterminated XML comment"

def skipPI : StreamM Unit := do
  let st ← get
  let s := st.src
  let len := st.len
  let mut p := st.pos + 2 -- skip "<?"
  while p + 1 < len do
    if byteAt s p == 0x3F && byteAt s (p + 1) == 0x3E then
      set { st with pos := p + 2 }
      return
    p := p + 1
  throw "unterminated XML processing instruction"

private def emptyRawAttrs : Array RawAttr := #[]

@[inline] private def isXmlWSByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

@[inline] private def fastSkipWS (s : String) (len : Nat) (hlen : len ≤ s.utf8ByteSize) : Nat → Nat
  | p =>
    if hp : p < len then
      if isXmlWSByte (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hp hlen)) then
        fastSkipWS s len hlen (p + 1)
      else p
    else p
termination_by p => len - p

def scanNameRange : StreamM (Nat × Nat) := do
  let st ← get
  let s := st.src
  let len := min st.len s.utf8ByteSize
  let hlen : len ≤ s.utf8ByteSize := Nat.min_le_right _ _
  let start := st.pos
  let mut p := start
  while h : p < len do
    if isXmlNameByte (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le h hlen)) then
      p := p + 1
    else
      break
  if p == start then throw "expected XML name"
  set { st with pos := p }
  return (start, p)

private def scanQuotedRange : StreamM (Nat × Nat × Bool) := do
  let st ← get
  let s := st.src
  let len := min st.len s.utf8ByteSize
  let hlen : len ≤ s.utf8ByteSize := Nat.min_le_right _ _
  let p0 := st.pos
  if h0 : p0 < len then
    let q := s.getUTF8Byte ⟨p0⟩ (Nat.lt_of_lt_of_le h0 hlen)
    if q != 0x22 && q != 0x27 then
      throw s!"expected quoted XML string, got '{Char.ofNat q.toNat}'"
    let start := p0 + 1
    let mut p := start
    let mut hasAmp := false
    while h : p < len do
      let b := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le h hlen)
      if b == q then
        set { st with pos := p + 1 }
        return (start, p, hasAmp)
      if b == 0x26 then hasAmp := true
      p := p + 1
    throw "unterminated quoted XML string"
  else
    throw "unexpected end of XML input"

private def decodeAttrVal (a : RawAttr) : StreamM String := do
  let st ← get
  if !a.hasAmp then return rawExtract st.src a.valStart a.valEnd
  else match unescapeRange st.entities st.entityBudget st.src a.valStart a.valEnd with
    | .ok (v, b) => set { st with entityBudget := b }; return v
    | .error e => throw e

private def parseDoctype : StreamM Unit := do
  let st0 ← get
  set { st0 with pos := st0.pos + 9 } -- skip "<!DOCTYPE"
  while true do
    skipWS
    let st ← get
    let s := st.src
    let len := st.len
    if st.pos >= len then throw "unterminated <!DOCTYPE"
    let b := byteAt s st.pos
    if b == 0x5B then -- '['
      set { st with pos := st.pos + 1 }
      while true do
        skipWS
        let st1 ← get
        if st1.pos >= len then throw "unterminated <!DOCTYPE internal subset"
        let b1 := byteAt s st1.pos
        if b1 == 0x5D then -- ']'
          set { st1 with pos := st1.pos + 1 }
          break
        else if bytesEqLit s st1.pos "<!--" then
          skipComment
        else if bytesEqLit s st1.pos "<!ENTITY" then
          set { st1 with pos := st1.pos + 8 }
          skipWS
          let st2 ← get
          if st2.pos < len && byteAt s st2.pos == 0x25 then -- '%'
            set { st2 with pos := st2.pos + 1 }
            skipWS
            let _ ← scanNameRange
            skipWS
            let _ ← scanQuotedRange
            skipWS
            let st3 ← get
            if st3.pos < len && byteAt s st3.pos == 0x3E then
              set { st3 with pos := st3.pos + 1 }
            else throw "expected '>' in <!ENTITY"
          else
            let (ns, ne) ← scanNameRange
            let entName := rawExtract s ns ne
            skipWS
            let (vs, ve, hasAmp) ← scanQuotedRange
            let st3 ← get
            let val ←
              if !hasAmp then pure (rawExtract s vs ve)
              else match unescapeRange st3.entities st3.entityBudget s vs ve with
                | .ok (v, b) => set { st3 with entityBudget := b }; pure v
                | .error e => throw e
            skipWS
            let st4 ← get
            if st4.pos < len && byteAt s st4.pos == 0x3E then
              set { st4 with pos := st4.pos + 1, entities := st4.entities.insert entName val }
            else throw "expected '>' in <!ENTITY"
        else if bytesEqLit s st1.pos "<!" then
          let mut p := st1.pos + 2
          while p < len && byteAt s p != 0x3E do p := p + 1
          if p >= len then throw "unterminated markup declaration in <!DOCTYPE"
          set { st1 with pos := p + 1 }
        else
          set { st1 with pos := st1.pos + 1 }
    else if b == 0x3E then -- '>'
      set { st with pos := st.pos + 1 }
      return
    else
      set { st with pos := st.pos + 1 }

def skipProlog : StreamM Unit := do
  while true do
    skipWS
    let st ← get
    let s := st.src
    if bytesEqLit s st.pos "<?" then skipPI
    else if bytesEqLit s st.pos "<!--" then skipComment
    else if bytesEqLit s st.pos "<!DOCTYPE" then parseDoctype
    else break

/-- Pure single-state-update XML attribute scanner using statically bounded byte loads.
    Returns the shared static `emptyRawAttrs` on 0-attribute tags (zero heap allocation). -/
def scanAttrs : StreamM (Array RawAttr × Bool) := do
  let st ← get
  let s := st.src
  let len := min st.len s.utf8ByteSize
  let hlen : len ≤ s.utf8ByteSize := Nat.min_le_right _ _
  let mut p := st.pos
  let mut attrs : Array RawAttr := emptyRawAttrs
  while true do
    p := fastSkipWS s len hlen p
    if hp : p < len then
      let b := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hp hlen)
      if b == 0x3E then -- '>'
        set { st with pos := p + 1 }
        return (attrs, false)
      else if b == 0x2F then -- '/'
        if hp1 : p + 1 < len then
          if s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hp1 hlen) == 0x3E then
            set { st with pos := p + 2 }
            return (attrs, true)
          else throw "expected '/>' in XML tag"
        else throw "expected '/>' in XML tag"
      -- Attribute name
      let ns := p
      while hn : p < len do
        if isXmlNameByte (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hn hlen)) then
          p := p + 1
        else break
      let ne := p
      if ne == ns then throw "expected XML name"
      p := fastSkipWS s len hlen p
      if heq : p < len then
        if s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le heq hlen) != 0x3D then
          throw "expected '=' in XML attribute"
      else throw "expected '=' in XML attribute"
      p := fastSkipWS s len hlen (p + 1)
      if hq : p < len then
        let q := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hq hlen)
        if q != 0x22 && q != 0x27 then
          throw s!"expected quoted XML string, got '{Char.ofNat q.toNat}'"
        p := p + 1
        let vs := p
        let mut hasAmp := false
        let mut closed := false
        while hv : p < len do
          let bv := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hv hlen)
          if bv == q then
            closed := true
            break
          if bv == 0x26 then hasAmp := true
          p := p + 1
        if !closed then throw "unterminated quoted XML string"
        let ve := p
        p := p + 1
        if attrs.isEmpty then
          attrs := (Array.mkEmpty 2).push ⟨ns, ne, vs, ve, hasAmp⟩
        else
          attrs := attrs.push ⟨ns, ne, vs, ve, hasAmp⟩
      else throw "unexpected end of XML input"
    else throw "unexpected end of XML tag"
  return (attrs, false)

def scanCDATA : StreamM String := do
  let st ← get
  let s := st.src
  let len := st.len
  let start := st.pos + 9 -- skip "<![CDATA["
  let mut p := start
  while p + 2 < len do
    if byteAt s p == 0x5D && byteAt s (p + 1) == 0x5D && byteAt s (p + 2) == 0x3E then
      set { st with pos := p + 3 }
      return rawExtract s start p
    p := p + 1
  throw "unterminated <![CDATA["

@[inline] private def isControlAttrRange (s : String) (ns ne : Nat) : Bool :=
  let n := ne - ns
  if n == 5 && rangeEqLit s ns ne "xmlns" then true
  else if n > 6 && bytesEqLit s ns "xmlns:" then true
  else if n > 4 && bytesEqLit s ns "xml:" then true
  else false

/-- Saved caches at an element boundary: element QNames, attribute QNames, `xml:base`
    relative-reference resolutions, and confirmed annotation-tag byte ranges. -/
abbrev SavedCaches :=
  Std.HashMap String (IRI × VocabTag) × Std.HashMap String IRI ×
  Std.HashMap String IRI × Array (Nat × Nat)

def updateScope (parent : NsScope) (attrs : Array RawAttr) :
    StreamM (NsScope × Option SavedCaches) := do
  let st0 ← get
  let s := st0.src
  -- Fast path: check if ANY attribute starts with "xml"
  let mut hasControl := false
  for a in attrs do
    if a.nameEnd - a.nameStart >= 4 &&
       byteAt s a.nameStart == 0x78 && byteAt s (a.nameStart + 1) == 0x6D &&
       byteAt s (a.nameStart + 2) == 0x6C then
      hasControl := true
      break
  if !hasControl then return (parent, none)
  let mut nsMap := parent.nsMap
  let mut defaultNS := parent.defaultNS
  let mut base := parent.base
  let mut lang := parent.lang
  let mut nsChanged := false
  let mut baseChanged := false
  for a in attrs do
    let n := a.nameEnd - a.nameStart
    if n == 5 && rangeEqLit s a.nameStart a.nameEnd "xmlns" then
      let val ← decodeAttrVal a
      defaultNS := if val.isEmpty then none else some val
      nsChanged := true
      modify fun st => { st with prefixes := st.prefixes.push ("", val) }
    else if n > 6 && bytesEqLit s a.nameStart "xmlns:" then
      let pfx := rawExtract s (a.nameStart + 6) a.nameEnd
      let val ← decodeAttrVal a
      nsMap := nsMap.insert pfx val
      nsChanged := true
      modify fun st => { st with prefixes := st.prefixes.push (pfx, val) }
    else if n == 8 && rangeEqLit s a.nameStart a.nameEnd "xml:base" then
      let val ← decodeAttrVal a
      let resolved := resolveIRIFast base val
      base := some (makeBaseInfo resolved)
      baseChanged := true
      let st ← get
      if st.rootBase.isNone then
        set { st with rootBase := some resolved }
    else if n == 8 && rangeEqLit s a.nameStart a.nameEnd "xml:lang" then
      let val ← decodeAttrVal a
      lang := if val.isEmpty then none else some val
  let savedCache ← if nsChanged || baseChanged then do
      let st ← get
      let old := (st.elemCache, st.attrCache, st.baseResCache, st.skipAnnCache)
      let newElem := if nsChanged then {} else st.elemCache
      let newAttr := if nsChanged then {} else st.attrCache
      let newBase := if baseChanged then {} else st.baseResCache
      let newAnn := if nsChanged then #[] else st.skipAnnCache
      set { st with elemCache := newElem, attrCache := newAttr, baseResCache := newBase, skipAnnCache := newAnn }
      pure (some old)
    else pure none
  return ({ nsMap, defaultNS, base, lang }, savedCache)

@[inline] def restoreCache (saved? : Option SavedCaches) : StreamM Unit := do
  if let some (oldElem, oldAttr, oldBase, oldAnn) := saved? then
    modify fun st => { st with elemCache := oldElem, attrCache := oldAttr, baseResCache := oldBase, skipAnnCache := oldAnn }

/-- Spend `iriExpansionBudget` on one expansion. -/
@[inline] def chargeExpansion (iri : IRI) : StreamM Unit := do
  let k := iri.utf8ByteSize
  let st ← get
  if k > st.iriBudget then throw iriExpansionError
  set { st with iriBudget := st.iriBudget - k }

/-- `resolveIRIFast` against `scope.base`, cached on the relative reference for the current
    `xml:base` scope. A long base used many times costs one copy of the resolved IRI, not one
    per use; the cache is cleared on entry to any scope that changes `xml:base`
    (`updateScope`). Every computed resolution is charged against `iriExpansionBudget`. -/
def resolveIRIFastM (scope : NsScope) (ref : String) : StreamM IRI := do
  if hasSchemeFast ref then return ref
  match scope.base with
  | none => return ref
  | some _ =>
    let st ← get
    if let some hit := st.baseResCache[ref]? then
      return hit
    let iri := resolveIRIFast scope.base ref
    chargeExpansion iri
    modify fun st => { st with baseResCache := st.baseResCache.insert ref iri }
    return iri

private def expandQNameUncached (scope : NsScope) (isAttr : Bool) (s : String) (ns ne : Nat) :
    Except String IRI := do
  -- Find ':' in [ns, ne)
  let mut colonPos : Option Nat := none
  let mut i := ns
  while i < ne do
    if byteAt s i == 0x3A then
      match colonPos with
      | none => colonPos := some i
      | some _ => throw s!"malformed XML qualified name '{rawExtract s ns ne}'"
    i := i + 1
  match colonPos with
  | none =>
    let localName := rawExtract s ns ne
    if isAttr then
      match scope.defaultNS with
      | some nsURI => return nsURI ++ localName
      | none => return localName
    else
      match scope.defaultNS with
      | some nsURI => return nsURI ++ localName
      | none => throw s!"unprefixed XML element <{localName}> without default xmlns"
  | some cp =>
    let pfx := rawExtract s ns cp
    let localName := rawExtract s (cp + 1) ne
    match scope.nsMap[pfx]? with
    | some nsURI => return nsURI ++ localName
    | none => throw s!"undeclared XML namespace prefix '{pfx}' in '{rawExtract s ns ne}'"

def resolveElemTag (scope : NsScope) (ns ne : Nat) : StreamM (IRI × VocabTag) := do
  let st ← get
  let raw := rawExtract st.src ns ne
  if let some hit := st.elemCache[raw]? then
    return hit
  match expandQNameUncached scope false st.src ns ne with
  | .error e => throw e
  | .ok iri =>
    chargeExpansion iri
    let entry := (iri, classifyIRI iri)
    modify fun st => { st with elemCache := st.elemCache.insert raw entry }
    return entry

/-- `resolveElemTag` for a node element: refuses the names RDF/XML reserves (`rdfXMLNodeElementOk`). -/
def resolveNodeTag (scope : NsScope) (ns ne : Nat) : StreamM (IRI × VocabTag) := do
  let r ← resolveElemTag scope ns ne
  if r.1.startsWith rdfNS && !rdfXMLNodeElementOk r.1 then
    throw s!"<{rawExtract (← get).src ns ne}> cannot be a node element in RDF/XML"
  return r

/-- `resolveElemTag` for a property element: refuses the names RDF/XML reserves
    (`rdfXMLPropertyElementOk`). -/
def resolvePropTag (scope : NsScope) (ns ne : Nat) : StreamM (IRI × VocabTag) := do
  let r ← resolveElemTag scope ns ne
  if r.1.startsWith rdfNS && !rdfXMLPropertyElementOk r.1 then
    throw s!"<{rawExtract (← get).src ns ne}> cannot be a property element in RDF/XML"
  return r

private def expandAttrIRI (scope : NsScope) (ns ne : Nat) : StreamM IRI := do
  let st ← get
  let raw := rawExtract st.src ns ne
  if let some hit := st.attrCache[raw]? then
    return hit
  match expandQNameUncached scope true st.src ns ne with
  | .ok iri =>
    chargeExpansion iri
    modify fun st => { st with attrCache := st.attrCache.insert raw iri }
    return iri
  | .error e => throw e

/-! ### 8. Parsed Attribute Classification -/

structure NodeAttrs where
  about? : Option String := none
  id? : Option String := none
  nodeId? : Option String := none
  extraProps : Array (IRI × String) := #[]

structure PropAttrs where
  /-- `rdf:ID`: the statement is reified (RDF/XML §7.2.21). -/
  id? : Option String := none
  resource? : Option String := none
  nodeId? : Option String := none
  parseType? : Option String := none
  datatype? : Option String := none
  extraProps : Array (IRI × String) := #[]

/-- No property attributes and no `rdf:ID`: what the direct decoders require. -/
@[inline] def PropAttrs.simple (pa : PropAttrs) : Bool := pa.extraProps.isEmpty && pa.id?.isNone

private def isRDFSyntaxIRI (iri : IRI) : Bool :=
  iri == rdfNS ++ "about" || iri == rdfNS ++ "ID" || iri == rdfNS ++ "nodeID" ||
  iri == rdfNS ++ "resource" || iri == rdfNS ++ "parseType" || iri == rdfNS ++ "datatype"

/-- An `rdf:ID` value (the attribute `a`): an NCName, naming its IRI once in the document. -/
private def claimID (scope : NsScope) (a : RawAttr) (id : String) : StreamM Unit := do
  if !Datatypes.isXMLNCName id then throw s!"rdf:ID value '{id}' is not an XML NCName"
  let iri ← resolveIRIFastM scope ("#" ++ id)
  let st ← get
  match st.usedIDs[iri]? with
  | some at_ => if at_ != a.valStart then throw s!"rdf:ID '{id}' names <{iri}> a second time"
  | none => set { st with usedIDs := st.usedIDs.insert iri a.valStart }

private def checkNodeIDValue (nid : String) : StreamM Unit :=
  if Datatypes.isXMLNCName nid then pure () else throw s!"rdf:nodeID value '{nid}' is not an XML NCName"

def classifyNodeAttrs (scope : NsScope) (attrs : Array RawAttr) : StreamM NodeAttrs := do
  let st ← get
  let s := st.src
  let mut res : NodeAttrs := {}
  for a in attrs do
    if isControlAttrRange s a.nameStart a.nameEnd then continue
    let iri ← expandAttrIRI scope a.nameStart a.nameEnd
    if rdfXMLAttrForbidden iri then
      throw s!"attribute {rawExtract s a.nameStart a.nameEnd} is not allowed in RDF/XML"
    if iri == rdfNS ++ "about" then
      res := { res with about? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "ID" then
      let v ← decodeAttrVal a
      claimID scope a v
      res := { res with id? := some v }
    else if iri == rdfNS ++ "nodeID" then
      let v ← decodeAttrVal a
      checkNodeIDValue v
      res := { res with nodeId? := some v }
    else if !isRDFSyntaxIRI iri then
      res := { res with extraProps := res.extraProps.push (iri, ← decodeAttrVal a) }
  return res

def classifyPropAttrs (scope : NsScope) (attrs : Array RawAttr) : StreamM PropAttrs := do
  let st ← get
  let s := st.src
  let mut res : PropAttrs := {}
  for a in attrs do
    if isControlAttrRange s a.nameStart a.nameEnd then continue
    let iri ← expandAttrIRI scope a.nameStart a.nameEnd
    if rdfXMLAttrForbidden iri then
      throw s!"attribute {rawExtract s a.nameStart a.nameEnd} is not allowed in RDF/XML"
    if iri == rdfNS ++ "ID" then
      let v ← decodeAttrVal a
      claimID scope a v
      res := { res with id? := some v }
    else if iri == rdfNS ++ "resource" then
      res := { res with resource? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "nodeID" then
      let v ← decodeAttrVal a
      checkNodeIDValue v
      res := { res with nodeId? := some v }
    else if iri == rdfNS ++ "parseType" then
      res := { res with parseType? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "datatype" then
      res := { res with datatype? := some (← decodeAttrVal a) }
    else if !isRDFSyntaxIRI iri then
      res := { res with extraProps := res.extraProps.push (iri, ← decodeAttrVal a) }
  -- A parseType property element takes only rdf:ID (RDF/XML §7.2.17–§7.2.20).
  if res.parseType?.isSome && (res.resource?.isSome || res.nodeId?.isSome || res.datatype?.isSome ||
      !res.extraProps.isEmpty) then
    throw "a property element with rdf:parseType takes only rdf:ID"
  return res

def emitPropAttrList (scope : NsScope) (subj : RDFTerm) (props : Array (IRI × String)) :
    StreamM Unit := do
  for (iri, val) in props do
    if iri == rdfType then
      let resolved ← resolveIRIFastM scope val
      emitResidual subj rdfType (.iri resolved)
    else
      let lit := match scope.lang with
        | some l => RDFTerm.literal val rdfLangString (some l)
        | none => RDFTerm.literal val xsdString none
      emitResidual subj iri lit

@[inline] def makeLiteralTerm (lex : String) (dt? : Option IRI) (lang? : Option String) : RDFTerm :=
  match dt? with
  | some dt => .literal lex dt none
  | none =>
    match lang? with
    | some l => .literal lex rdfLangString (some l)
    | none => .literal lex xsdString none

def expectCloseTag (tagStart tagEnd : Nat) : StreamM Unit := do
  let st ← get
  let s := st.src
  let len := st.len
  if st.pos + 1 >= len || byteAt s st.pos != 0x3C || byteAt s (st.pos + 1) != 0x2F then
    throw s!"expected '</{rawExtract s tagStart tagEnd}>'"
  set { st with pos := st.pos + 2 }
  let (cs, ce) ← scanNameRange
  skipWS
  let st1 ← get
  if st1.pos >= len || byteAt s st1.pos != 0x3E then
    throw s!"expected '>' closing </{rawExtract s cs ce}>"
  set { st1 with pos := st1.pos + 1 }
  if !bytesEqRange s tagStart tagEnd cs ce then
    throw s!"mismatched XML closing tag: expected </{rawExtract s tagStart tagEnd}>, got </{rawExtract s cs ce}>"


end Sabrina.OWL2.RDF.StreamingXML
