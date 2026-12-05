import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Frontend.IO.RDF.Graph
import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.TurtleParser
import Sabrina.Semantics.OWL2.StrictTyping
import Sabrina.Semantics.Rules.SWRL

/-! High-performance streaming W3C RDF/XML 1.1 → OWL 2 Structural parser.

Scans UTF-8 bytes directly on the input `String` via `String.getUTF8Byte` and
`String.Pos.Raw.extract` without constructing intermediate `List Char`,
`Array Char`, `XMLNode` ASTs, or full `RDFGraph` triple lists:
- Resolves declarations, ontology headers, simple & inline-nested class/property
  axioms, and annotation assertions directly during the single XML pass.
- Fast-skips anonymous reification wrappers (`owl:Axiom`, `owl:Annotation`) and
  ontology-header annotations at the raw byte level (and known annotation
  assertions when `keepAnnotations = false`).
- Routes forward-referenced `rdf:nodeID` blank nodes, undeclared predicates,
  SWRL rules, and exotic RDF/XML forms to a compact residual triple buffer
  mapped with `Std.HashMap.alter` after W3C §3.1.2 Table 5 `AllDecl(G)`
  import-closure declaration sharing.
- Falls back cleanly to `XML.parseRDFXML` + `OWLMapping.mapRDFGraph` if an
  out-of-order header or conflicting property-kind punning is encountered. -/

namespace Sabrina.OWL2.RDF.StreamingXML

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping

/-! ### 1. Zero-Copy UTF-8 Byte Helpers -/

@[inline] private def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

@[inline] private def rawExtract (s : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract s ⟨start⟩ ⟨stop⟩

@[inline] private def isAsciiWS (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

@[inline] private def isXmlNameByte (b : UInt8) : Bool :=
  (b >= 0x61 && b <= 0x7A) ||
  (b >= 0x41 && b <= 0x5A) ||
  (b >= 0x30 && b <= 0x39) ||
  b == 0x3A || b == 0x5F || b == 0x2D || b == 0x2E ||
  b >= 0x80

@[inline] private def bytesEqLit (s : String) (pos : Nat) (lit : String) : Bool :=
  let litLen := lit.utf8ByteSize
  if pos + litLen > s.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < litLen do
      if byteAt s (pos + k) != byteAt lit k then return false
      k := k + 1
    return true

@[inline] private def bytesEqRange (s : String) (aStart aEnd bStart bEnd : Nat) : Bool :=
  let n := aEnd - aStart
  if n != bEnd - bStart then false
  else Id.run do
    let mut k := 0
    while k < n do
      if byteAt s (aStart + k) != byteAt s (bStart + k) then return false
      k := k + 1
    return true

@[inline] private def rangeEqLit (s : String) (start stop : Nat) (lit : String) : Bool :=
  let n := stop - start
  if n != lit.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < n do
      if byteAt s (start + k) != byteAt lit k then return false
      k := k + 1
    return true

@[inline] private def skipWSAt (s : String) (len : Nat) (pos0 : Nat) : Nat := Id.run do
  let mut pos := pos0
  while pos < len do
    if isAsciiWS (byteAt s pos) then pos := pos + 1
    else break
  return pos

private def isAllWSRange (s : String) (start stop : Nat) : Bool := Id.run do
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
  if bytesEqLit input pos "Prefix(" || bytesEqLit input pos "Ontology(" then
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
        if bytesEqLit input pos "Prefix(" || bytesEqLit input pos "Ontology(" then return .fss
        else if bytesEqLit input pos "<?xml" || bytesEqLit input pos "<rdf:RDF" then return .rdfxml
        else return .turtle
    return .fss
  return .turtle

/-! ### 3. Fast RFC 3986 IRI Resolution -/

private structure BaseInfo where
  raw : IRI
  noFrag : String
  schemeAuth : String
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

private def makeBaseInfo (base : IRI) : BaseInfo := Id.run do
  let len := base.utf8ByteSize
  -- Find '#'
  let mut hashPos := len
  let mut i := 0
  while i < len do
    if byteAt base i == 0x23 then hashPos := i; break
    i := i + 1
  let noFrag := if hashPos == len then base else rawExtract base 0 hashPos
  -- Find '?' before '#'
  let mut qPos := hashPos
  i := 0
  while i < hashPos do
    if byteAt base i == 0x3F then qPos := i; break
    i := i + 1
  -- Last '/' in [0, qPos)
  let mut lastSlash : Option Nat := none
  i := 0
  while i < qPos do
    if byteAt base i == 0x2F then lastSlash := some i
    i := i + 1
  let dir := match lastSlash with
    | some idx => rawExtract base 0 (idx + 1)
    | none => rawExtract base 0 qPos
  -- Find "://"
  let mut schemeAuth := ""
  i := 0
  while i + 2 < len do
    if byteAt base i == 0x3A && byteAt base (i + 1) == 0x2F && byteAt base (i + 2) == 0x2F then
      let mut j := i + 3
      while j < len && byteAt base j != 0x2F do
        j := j + 1
      schemeAuth := rawExtract base 0 j
      break
    i := i + 1
  return { raw := base, noFrag, schemeAuth, dir }

@[inline] private def resolveIRIFast (base? : Option BaseInfo) (ref : String) : IRI :=
  if hasSchemeFast ref then ref
  else match base? with
  | none => ref
  | some b =>
    let len := ref.utf8ByteSize
    if len == 0 then b.noFrag
    else
      let b0 := byteAt ref 0
      if b0 == 0x23 then b.noFrag ++ ref -- '#'
      else if b0 == 0x2F then -- '/'
        if b.schemeAuth.isEmpty then ref else b.schemeAuth ++ ref
      else b.dir ++ ref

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

private def unescapeRange (entities : Std.HashMap String String)
    (s : String) (start stop : Nat) : Except String String := do
  let mut i := start
  let mut segStart := start
  let mut out := ""
  while i < stop do
    if byteAt s i == 0x26 then -- '&'
      if i > segStart then
        out := out ++ rawExtract s segStart i
      let mut j := i + 1
      while j < stop && byteAt s j != 0x3B do -- ';'
        j := j + 1
      if j >= stop then throw "unterminated XML entity reference"
      let expanded ← decodeEntityRange entities s (i + 1) j
      out := out ++ expanded
      i := j + 1
      segStart := i
    else
      i := i + 1
  if segStart == start then
    return rawExtract s start stop
  else
    if segStart < stop then
      out := out ++ rawExtract s segStart stop
    return out

/-! ### 5. Interned OWL/RDF/RDFS/SWRL Vocabulary Classification -/

private inductive VocabTag where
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

private def isSpecialTypeIRI (iri : IRI) : Bool :=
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

private structure RawAttr where
  nameStart : Nat
  nameEnd : Nat
  valStart : Nat
  valEnd : Nat
  hasAmp : Bool

private structure NsScope where
  nsMap : Std.HashMap String String
  defaultNS : Option IRI := none
  base : Option BaseInfo := none
  lang : Option String := none

private def defaultNsScope : NsScope := {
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

private structure DeclSets where
  classes : Std.HashSet IRI := {}
  datatypes : Std.HashSet IRI := {}
  objProps : Std.HashSet IRI := {}
  dataProps : Std.HashSet IRI := {}
  annotProps : Std.HashSet IRI := {}
  namedInds : Std.HashSet IRI := {}
  declKeys : Std.HashSet (Nat × IRI) := {}

private structure StreamState where
  src : String
  len : Nat
  pos : Nat := 0
  docId : String
  keepAnnotations : Bool
  entities : Std.HashMap String String := {}
  prefixes : Array (String × String) := #[]
  rootBase : Option IRI := none
  -- Cached raw-qname -> (IRI, VocabTag) for current xmlns scope
  elemCache : Std.HashMap String (IRI × VocabTag) := {}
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

private abbrev StreamM (α : Type) := StateT StreamState (Except String) α

@[inline] private def freshBNode : StreamM RDFTerm := do
  let st ← get
  set { st with nextBNode := st.nextBNode + 1 }
  return .bnode s!"rdfxml_b{st.nextBNode}"

@[inline] private def emitResidual (s : RDFTerm) (p : IRI) (o : RDFTerm) : StreamM Unit :=
  modify fun st => { st with residualTriples := st.residualTriples.push ⟨s, p, o⟩ }

@[inline] private def addDirectAxiom (ax : Axiom) : StreamM Unit :=
  modify fun st => { st with directAxioms := st.directAxioms.push ax }

@[inline] private def addDirectAnnot (a : AnnotationAxiom) : StreamM Unit :=
  modify fun st => { st with directAnnots := st.directAnnots.push a }

private def DeclSets.insertDecl (ds : DeclSets) (kind : EntityKind) (iri : IRI)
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

private def addDecl (kind : EntityKind) (iri : IRI) : StreamM Unit :=
  modify fun st =>
    let { src, len, pos, docId, keepAnnotations, entities, prefixes, rootBase, elemCache,
          headerCount, sawNonHeaderNode, ontologyHeaderTerm, ontologyIRI, versionIRI, imports,
          declarations, declSets, usedAsObjProp, directAxioms, directAnnots, residualTriples,
          nextBNode, needsFallback } := st
    let needsFb := needsFallback || (kind == .dataProperty && usedAsObjProp.contains iri)
    let (declSets, declarations) := declSets.insertDecl kind iri declarations
    { src, len, pos, docId, keepAnnotations, entities, prefixes, rootBase, elemCache,
      headerCount, sawNonHeaderNode, ontologyHeaderTerm, ontologyIRI, versionIRI, imports,
      declarations, declSets, usedAsObjProp, directAxioms, directAnnots, residualTriples,
      nextBNode, needsFallback := needsFb }

@[inline] private def isAnnotPropNow (st : StreamState) (iri : IRI) : Bool :=
  isBuiltInAnnotProp iri || st.declSets.annotProps.contains iri

@[inline] private def isObjPropNow (st : StreamState) (iri : IRI) : Bool :=
  isBuiltInObjProp iri || st.declSets.objProps.contains iri

@[inline] private def isDataPropNow (st : StreamState) (iri : IRI) : Bool :=
  isBuiltInDataProp iri || st.declSets.dataProps.contains iri

/-! ### 7. Byte-Level XML Primitives -/

private def skipWS : StreamM Unit := do
  let st ← get
  let p' := skipWSAt st.src st.len st.pos
  if p' != st.pos then set { st with pos := p' }

private def skipComment : StreamM Unit := do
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

private def skipPI : StreamM Unit := do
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

private def scanNameRange : StreamM (Nat × Nat) := do
  let st ← get
  let s := st.src
  let len := st.len
  let start := st.pos
  let mut p := start
  while p < len && isXmlNameByte (byteAt s p) do
    p := p + 1
  if p == start then throw "expected XML name"
  set { st with pos := p }
  return (start, p)

private def scanQuotedRange : StreamM (Nat × Nat × Bool) := do
  let st ← get
  let s := st.src
  let len := st.len
  let mut p := st.pos
  if p >= len then throw "unexpected end of XML input"
  let q := byteAt s p
  if q != 0x22 && q != 0x27 then
    throw s!"expected quoted XML string, got '{Char.ofNat q.toNat}'"
  p := p + 1
  let start := p
  let mut hasAmp := false
  while p < len do
    let b := byteAt s p
    if b == q then
      set { st with pos := p + 1 }
      return (start, p, hasAmp)
    if b == 0x26 then hasAmp := true
    p := p + 1
  throw "unterminated quoted XML string"

private def decodeAttrVal (a : RawAttr) : StreamM String := do
  let st ← get
  if !a.hasAmp then return rawExtract st.src a.valStart a.valEnd
  else match unescapeRange st.entities st.src a.valStart a.valEnd with
    | .ok v => return v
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
              else match unescapeRange st3.entities s vs ve with
                | .ok v => pure v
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

private def skipProlog : StreamM Unit := do
  while true do
    skipWS
    let st ← get
    let s := st.src
    if bytesEqLit s st.pos "<?" then skipPI
    else if bytesEqLit s st.pos "<!--" then skipComment
    else if bytesEqLit s st.pos "<!DOCTYPE" then parseDoctype
    else break

private def scanAttrs : StreamM (Array RawAttr × Bool) := do
  let mut attrs : Array RawAttr := #[]
  while true do
    skipWS
    let st ← get
    let s := st.src
    let len := st.len
    if st.pos >= len then throw "unexpected end of XML tag"
    let b := byteAt s st.pos
    if b == 0x3E then -- '>'
      set { st with pos := st.pos + 1 }
      return (attrs, false)
    else if b == 0x2F then -- '/'
      if st.pos + 1 < len && byteAt s (st.pos + 1) == 0x3E then
        set { st with pos := st.pos + 2 }
        return (attrs, true)
      else throw "expected '/>' in XML tag"
    let (ns, ne) ← scanNameRange
    skipWS
    let st1 ← get
    if st1.pos >= len || byteAt s st1.pos != 0x3D then throw "expected '=' in XML attribute"
    set { st1 with pos := st1.pos + 1 }
    skipWS
    let (vs, ve, hasAmp) ← scanQuotedRange
    attrs := attrs.push ⟨ns, ne, vs, ve, hasAmp⟩
  return (attrs, false)

private def scanCDATA : StreamM String := do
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

private def updateScope (parent : NsScope) (attrs : Array RawAttr) :
    StreamM (NsScope × Option (Std.HashMap String (IRI × VocabTag))) := do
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
      let st ← get
      if st.rootBase.isNone then
        set { st with rootBase := some resolved }
    else if n == 8 && rangeEqLit s a.nameStart a.nameEnd "xml:lang" then
      let val ← decodeAttrVal a
      lang := if val.isEmpty then none else some val
  let savedCache ← if nsChanged then do
      let st ← get
      let old := st.elemCache
      set { st with elemCache := {} }
      pure (some old)
    else pure none
  return ({ nsMap, defaultNS, base, lang }, savedCache)

@[inline] private def restoreCache (saved? : Option (Std.HashMap String (IRI × VocabTag))) : StreamM Unit := do
  if let some old := saved? then
    modify fun st => { st with elemCache := old }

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

private def resolveElemTag (scope : NsScope) (ns ne : Nat) : StreamM (IRI × VocabTag) := do
  let st ← get
  let raw := rawExtract st.src ns ne
  if let some hit := st.elemCache[raw]? then
    return hit
  match expandQNameUncached scope false st.src ns ne with
  | .error e => throw e
  | .ok iri =>
    let entry := (iri, classifyIRI iri)
    modify fun st => { st with elemCache := st.elemCache.insert raw entry }
    return entry

private def expandAttrIRI (scope : NsScope) (ns ne : Nat) : StreamM IRI := do
  let st ← get
  match expandQNameUncached scope true st.src ns ne with
  | .ok iri => return iri
  | .error e => throw e

/-! ### 8. Parsed Attribute Classification -/

private structure NodeAttrs where
  about? : Option String := none
  id? : Option String := none
  nodeId? : Option String := none
  extraProps : Array (IRI × String) := #[]

private structure PropAttrs where
  resource? : Option String := none
  nodeId? : Option String := none
  parseType? : Option String := none
  datatype? : Option String := none
  extraProps : Array (IRI × String) := #[]

private def isRDFSyntaxIRI (iri : IRI) : Bool :=
  iri == rdfNS ++ "about" || iri == rdfNS ++ "ID" || iri == rdfNS ++ "nodeID" ||
  iri == rdfNS ++ "resource" || iri == rdfNS ++ "parseType" || iri == rdfNS ++ "datatype"

private def classifyNodeAttrs (scope : NsScope) (attrs : Array RawAttr) : StreamM NodeAttrs := do
  let st ← get
  let s := st.src
  let mut res : NodeAttrs := {}
  for a in attrs do
    if isControlAttrRange s a.nameStart a.nameEnd then continue
    let iri ← expandAttrIRI scope a.nameStart a.nameEnd
    if iri == rdfNS ++ "about" then
      res := { res with about? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "ID" then
      res := { res with id? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "nodeID" then
      res := { res with nodeId? := some (← decodeAttrVal a) }
    else if !isRDFSyntaxIRI iri then
      res := { res with extraProps := res.extraProps.push (iri, ← decodeAttrVal a) }
  return res

private def classifyPropAttrs (scope : NsScope) (attrs : Array RawAttr) : StreamM PropAttrs := do
  let st ← get
  let s := st.src
  let mut res : PropAttrs := {}
  for a in attrs do
    if isControlAttrRange s a.nameStart a.nameEnd then continue
    let iri ← expandAttrIRI scope a.nameStart a.nameEnd
    if iri == rdfNS ++ "resource" then
      res := { res with resource? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "nodeID" then
      res := { res with nodeId? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "parseType" then
      res := { res with parseType? := some (← decodeAttrVal a) }
    else if iri == rdfNS ++ "datatype" then
      res := { res with datatype? := some (← decodeAttrVal a) }
    else if !isRDFSyntaxIRI iri then
      res := { res with extraProps := res.extraProps.push (iri, ← decodeAttrVal a) }
  return res

private def emitPropAttrList (scope : NsScope) (subj : RDFTerm) (props : Array (IRI × String)) :
    StreamM Unit := do
  for (iri, val) in props do
    if iri == rdfType then
      emitResidual subj rdfType (.iri (resolveIRIFast scope.base val))
    else
      let lit := match scope.lang with
        | some l => RDFTerm.literal val rdfLangString (some l)
        | none => RDFTerm.literal val xsdString none
      emitResidual subj iri lit

@[inline] private def makeLiteralTerm (lex : String) (dt? : Option IRI) (lang? : Option String) : RDFTerm :=
  match dt? with
  | some dt => .literal lex dt none
  | none =>
    match lang? with
    | some l => .literal lex rdfLangString (some l)
    | none => .literal lex xsdString none

private def expectCloseTag (tagStart tagEnd : Nat) : StreamM Unit := do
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

/-! ### 9. Raw Byte-Level Leaf & Reification Skimmers -/

/-- Fast-skip a leaf element's body (text / CDATA / comments / PIs only, NO nested
    elements) and consume its matching closing tag. Returns `none` if a nested
    element or malformed structure is encountered so the caller can fall back. -/
private def tryFastSkipLeafBody (s : String) (len : Nat) (tagStart tagEnd : Nat) (pos0 : Nat) :
    Option Nat := Id.run do
  let mut p := pos0
  while p < len do
    let b := byteAt s p
    if b == 0x3C then -- '<'
      if p + 1 < len && byteAt s (p + 1) == 0x2F then -- '</'
        let cs := p + 2
        let mut ce := cs
        while ce < len && isXmlNameByte (byteAt s ce) do ce := ce + 1
        if !bytesEqRange s tagStart tagEnd cs ce then return none
        let mut q := skipWSAt s len ce
        if q < len && byteAt s q == 0x3E then
          return some (q + 1)
        return none
      else if bytesEqLit s p "<!--" then
        p := p + 4
        let mut closed := false
        while p + 2 < len do
          if byteAt s p == 0x2D && byteAt s (p + 1) == 0x2D && byteAt s (p + 2) == 0x3E then
            p := p + 3; closed := true; break
          p := p + 1
        if !closed then return none
      else if bytesEqLit s p "<![CDATA[" then
        p := p + 9
        let mut closed := false
        while p + 2 < len do
          if byteAt s p == 0x5D && byteAt s (p + 1) == 0x5D && byteAt s (p + 2) == 0x3E then
            p := p + 3; closed := true; break
          p := p + 1
        if !closed then return none
      else if bytesEqLit s p "<?" then
        p := p + 2
        let mut closed := false
        while p + 1 < len do
          if byteAt s p == 0x3F && byteAt s (p + 1) == 0x3E then
            p := p + 2; closed := true; break
          p := p + 1
        if !closed then return none
      else
        -- Nested child element: abort fast skip
        return none
    else
      p := p + 1
  return none

/-- Fast-skip an anonymous `<owl:Axiom>...</owl:Axiom>` or `<owl:Annotation>...</owl:Annotation>`
    block whose children are all simple leaf property elements (no nested elements,
    no `rdf:parseType`, no extra non-RDF property attributes). Returns `none` if
    any child has nested structure so the caller can parse it generally. -/
private def tryFastSkipReificationBlock (s : String) (len : Nat)
    (tagStart tagEnd : Nat) (pos0 : Nat) : Option Nat := Id.run do
  let mut p := pos0
  while p < len do
    p := skipWSAt s len p
    if p >= len then return none
    if byteAt s p != 0x3C then return none -- non-ws text directly in owl:Axiom -> fallback
    if p + 1 < len && byteAt s (p + 1) == 0x2F then -- '</'
      let cs := p + 2
      let mut ce := cs
      while ce < len && isXmlNameByte (byteAt s ce) do ce := ce + 1
      if !bytesEqRange s tagStart tagEnd cs ce then return none
      let q := skipWSAt s len ce
      if q < len && byteAt s q == 0x3E then
        return some (q + 1)
      return none
    else if bytesEqLit s p "<!--" then
      p := p + 4
      let mut closed := false
      while p + 2 < len do
        if byteAt s p == 0x2D && byteAt s (p + 1) == 0x2D && byteAt s (p + 2) == 0x3E then
          p := p + 3; closed := true; break
        p := p + 1
      if !closed then return none
    else if bytesEqLit s p "<?" then
      p := p + 2
      let mut closed := false
      while p + 1 < len do
        if byteAt s p == 0x3F && byteAt s (p + 1) == 0x3E then
          p := p + 2; closed := true; break
        p := p + 1
      if !closed then return none
    else
      -- Depth-1 child property element: <childTag attrs... (/> | > leaf </childTag>)
      let cts := p + 1
      let mut cte := cts
      while cte < len && isXmlNameByte (byteAt s cte) do cte := cte + 1
      if cte == cts then return none
      p := cte
      let mut selfClose := false
      while true do
        p := skipWSAt s len p
        if p >= len then return none
        let b := byteAt s p
        if b == 0x3E then p := p + 1; break
        else if b == 0x2F && p + 1 < len && byteAt s (p + 1) == 0x3E then
          p := p + 2; selfClose := true; break
        -- Attribute name: allow only rdf:resource, rdf:nodeID, rdf:datatype, xml:*, xmlns*
        let ans := p
        while p < len && isXmlNameByte (byteAt s p) do p := p + 1
        let ane := p
        if ane == ans then return none
        let okAttr :=
          rangeEqLit s ans ane "rdf:resource" ||
          rangeEqLit s ans ane "rdf:nodeID" ||
          rangeEqLit s ans ane "rdf:datatype" ||
          rangeEqLit s ans ane "xml:lang" ||
          rangeEqLit s ans ane "xml:base" ||
          rangeEqLit s ans ane "xmlns" ||
          (ane - ans > 6 && bytesEqLit s ans "xmlns:")
        if !okAttr then return none
        p := skipWSAt s len p
        if p >= len || byteAt s p != 0x3D then return none
        p := skipWSAt s len (p + 1)
        if p >= len then return none
        let q := byteAt s p
        if q != 0x22 && q != 0x27 then return none
        p := p + 1
        while p < len && byteAt s p != q do p := p + 1
        if p >= len then return none
        p := p + 1
      if !selfClose then
        match tryFastSkipLeafBody s len cts cte p with
        | some pNext => p := pNext
        | none => return none
  return none

/-! ### 10. Raw XML Literal Capture (for `rdf:parseType="Literal"`) -/

private partial def captureRawXMLChildren (tagStart tagEnd : Nat) : StreamM String := do
  -- Captures raw inner XML bytes up to matching </tag>, preserving nested tags.
  let st0 ← get
  let s := st0.src
  let len := st0.len
  let start := st0.pos
  let mut p := start
  let mut depth : Nat := 0
  while p < len do
    let b := byteAt s p
    if b == 0x3C then
      if bytesEqLit s p "<!--" then
        p := p + 4
        while p + 2 < len && !(byteAt s p == 0x2D && byteAt s (p + 1) == 0x2D && byteAt s (p + 2) == 0x3E) do
          p := p + 1
        p := p + 3
      else if bytesEqLit s p "<![CDATA[" then
        p := p + 9
        while p + 2 < len && !(byteAt s p == 0x5D && byteAt s (p + 1) == 0x5D && byteAt s (p + 2) == 0x3E) do
          p := p + 1
        p := p + 3
      else if bytesEqLit s p "<?" then
        p := p + 2
        while p + 1 < len && !(byteAt s p == 0x3F && byteAt s (p + 1) == 0x3E) do
          p := p + 1
        p := p + 2
      else if p + 1 < len && byteAt s (p + 1) == 0x2F then
        if depth == 0 then
          let body := rawExtract s start p
          set { st0 with pos := p }
          expectCloseTag tagStart tagEnd
          return body
        else
          depth := depth - 1
          p := p + 2
          while p < len && byteAt s p != 0x3E do p := p + 1
          p := p + 1
      else
        -- Opening tag: check if self-closing
        p := p + 1
        let mut selfC := false
        while p < len do
          let c := byteAt s p
          if c == 0x22 || c == 0x27 then
            let q := c; p := p + 1
            while p < len && byteAt s p != q do p := p + 1
            p := p + 1
          else if c == 0x2F && p + 1 < len && byteAt s (p + 1) == 0x3E then
            selfC := true; p := p + 2; break
          else if c == 0x3E then
            p := p + 1; break
          else p := p + 1
        if !selfC then depth := depth + 1
    else
      p := p + 1
  throw s!"unterminated rdf:parseType='Literal' in <{rawExtract s tagStart tagEnd}>"

/-! ### 11. General Streaming RDF/XML → Residual Triples -/

private def readLeafTextOrDetectChild (tagStart tagEnd : Nat) : StreamM (Except Unit String) := do
  -- Reads text/CDATA/comments until </tag>. If a child `<elem` is encountered BEFORE
  -- any non-whitespace text, rewinds to that `<elem` and returns `.error ()`.
  let st0 ← get
  let s := st0.src
  let len := st0.len
  let mut parts : Array String := #[]
  let mut hasNonWS := false
  while true do
    let st ← get
    let p := st.pos
    if p >= len then throw s!"unterminated XML element <{rawExtract s tagStart tagEnd}>"
    if byteAt s p == 0x3C then
      if p + 1 < len && byteAt s (p + 1) == 0x2F then
        expectCloseTag tagStart tagEnd
        if parts.size == 0 then return .ok ""
        else if parts.size == 1 then return .ok parts[0]!
        else return .ok ("".intercalate parts.toList)
      else if bytesEqLit s p "<!--" then
        skipComment
      else if bytesEqLit s p "<?" then
        skipPI
      else if bytesEqLit s p "<![CDATA[" then
        let txt ← scanCDATA
        if !txt.isEmpty then hasNonWS := true
        parts := parts.push txt
      else
        -- Found a nested child element
        if hasNonWS then
          throw "unexpected nested element inside literal property element"
        return .error ()
    else
      let tStart := p
      let mut q := p
      let mut hasAmp := false
      while q < len && byteAt s q != 0x3C do
        if byteAt s q == 0x26 then hasAmp := true
        q := q + 1
      set { st with pos := q }
      if !hasAmp then
        if !isAllWSRange s tStart q then hasNonWS := true
        parts := parts.push (rawExtract s tStart q)
      else
        let decoded ← match unescapeRange st.entities s tStart q with
          | .ok v => pure v
          | .error e => throw e
        if !decoded.toList.all (·.isWhitespace) then hasNonWS := true
        parts := parts.push decoded
  return .ok ""

mutual

/-- Parse a complete XML node element (positioned at `<`) and emit its RDF triples
    into `residualTriples`, returning its subject term. -/
private partial def parseNodeToResidual (parentScope : NsScope) : StreamM RDFTerm := do
  let st0 ← get
  let s := st0.src
  let len := st0.len
  if st0.pos >= len || byteAt s st0.pos != 0x3C then throw "expected '<' for RDF node element"
  set { st0 with pos := st0.pos + 1 }
  let (ts, te) ← scanNameRange
  let (rawAttrs, selfClose) ← scanAttrs
  let (scope, savedCache) ← updateScope parentScope rawAttrs
  let res ← (do
    let (tagIRI, _) ← resolveElemTag scope ts te
    let na ← classifyNodeAttrs scope rawAttrs
    let subj : RDFTerm ← match na.about?, na.id?, na.nodeId? with
      | some a, none, none => pure (.iri (resolveIRIFast scope.base a))
      | none, some i, none => pure (.iri (resolveIRIFast scope.base ("#" ++ i)))
      | none, none, some nid => pure (.bnode nid)
      | none, none, none => freshBNode
      | _, _, _ => throw s!"RDF/XML node element <{rawExtract s ts te}> has conflicting rdf:about / rdf:ID / rdf:nodeID attributes"
    if tagIRI != rdfNS ++ "Description" then
      emitResidual subj rdfType (.iri tagIRI)
    if !na.extraProps.isEmpty then
      emitPropAttrList scope subj na.extraProps
    if !selfClose then
      while true do
        skipWS
        let st ← get
        if st.pos >= len then throw s!"unterminated XML element <{rawExtract s ts te}>"
        if byteAt s st.pos == 0x3C then
          if st.pos + 1 < len && byteAt s (st.pos + 1) == 0x2F then
            expectCloseTag ts te
            break
          else if bytesEqLit s st.pos "<!--" then
            skipComment
          else if bytesEqLit s st.pos "<?" then
            skipPI
          else
            parsePropToResidual scope subj
        else
          throw s!"unexpected character data inside RDF node element <{rawExtract s ts te}>"
    return subj)
  restoreCache savedCache
  return res

/-- Parse a property element (positioned at `<`) for `subj` and emit into `residualTriples`. -/
private partial def parsePropToResidual (parentScope : NsScope) (subj : RDFTerm) : StreamM Unit := do
  let st0 ← get
  let s := st0.src
  let len := st0.len
  if st0.pos >= len || byteAt s st0.pos != 0x3C then throw "expected '<' for RDF property element"
  set { st0 with pos := st0.pos + 1 }
  let (ts, te) ← scanNameRange
  let (rawAttrs, selfClose) ← scanAttrs
  let (scope, savedCache) ← updateScope parentScope rawAttrs
  (do
    let (predIRI, _) ← resolveElemTag scope ts te
    let pa ← classifyPropAttrs scope rawAttrs
    -- Fast skip for known annotation properties when !keepAnnotations and subject != header
    let stNow ← get
    let isKnownAnnot := !stNow.keepAnnotations && isAnnotPropNow stNow predIRI &&
      stNow.ontologyHeaderTerm != some subj &&
      pa.parseType?.isNone && pa.extraProps.isEmpty
    if isKnownAnnot then
      if selfClose then return ()
      if let some pNext := tryFastSkipLeafBody s len ts te stNow.pos then
        set { stNow with pos := pNext }
        return ()
    match pa.parseType? with
    | some "Resource" =>
      let b ← freshBNode
      emitResidual subj predIRI b
      if !selfClose then
        while true do
          skipWS
          let st ← get
          if st.pos >= len then throw s!"unterminated <{rawExtract s ts te}>"
          if bytesEqLit s st.pos "</" then expectCloseTag ts te; break
          else if bytesEqLit s st.pos "<!--" then skipComment
          else if bytesEqLit s st.pos "<?" then skipPI
          else parsePropToResidual scope b
    | some "Collection" =>
      let mut items : Array RDFTerm := #[]
      if !selfClose then
        while true do
          skipWS
          let st ← get
          if st.pos >= len then throw s!"unterminated <{rawExtract s ts te}>"
          if bytesEqLit s st.pos "</" then expectCloseTag ts te; break
          else if bytesEqLit s st.pos "<!--" then skipComment
          else if bytesEqLit s st.pos "<?" then skipPI
          else
            let item ← parseNodeToResidual scope
            items := items.push item
      -- Build rdf:first / rdf:rest / rdf:nil chain
      let mut head : RDFTerm := .iri rdfNil
      let mut idx := items.size
      while idx > 0 do
        idx := idx - 1
        let cell ← freshBNode
        emitResidual cell rdfFirst items[idx]!
        emitResidual cell rdfRest head
        head := cell
      emitResidual subj predIRI head
    | some "Literal" =>
      let xmlStr ← if selfClose then pure "" else captureRawXMLChildren ts te
      emitResidual subj predIRI (.literal xmlStr rdfXMLLiteral none)
    | some other =>
      throw s!"unsupported rdf:parseType='{other}'"
    | none =>
      match pa.resource?, pa.nodeId? with
      | some r, none =>
        let obj := RDFTerm.iri (resolveIRIFast scope.base r)
        emitResidual subj predIRI obj
        if !pa.extraProps.isEmpty then emitPropAttrList scope obj pa.extraProps
        if !selfClose then
          match ← readLeafTextOrDetectChild ts te with
          | .ok _ => pure ()
          | .error () => throw s!"unexpected child element inside rdf:resource property <{rawExtract s ts te}>"
      | none, some nid =>
        let obj := RDFTerm.bnode nid
        emitResidual subj predIRI obj
        if !pa.extraProps.isEmpty then emitPropAttrList scope obj pa.extraProps
        if !selfClose then
          match ← readLeafTextOrDetectChild ts te with
          | .ok _ => pure ()
          | .error () => throw s!"unexpected child element inside rdf:nodeID property <{rawExtract s ts te}>"
      | some _, some _ =>
        throw s!"property element <{rawExtract s ts te}> cannot have both rdf:resource and rdf:nodeID"
      | none, none =>
        if selfClose then
          if !pa.extraProps.isEmpty then
            let obj ← freshBNode
            emitResidual subj predIRI obj
            emitPropAttrList scope obj pa.extraProps
          else
            let dtOpt := pa.datatype?.map (resolveIRIFast scope.base)
            emitResidual subj predIRI (makeLiteralTerm "" dtOpt scope.lang)
        else
          match ← readLeafTextOrDetectChild ts te with
          | .ok lex =>
            if !pa.extraProps.isEmpty && lex.toList.all (·.isWhitespace) then
              let obj ← freshBNode
              emitResidual subj predIRI obj
              emitPropAttrList scope obj pa.extraProps
            else
              let dtOpt := pa.datatype?.map (resolveIRIFast scope.base)
              emitResidual subj predIRI (makeLiteralTerm lex dtOpt scope.lang)
          | .error () =>
            -- Single child node element
            let obj ← parseNodeToResidual scope
            emitResidual subj predIRI obj
            -- Skip trailing whitespace/comments and close tag
            while true do
              skipWS
              let st ← get
              if st.pos >= len then throw s!"unterminated <{rawExtract s ts te}>"
              if bytesEqLit s st.pos "</" then expectCloseTag ts te; break
              else if bytesEqLit s st.pos "<!--" then skipComment
              else if bytesEqLit s st.pos "<?" then skipPI
              else throw s!"property element <{rawExtract s ts te}> must have at most one child node element")
  restoreCache savedCache

end

/-! ### 12. Direct Inline ClassExpr & ObjectProperty Streaming Decoders -/

private def parseNonNegIntStr (lex : String) : Option Nat := Id.run do
  let len := lex.utf8ByteSize
  if len == 0 then return none
  let mut acc : Nat := 0
  let mut i := 0
  while i < len do
    let b := byteAt lex i
    if b >= 0x30 && b <= 0x39 then acc := acc * 10 + (b.toNat - 0x30)
    else return none
    i := i + 1
  return some acc

private inductive InlineRes (α : Type) where
  | ok (val : α) (decls : List (EntityKind × IRI)) (usedObjProps : List IRI)
  | fallback

private def skipToNextTagOrClose (ts te : Nat) : StreamM Bool := do
  -- Returns true if closing tag `</tag>` was consumed; false if positioned at `<child`.
  let st0 ← get
  let s := st0.src
  let len := st0.len
  while true do
    skipWS
    let st ← get
    if st.pos >= len then throw s!"unterminated <{rawExtract s ts te}>"
    if byteAt s st.pos != 0x3C then return false -- unexpected text, let caller handle
    if bytesEqLit s st.pos "</" then
      expectCloseTag ts te
      return true
    else if bytesEqLit s st.pos "<!--" then
      skipComment
    else if bytesEqLit s st.pos "<?" then
      skipPI
    else
      return false
  return false

/-- Try to parse an inline object-property node (positioned at `<`) inside a
    property-chain collection or `owl:onProperty`. -/
private partial def tryParseInlineObjPropNode (parentScope : NsScope) :
    StreamM (InlineRes ObjectProperty) := do
  let st0 ← get
  let s := st0.src
  if st0.pos >= st0.len || byteAt s st0.pos != 0x3C then return .fallback
  set { st0 with pos := st0.pos + 1 }
  let (ts, te) ← scanNameRange
  let (rawAttrs, selfClose) ← scanAttrs
  let (scope, savedCache) ← updateScope parentScope rawAttrs
  let out ← (do
    let (_, tagKind) ← resolveElemTag scope ts te
    let na ← classifyNodeAttrs scope rawAttrs
    if !na.extraProps.isEmpty || na.nodeId?.isSome then return .fallback
    let subjIRI? : Option IRI ← match na.about?, na.id? with
      | some a, none => pure (some (resolveIRIFast scope.base a))
      | none, some i => pure (some (resolveIRIFast scope.base ("#" ++ i)))
      | none, none => pure none
      | some _, some _ => return .fallback
    match subjIRI? with
    | some iri =>
      if !selfClose then
        if !(← skipToNextTagOrClose ts te) then return .fallback
      if tagKind == .rdfDescription then return .ok (.named iri) [] []
      else if tagKind == .owlObjectProperty then return .ok (.named iri) [(.objectProperty, iri)] []
      else return .fallback
    | none =>
      -- Anonymous inverse property: <rdf:Description> or <owl:ObjectProperty> with single <owl:inverseOf rdf:resource="..."/>
      if tagKind != .rdfDescription && tagKind != .owlObjectProperty then return .fallback
      if selfClose then return .fallback
      let mut invTarget : Option IRI := none
      let mut ok := true
      while true do
        if ← skipToNextTagOrClose ts te then break
        let st ← get
        if byteAt s st.pos != 0x3C then ok := false; break
        set { st with pos := st.pos + 1 }
        let (pts, pte) ← scanNameRange
        let (pRawAttrs, pSelfClose) ← scanAttrs
        let (pScope, pSaved) ← updateScope scope pRawAttrs
        let (_, pKind) ← resolveElemTag pScope pts pte
        let pa ← classifyPropAttrs pScope pRawAttrs
        restoreCache pSaved
        if pKind == .owlInverseOf && invTarget.isNone && pa.parseType?.isNone &&
           pa.extraProps.isEmpty && pa.nodeId?.isNone then
          if let some r := pa.resource? then
            if !pSelfClose then
              if !(← skipToNextTagOrClose pts pte) then ok := false; break
            invTarget := some (resolveIRIFast pScope.base r)
          else ok := false; break
        else ok := false; break
      if ok then
        if let some r := invTarget then return .ok (.inverse r) [] []
        else return .fallback
      else return .fallback)
  restoreCache savedCache
  return out

mutual

/-- Try to parse a property element's object directly as a `ClassExpr` (given the
    already-parsed opening tag `(pts, pte)`, `pScope`, `pa`, `pSelfClose`). -/
private partial def tryParseClassExprPropObj (pScope : NsScope) (pts pte : Nat)
    (pa : PropAttrs) (pSelfClose : Bool) : StreamM (InlineRes ClassExpr) := do
  if pa.parseType?.isSome || !pa.extraProps.isEmpty || pa.nodeId?.isSome then
    return .fallback
  if let some r := pa.resource? then
    let iri := resolveIRIFast pScope.base r
    if !pSelfClose then
      if !(← skipToNextTagOrClose pts pte) then return .fallback
    return .ok (.named iri) [] []
  if pSelfClose then return .fallback
  -- Expect a single nested node element
  if ← skipToNextTagOrClose pts pte then return .fallback -- empty body, not a ClassExpr
  let st1 ← get
  if st1.pos >= st1.len || byteAt st1.src st1.pos != 0x3C then return .fallback
  let inner ← tryParseInlineClassExprNode pScope
  match inner with
  | .fallback => return .fallback
  | .ok ce ds ups =>
    if ← skipToNextTagOrClose pts pte then
      return .ok ce ds ups
    else
      return .fallback

/-- Try to parse an inline anonymous (or named leaf) class expression node element
    positioned at `<`. Does NOT mutate `declarations`/`directAxioms` on fallback. -/
private partial def tryParseInlineClassExprNode (parentScope : NsScope) :
    StreamM (InlineRes ClassExpr) := do
  let st0 ← get
  let s := st0.src
  let len := st0.len
  if st0.pos >= len || byteAt s st0.pos != 0x3C then return .fallback
  set { st0 with pos := st0.pos + 1 }
  let (ts, te) ← scanNameRange
  let (rawAttrs, selfClose) ← scanAttrs
  let (scope, savedCache) ← updateScope parentScope rawAttrs
  let out ← (do
    let (_, tagKind) ← resolveElemTag scope ts te
    let na ← classifyNodeAttrs scope rawAttrs
    if !na.extraProps.isEmpty || na.nodeId?.isSome then return .fallback
    let subjIRI? : Option IRI ← match na.about?, na.id? with
      | some a, none => pure (some (resolveIRIFast scope.base a))
      | none, some i => pure (some (resolveIRIFast scope.base ("#" ++ i)))
      | none, none => pure none
      | some _, some _ => return .fallback
    match subjIRI? with
    | some iri =>
      -- Named leaf reference inside Collection / subClassOf: <rdf:Description rdf:about="..."/> or <owl:Class rdf:about="..."/>
      if !selfClose then
        if !(← skipToNextTagOrClose ts te) then return .fallback
      if tagKind == .rdfDescription then return .ok (.named iri) [] []
      else if tagKind == .owlClass then return .ok (.named iri) [(.cls, iri)] []
      else return .fallback
    | none =>
      if selfClose then return .fallback
      if tagKind == .owlRestriction then
        -- Parse inline <owl:Restriction>
        let mut onProp? : Option ObjectProperty := none
        let mut onPropIRI? : Option IRI := none
        let mut fillerKind : Nat := 0 -- 1=some, 2=all, 3=hasValueInd, 4=hasSelf, 5=minQ, 6=maxQ, 7=exactQ, 8=min, 9=max, 10=exact
        let mut fillerCE? : Option ClassExpr := none
        let mut hasValInd? : Option Individual := none
        let mut cardNum? : Option Nat := none
        let mut onClassCE? : Option ClassExpr := none
        let mut decls : List (EntityKind × IRI) := []
        let mut usedUps : List IRI := []
        let mut ok := true
        while true do
          if ← skipToNextTagOrClose ts te then break
          let st ← get
          if byteAt s st.pos != 0x3C then ok := false; break
          set { st with pos := st.pos + 1 }
          let (pts, pte) ← scanNameRange
          let (pRawAttrs, pSelfClose) ← scanAttrs
          let (pScope, pSaved) ← updateScope scope pRawAttrs
          let (_, pKind) ← resolveElemTag pScope pts pte
          let pa ← classifyPropAttrs pScope pRawAttrs
          match pKind with
          | .owlOnProperty =>
            if onProp?.isSome || pa.parseType?.isSome || !pa.extraProps.isEmpty || pa.nodeId?.isSome then
              restoreCache pSaved; ok := false; break
            if let some r := pa.resource? then
              if !pSelfClose then
                if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
              let pIRI := resolveIRIFast pScope.base r
              onProp? := some (.named pIRI)
              onPropIRI? := some pIRI
              restoreCache pSaved
            else if !pSelfClose then
              if ← skipToNextTagOrClose pts pte then restoreCache pSaved; ok := false; break
              match ← tryParseInlineObjPropNode pScope with
              | .ok op ds ups =>
                if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
                onProp? := some op
                decls := ds ++ decls
                usedUps := ups ++ usedUps
                restoreCache pSaved
              | .fallback => restoreCache pSaved; ok := false; break
            else restoreCache pSaved; ok := false; break
          | .owlSomeValuesFrom =>
            if fillerKind != 0 then restoreCache pSaved; ok := false; break
            match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
            | .ok ce ds ups =>
              fillerKind := 1; fillerCE? := some ce
              decls := ds ++ decls; usedUps := ups ++ usedUps
              restoreCache pSaved
            | .fallback => restoreCache pSaved; ok := false; break
          | .owlAllValuesFrom =>
            if fillerKind != 0 then restoreCache pSaved; ok := false; break
            match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
            | .ok ce ds ups =>
              fillerKind := 2; fillerCE? := some ce
              decls := ds ++ decls; usedUps := ups ++ usedUps
              restoreCache pSaved
            | .fallback => restoreCache pSaved; ok := false; break
          | .owlHasValue =>
            if fillerKind != 0 || pa.parseType?.isSome || !pa.extraProps.isEmpty || pa.nodeId?.isSome then
              restoreCache pSaved; ok := false; break
            if let some r := pa.resource? then
              if !pSelfClose then
                if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
              fillerKind := 3
              hasValInd? := some (.named (resolveIRIFast pScope.base r))
              restoreCache pSaved
            else restoreCache pSaved; ok := false; break
          | .owlHasSelf =>
            if fillerKind != 0 || pa.parseType?.isSome || !pa.extraProps.isEmpty ||
               pa.resource?.isSome || pa.nodeId?.isSome || pSelfClose then
              restoreCache pSaved; ok := false; break
            match ← readLeafTextOrDetectChild pts pte with
            | .ok "true" => fillerKind := 4; restoreCache pSaved
            | _ => restoreCache pSaved; ok := false; break
          | .owlMinQualifiedCardinality | .owlMaxQualifiedCardinality | .owlQualifiedCardinality
          | .owlMinCardinality | .owlMaxCardinality | .owlCardinality =>
            if fillerKind != 0 || pa.parseType?.isSome || !pa.extraProps.isEmpty ||
               pa.resource?.isSome || pa.nodeId?.isSome || pSelfClose then
              restoreCache pSaved; ok := false; break
            match ← readLeafTextOrDetectChild pts pte with
            | .ok lex =>
              match parseNonNegIntStr lex with
              | some n =>
                cardNum? := some n
                fillerKind := match pKind with
                  | .owlMinQualifiedCardinality => 5
                  | .owlMaxQualifiedCardinality => 6
                  | .owlQualifiedCardinality => 7
                  | .owlMinCardinality => 8
                  | .owlMaxCardinality => 9
                  | _ => 10
                restoreCache pSaved
              | none => restoreCache pSaved; ok := false; break
            | .error () => restoreCache pSaved; ok := false; break
          | .owlOnClass =>
            if onClassCE?.isSome then restoreCache pSaved; ok := false; break
            match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
            | .ok ce ds ups =>
              onClassCE? := some ce
              decls := ds ++ decls; usedUps := ups ++ usedUps
              restoreCache pSaved
            | .fallback => restoreCache pSaved; ok := false; break
          | _ =>
            restoreCache pSaved; ok := false; break
        if !ok then return .fallback
        let some op := onProp? | return .fallback
        -- Verify property kind is unambiguously ObjectProperty when needed
        let stNow ← get
        let objPropSafe : Bool := match onPropIRI? with
          | none => true -- inverse property is always ObjectProperty
          | some pIRI => isObjPropNow stNow pIRI && !isDataPropNow stNow pIRI
        let usedUps' := match onPropIRI? with
          | some pIRI => pIRI :: usedUps
          | none => usedUps
        match fillerKind, fillerCE?, hasValInd?, cardNum?, onClassCE? with
        | 1, some ce, _, _, none =>
          if objPropSafe then return .ok (.objectSome op ce) decls usedUps'
          else return .fallback
        | 2, some ce, _, _, none =>
          if objPropSafe then return .ok (.objectAll op ce) decls usedUps'
          else return .fallback
        | 3, _, some ind, _, none =>
          return .ok (.objectValue op ind) decls usedUps
        | 4, _, _, _, none =>
          return .ok (.objectSelf op) decls usedUps
        | 5, _, _, some n, some ce =>
          return .ok (.objectMin n op ce) decls usedUps
        | 6, _, _, some n, some ce =>
          return .ok (.objectMax n op ce) decls usedUps
        | 7, _, _, some n, some ce =>
          return .ok (.objectExact n op ce) decls usedUps
        | 8, _, _, some n, none =>
          if objPropSafe then return .ok (.objectMin n op (.named thing)) decls usedUps'
          else return .fallback
        | 9, _, _, some n, none =>
          if objPropSafe then return .ok (.objectMax n op (.named thing)) decls usedUps'
          else return .fallback
        | 10, _, _, some n, none =>
          if objPropSafe then return .ok (.objectExact n op (.named thing)) decls usedUps'
          else return .fallback
        | _, _, _, _, _ => return .fallback
      else if tagKind == .owlClass || tagKind == .rdfDescription then
        -- Anonymous boolean / enumeration class expression: single child property
        if ← skipToNextTagOrClose ts te then return .fallback
        let st ← get
        if byteAt s st.pos != 0x3C then return .fallback
        set { st with pos := st.pos + 1 }
        let (pts, pte) ← scanNameRange
        let (pRawAttrs, pSelfClose) ← scanAttrs
        let (pScope, pSaved) ← updateScope scope pRawAttrs
        let (_, pKind) ← resolveElemTag pScope pts pte
        let pa ← classifyPropAttrs pScope pRawAttrs
        let innerRes : InlineRes ClassExpr ← match pKind with
          | .owlComplementOf =>
            match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
            | .ok c ds ups => pure (.ok (.complement c) ds ups)
            | .fallback => pure .fallback
          | .owlIntersectionOf | .owlUnionOf =>
            if pa.parseType? == some "Collection" && pa.extraProps.isEmpty && !pSelfClose then
              let mut items : Array ClassExpr := #[]
              let mut decls : List (EntityKind × IRI) := []
              let mut usedUps : List IRI := []
              let mut ok := true
              while true do
                if ← skipToNextTagOrClose pts pte then break
                match ← tryParseInlineClassExprNode pScope with
                | .ok ce ds ups =>
                  items := items.push ce
                  decls := ds ++ decls
                  usedUps := ups ++ usedUps
                | .fallback => ok := false; break
              if ok then
                let ce := if pKind == .owlIntersectionOf then ClassExpr.intersect items.toList
                          else ClassExpr.unite items.toList
                pure (.ok ce decls usedUps)
              else pure .fallback
            else pure .fallback
          | .owlOneOf =>
            if pa.parseType? == some "Collection" && pa.extraProps.isEmpty && !pSelfClose then
              let mut inds : Array Individual := #[]
              let mut decls : List (EntityKind × IRI) := []
              let mut ok := true
              while true do
                if ← skipToNextTagOrClose pts pte then break
                let stI ← get
                if byteAt s stI.pos != 0x3C then ok := false; break
                set { stI with pos := stI.pos + 1 }
                let (its, ite) ← scanNameRange
                let (iRawAttrs, iSelfClose) ← scanAttrs
                let (iScope, iSaved) ← updateScope pScope iRawAttrs
                let (_, iKind) ← resolveElemTag iScope its ite
                let ina ← classifyNodeAttrs iScope iRawAttrs
                restoreCache iSaved
                if !ina.extraProps.isEmpty || ina.nodeId?.isSome then ok := false; break
                let iri? : Option IRI := match ina.about?, ina.id? with
                  | some a, none => some (resolveIRIFast iScope.base a)
                  | none, some i => some (resolveIRIFast iScope.base ("#" ++ i))
                  | _, _ => none
                match iri? with
                | some iri =>
                  if !iSelfClose then
                    if !(← skipToNextTagOrClose its ite) then ok := false; break
                  if iKind == .rdfDescription then inds := inds.push (.named iri)
                  else if iKind == .owlNamedIndividual then
                    inds := inds.push (.named iri); decls := (.namedIndividual, iri) :: decls
                  else ok := false; break
                | none => ok := false; break
              if ok then pure (.ok (.oneOf inds.toList) decls [])
              else pure .fallback
            else pure .fallback
          | _ => pure .fallback
        restoreCache pSaved
        match innerRes with
        | .fallback => return .fallback
        | .ok ce ds ups =>
          -- Must have NO extra children on the anonymous <owl:Class>
          if ← skipToNextTagOrClose ts te then
            return .ok ce ds ups
          else return .fallback
      else return .fallback)
  restoreCache savedCache
  return out

end

private def commitInlineMeta (decls : List (EntityKind × IRI)) (usedUps : List IRI) : StreamM Unit := do
  for (k, iri) in decls do
    addDecl k iri
  if !usedUps.isEmpty then
    modify fun st =>
      let u' := usedUps.foldl (fun acc p => acc.insert p) st.usedAsObjProp
      { st with usedAsObjProp := u' }

/-! ### 13. Top-Level Direct Streaming Node Handlers -/

private def streamOntologyHeader (scope : NsScope) (ts te : Nat) (na : NodeAttrs)
    (selfClose : Bool) : StreamM Unit := do
  let st0 ← get
  let s := st0.src
  let len := st0.len
  let hc := st0.headerCount + 1
  if hc > 1 then throw "multiple owl:Ontology headers in a single RDF graph"
  if st0.sawNonHeaderNode then
    modify fun st => { st with needsFallback := true }
  let hdrTerm : RDFTerm ← match na.about?, na.id?, na.nodeId? with
    | some a, none, none => pure (.iri (resolveIRIFast scope.base a))
    | none, some i, none => pure (.iri (resolveIRIFast scope.base ("#" ++ i)))
    | none, none, some nid => pure (.bnode nid)
    | none, none, none => freshBNode
    | _, _, _ => throw s!"RDF/XML node element <{rawExtract s ts te}> has conflicting rdf:about / rdf:ID / rdf:nodeID attributes"
  let ontIRI? := match hdrTerm with | .iri i => some i | _ => none
  modify fun st => { st with
    headerCount := hc
    ontologyHeaderTerm := some hdrTerm
    ontologyIRI := ontIRI?
  }
  -- Check if property attributes have rdf:type (rare); non-rdf:type attrs on header are consumed/ignored
  for (iri, val) in na.extraProps do
    if iri == rdfType then
      emitResidual hdrTerm rdfType (.iri (resolveIRIFast scope.base val))
    else if iri == owlVersionIRI then
      modify fun st => { st with versionIRI := some (resolveIRIFast scope.base val) }
    else if iri == owlImports then
      modify fun st => { st with imports := st.imports.push (resolveIRIFast scope.base val) }
  if selfClose then return
  while true do
    if ← skipToNextTagOrClose ts te then break
    let st ← get
    if byteAt s st.pos != 0x3C then
      throw s!"unexpected character data inside <{rawExtract s ts te}>"
    let propStart := st.pos
    set { st with pos := st.pos + 1 }
    let (pts, pte) ← scanNameRange
    let (pRawAttrs, pSelfClose) ← scanAttrs
    let (pScope, pSaved) ← updateScope scope pRawAttrs
    let (_, pKind) ← resolveElemTag pScope pts pte
    let pa ← classifyPropAttrs pScope pRawAttrs
    match pKind with
    | .owlVersionIRI =>
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if !pSelfClose then
            if !(← skipToNextTagOrClose pts pte) then
              restoreCache pSaved
              modify fun st => { st with pos := propStart }
              parsePropToResidual scope hdrTerm
              continue
          let vIRI := resolveIRIFast pScope.base r
          modify fun st => { st with versionIRI := some vIRI }
          restoreCache pSaved
        else
          restoreCache pSaved
          throw "owl:versionIRI must be an IRI"
      else
        restoreCache pSaved
        modify fun st => { st with pos := propStart }
        parsePropToResidual scope hdrTerm
    | .owlImports =>
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if !pSelfClose then
            if !(← skipToNextTagOrClose pts pte) then
              restoreCache pSaved
              modify fun st => { st with pos := propStart }
              parsePropToResidual scope hdrTerm
              continue
          let impIRI := resolveIRIFast pScope.base r
          modify fun st => { st with imports := st.imports.push impIRI }
          restoreCache pSaved
        else
          restoreCache pSaved
          throw "owl:imports must be an IRI"
      else
        restoreCache pSaved
        modify fun st => { st with pos := propStart }
        parsePropToResidual scope hdrTerm
    | .rdfType =>
      restoreCache pSaved
      modify fun st => { st with pos := propStart }
      parsePropToResidual scope hdrTerm
    | _ =>
      -- Ontology-header annotation (W3C Table 4): consumed & discarded
      restoreCache pSaved
      if pa.parseType?.isNone && pa.extraProps.isEmpty then
        if pSelfClose then continue
        let stAfter ← get
        if let some pNext := tryFastSkipLeafBody s len pts pte stAfter.pos then
          set { stAfter with pos := pNext }
          continue
      modify fun st => { st with pos := propStart }
      parsePropToResidual scope hdrTerm

private def streamNamedEntityChildren (scope : NsScope) (ts te : Nat)
    (kind : EntityKind) (subjIRI : IRI) : StreamM Unit := do
  let st0 ← get
  let s := st0.src
  let len := st0.len
  let subj : RDFTerm := .iri subjIRI
  while true do
    if ← skipToNextTagOrClose ts te then break
    let st ← get
    if byteAt s st.pos != 0x3C then
      throw s!"unexpected character data inside <{rawExtract s ts te}>"
    let propStart := st.pos
    set { st with pos := st.pos + 1 }
    let (pts, pte) ← scanNameRange
    let (pRawAttrs, pSelfClose) ← scanAttrs
    let (pScope, pSaved) ← updateScope scope pRawAttrs
    let (predIRI, pKind) ← resolveElemTag pScope pts pte
    -- Fast path 1: Known annotation property (covers ~55% of all OBO elements!)
    let (isAnn, keepAnn, docId) ← do
      let stNow ← get
      pure (isAnnotPropNow stNow predIRI, stNow.keepAnnotations, stNow.docId)
    if isAnn then
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty then
        if !keepAnn then
          if pSelfClose then
            restoreCache pSaved; continue
          let curPos := (← get).pos
          if let some pNext := tryFastSkipLeafBody s len pts pte curPos then
            modify fun st => { st with pos := pNext }
            restoreCache pSaved; continue
        else
          -- keepAnnotations = true: direct AnnotationAxiom emission for simple leaf
          match pa.resource?, pa.nodeId? with
          | some r, none =>
            let ok ← if pSelfClose then pure true else skipToNextTagOrClose pts pte
            if ok then
              addDirectAnnot (.assertion predIRI (.iri subjIRI) (.iri (resolveIRIFast pScope.base r)))
              restoreCache pSaved; continue
          | none, some nid =>
            let ok ← if pSelfClose then pure true else skipToNextTagOrClose pts pte
            if ok then
              addDirectAnnot (.assertion predIRI (.iri subjIRI) (.anonymous docId nid))
              restoreCache pSaved; continue
          | none, none =>
            if pSelfClose then
              let dtOpt := pa.datatype?.map (resolveIRIFast pScope.base)
              if let some lit := (makeLiteralTerm "" dtOpt pScope.lang).toOwlLiteral then
                addDirectAnnot (.assertion predIRI (.iri subjIRI) (.literal lit))
                restoreCache pSaved; continue
            else
              let savedPos := (← get).pos
              match ← readLeafTextOrDetectChild pts pte with
              | .ok lex =>
                let dtOpt := pa.datatype?.map (resolveIRIFast pScope.base)
                if let some lit := (makeLiteralTerm lex dtOpt pScope.lang).toOwlLiteral then
                  addDirectAnnot (.assertion predIRI (.iri subjIRI) (.literal lit))
                  restoreCache pSaved; continue
              | .error () =>
                modify fun st => { st with pos := savedPos }
          | _, _ => pure ()
      -- Fallback for complex annotation child
      restoreCache pSaved
      modify fun st => { st with pos := propStart }
      parsePropToResidual scope subj
      continue
    -- Fast path 2: Direct logical axioms by entity kind
    let mut handled := false
    match kind, pKind with
    | .cls, .rdfsSubClassOf =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
      | .ok ce ds ups =>
        commitInlineMeta ds ups
        addDirectAxiom (.subClassOf (.named subjIRI) ce)
        handled := true
      | .fallback => pure ()
    | .cls, .owlEquivalentClass =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
      | .ok ce ds ups =>
        commitInlineMeta ds ups
        addDirectAxiom (.equivalentClasses [.named subjIRI, ce])
        handled := true
      | .fallback => pure ()
    | .cls, .owlDisjointWith =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
      | .ok ce ds ups =>
        commitInlineMeta ds ups
        addDirectAxiom (.disjointClasses [.named subjIRI, ce])
        handled := true
      | .fallback => pure ()
    | .cls, .owlDisjointUnionOf =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType? == some "Collection" && pa.extraProps.isEmpty && !pSelfClose then
        let mut items : Array ClassExpr := #[]
        let mut decls : List (EntityKind × IRI) := []
        let mut usedUps : List IRI := []
        let mut ok := true
        while true do
          if ← skipToNextTagOrClose pts pte then break
          match ← tryParseInlineClassExprNode pScope with
          | .ok ce ds ups =>
            items := items.push ce; decls := ds ++ decls; usedUps := ups ++ usedUps
          | .fallback => ok := false; break
        if ok then
          commitInlineMeta decls usedUps
          addDirectAxiom (.disjointUnion subjIRI items.toList)
          handled := true
    | .cls, .rdfType =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          let tyIRI := resolveIRIFast pScope.base r
          if tyIRI == owlClass then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then handled := true
    | .objectProperty, .rdfType =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          let tyIRI := resolveIRIFast pScope.base r
          let directAx? : Option (Option Axiom) :=
            if tyIRI == owlObjectProperty then some none
            else if tyIRI == owlTransitiveProperty then some (some (.transitiveObjectProperty (.named subjIRI)))
            else if tyIRI == owlSymmetricProperty then some (some (.symmetricObjectProperty (.named subjIRI)))
            else if tyIRI == owlAsymmetricProperty then some (some (.asymmetricObjectProperty (.named subjIRI)))
            else if tyIRI == owlReflexiveProperty then some (some (.reflexiveObjectProperty (.named subjIRI)))
            else if tyIRI == owlIrreflexiveProperty then some (some (.irreflexiveObjectProperty (.named subjIRI)))
            else if tyIRI == owlInverseFunctionalProperty then some (some (.inverseFunctionalObjectProperty (.named subjIRI)))
            else none
          if let some axOpt := directAx? then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
              if let some ax := axOpt then addDirectAxiom ax
              handled := true
    | .objectProperty, .owlInverseOf =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
            addDirectAxiom (.inverseObjectProperties (.named subjIRI) (.named (resolveIRIFast pScope.base r)))
            handled := true
    | .objectProperty, .owlPropertyChainAxiom =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType? == some "Collection" && pa.extraProps.isEmpty && !pSelfClose then
        let mut chain : Array ObjectProperty := #[]
        let mut decls : List (EntityKind × IRI) := []
        let mut usedUps : List IRI := []
        let mut ok := true
        while true do
          if ← skipToNextTagOrClose pts pte then break
          match ← tryParseInlineObjPropNode pScope with
          | .ok op ds ups =>
            chain := chain.push op; decls := ds ++ decls; usedUps := ups ++ usedUps
          | .fallback => ok := false; break
        if ok then
          commitInlineMeta decls usedUps
          addDirectAxiom (.subObjectPropertyChain chain.toList (.named subjIRI))
          handled := true
    | .namedIndividual, .rdfType =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          let tyIRI := resolveIRIFast pScope.base r
          if tyIRI == owlNamedIndividual then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then handled := true
          else if !isSpecialTypeIRI tyIRI then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
              addDirectAxiom (.classAssertion (.named tyIRI) (.named subjIRI))
              handled := true
    | .namedIndividual, .owlSameAs =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
            addDirectAxiom (.sameIndividuals [.named subjIRI, .named (resolveIRIFast pScope.base r)])
            handled := true
    | .namedIndividual, .owlDifferentFrom =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.extraProps.isEmpty && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
            addDirectAxiom (.differentIndividuals [.named subjIRI, .named (resolveIRIFast pScope.base r)])
            handled := true
    | _, _ => pure ()
    restoreCache pSaved
    if !handled then
      modify fun st => { st with pos := propStart }
      parsePropToResidual scope subj

/-- Try to directly stream a top-level anonymous `<owl:AllDisjointClasses>` block. -/
private def tryStreamAllDisjointClasses (scope : NsScope) (ts te : Nat) (selfClose : Bool) :
    StreamM Bool := do
  if selfClose then return false
  let st0 ← get
  let s := st0.src
  let mut members? : Option (List ClassExpr) := none
  let mut decls : List (EntityKind × IRI) := []
  let mut usedUps : List IRI := []
  let mut ok := true
  while true do
    if ← skipToNextTagOrClose ts te then break
    let st ← get
    if byteAt s st.pos != 0x3C then ok := false; break
    set { st with pos := st.pos + 1 }
    let (pts, pte) ← scanNameRange
    let (pRawAttrs, pSelfClose) ← scanAttrs
    let (pScope, pSaved) ← updateScope scope pRawAttrs
    let (_, pKind) ← resolveElemTag pScope pts pte
    let pa ← classifyPropAttrs pScope pRawAttrs
    if pKind == .owlMembers && members?.isNone && pa.parseType? == some "Collection" &&
       pa.extraProps.isEmpty && !pSelfClose then
      let mut items : Array ClassExpr := #[]
      while true do
        if ← skipToNextTagOrClose pts pte then break
        match ← tryParseInlineClassExprNode pScope with
        | .ok ce ds ups =>
          items := items.push ce; decls := ds ++ decls; usedUps := ups ++ usedUps
        | .fallback => ok := false; break
      if ok then members? := some items.toList
      restoreCache pSaved
      if !ok then break
    else
      restoreCache pSaved; ok := false; break
  if ok then
    if let some cs := members? then
      commitInlineMeta decls usedUps
      addDirectAxiom (.disjointClasses cs)
      return true
  return false

/-- Try to directly stream a top-level anonymous `<owl:Restriction>` GCI/disjointness
    block (e.g. `∃r.A ⊑ B`, `∃r.A ⊓ ∃s.B ⊑ ⊥` in Uberon). -/
private def tryStreamTopLevelRestriction (scope : NsScope) (ts te : Nat) (selfClose : Bool) :
    StreamM Bool := do
  if selfClose then return false
  let st0 ← get
  let s := st0.src
  let mut onProp? : Option ObjectProperty := none
  let mut onPropIRI? : Option IRI := none
  let mut fillerKind : Nat := 0 -- 1=some, 2=all
  let mut fillerCE? : Option ClassExpr := none
  let mut targets : Array (Nat × ClassExpr) := #[] -- 1=sub, 2=equiv, 3=disj
  let mut decls : List (EntityKind × IRI) := []
  let mut usedUps : List IRI := []
  let mut ok := true
  while true do
    if ← skipToNextTagOrClose ts te then break
    let st ← get
    if byteAt s st.pos != 0x3C then ok := false; break
    set { st with pos := st.pos + 1 }
    let (pts, pte) ← scanNameRange
    let (pRawAttrs, pSelfClose) ← scanAttrs
    let (pScope, pSaved) ← updateScope scope pRawAttrs
    let (_, pKind) ← resolveElemTag pScope pts pte
    let pa ← classifyPropAttrs pScope pRawAttrs
    match pKind with
    | .owlOnProperty =>
      if onProp?.isSome || pa.parseType?.isSome || !pa.extraProps.isEmpty || pa.nodeId?.isSome then
        restoreCache pSaved; ok := false; break
      if let some r := pa.resource? then
        if !pSelfClose then
          if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
        let pIRI := resolveIRIFast pScope.base r
        onProp? := some (.named pIRI); onPropIRI? := some pIRI
        restoreCache pSaved
      else restoreCache pSaved; ok := false; break
    | .owlSomeValuesFrom | .owlAllValuesFrom =>
      if fillerKind != 0 then restoreCache pSaved; ok := false; break
      match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
      | .ok ce ds ups =>
        fillerKind := if pKind == .owlSomeValuesFrom then 1 else 2
        fillerCE? := some ce
        decls := ds ++ decls; usedUps := ups ++ usedUps
        restoreCache pSaved
      | .fallback => restoreCache pSaved; ok := false; break
    | .rdfsSubClassOf | .owlEquivalentClass | .owlDisjointWith =>
      match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
      | .ok ce ds ups =>
        let tKind := if pKind == .rdfsSubClassOf then 1 else if pKind == .owlEquivalentClass then 2 else 3
        targets := targets.push (tKind, ce)
        decls := ds ++ decls; usedUps := ups ++ usedUps
        restoreCache pSaved
      | .fallback => restoreCache pSaved; ok := false; break
    | _ =>
      restoreCache pSaved; ok := false; break
  if !ok || targets.isEmpty then return false
  let some op := onProp? | return false
  let some filler := fillerCE? | return false
  let stNow ← get
  let objPropSafe := match onPropIRI? with
    | none => true
    | some pIRI => isObjPropNow stNow pIRI && !isDataPropNow stNow pIRI
  if !objPropSafe then return false
  let lhs := if fillerKind == 1 then ClassExpr.objectSome op filler else ClassExpr.objectAll op filler
  let usedUps' := match onPropIRI? with | some pIRI => pIRI :: usedUps | none => usedUps
  commitInlineMeta decls usedUps'
  for (tk, rhs) in targets do
    match tk with
    | 1 => addDirectAxiom (.subClassOf lhs rhs)
    | 2 => addDirectAxiom (.equivalentClasses [lhs, rhs])
    | _ => addDirectAxiom (.disjointClasses [lhs, rhs])
  return true

/-- Stream one top-level RDF/XML node element (positioned at `<`). -/
private def streamTopLevelNode (parentScope : NsScope) : StreamM Unit := do
  let st0 ← get
  let s := st0.src
  let len := st0.len
  let nodeStart := st0.pos
  if nodeStart >= len || byteAt s nodeStart != 0x3C then
    throw "expected '<' for top-level RDF node element"
  set { st0 with pos := nodeStart + 1 }
  let (ts, te) ← scanNameRange
  let (rawAttrs, selfClose) ← scanAttrs
  let (scope, savedCache) ← updateScope parentScope rawAttrs
  let (_, tagKind) ← resolveElemTag scope ts te
  let na ← classifyNodeAttrs scope rawAttrs
  -- Case 1: Anonymous owl:Axiom / owl:Annotation -> raw byte fast skip!
  if (tagKind == .owlAxiom || tagKind == .owlAnnotation) &&
     na.about?.isNone && na.id?.isNone && na.nodeId?.isNone && na.extraProps.isEmpty then
    if selfClose then
      restoreCache savedCache
      return
    let stNow ← get
    if let some pNext := tryFastSkipReificationBlock s len ts te stNow.pos then
      set { stNow with pos := pNext }
      restoreCache savedCache
      return
    -- Fallback to residual triples if nested depth >= 2
    restoreCache savedCache
    modify fun st => { st with pos := nodeStart }
    let _ ← parseNodeToResidual parentScope
    return
  -- Case 2: owl:Ontology header
  if tagKind == .owlOntology then
    streamOntologyHeader scope ts te na selfClose
    restoreCache savedCache
    return
  -- Non-header node
  modify fun st => { st with sawNonHeaderNode := true }
  -- Case 3: Named entity declaration nodes (owl:Class, owl:ObjectProperty, etc.)
  let declKind? : Option EntityKind := match tagKind with
    | .owlClass => some .cls
    | .owlObjectProperty => some .objectProperty
    | .owlDatatypeProperty => some .dataProperty
    | .owlAnnotationProperty => some .annotationProperty
    | .owlNamedIndividual => some .namedIndividual
    | .rdfsDatatype => some .datatype
    | _ => none
  if let some dk := declKind? then
    let subjIRI? : Option IRI ← match na.about?, na.id?, na.nodeId? with
      | some a, none, none => pure (some (resolveIRIFast scope.base a))
      | none, some i, none => pure (some (resolveIRIFast scope.base ("#" ++ i)))
      | _, _, _ => pure none
    if let some subjIRI := subjIRI? then
      let stNow ← get
      if stNow.ontologyHeaderTerm != some (.iri subjIRI) then
        addDecl dk subjIRI
        if !na.extraProps.isEmpty then
          emitPropAttrList scope (.iri subjIRI) na.extraProps
        if !selfClose then
          streamNamedEntityChildren scope ts te dk subjIRI
        restoreCache savedCache
        return
  -- Case 4: Top-level anonymous owl:AllDisjointClasses
  if tagKind == .owlAllDisjointClasses &&
     na.about?.isNone && na.id?.isNone && na.nodeId?.isNone && na.extraProps.isEmpty then
    let ok ← tryStreamAllDisjointClasses scope ts te selfClose
    restoreCache savedCache
    if ok then return
    modify fun st => { st with pos := nodeStart }
    let _ ← parseNodeToResidual parentScope
    return
  -- Case 5: Top-level anonymous owl:Restriction GCI/disjointness
  if tagKind == .owlRestriction &&
     na.about?.isNone && na.id?.isNone && na.nodeId?.isNone && na.extraProps.isEmpty then
    let ok ← tryStreamTopLevelRestriction scope ts te selfClose
    restoreCache savedCache
    if ok then return
    modify fun st => { st with pos := nodeStart }
    let _ ← parseNodeToResidual parentScope
    return
  -- Case 6: Non-anonymous owl:Axiom / owl:Annotation could invalidate earlier direct axioms on same IRI
  if (tagKind == .owlAxiom || tagKind == .owlAnnotation) &&
     (na.about?.isSome || na.id?.isSome) then
    modify fun st => { st with needsFallback := true }
  -- Case 7: General node (rdf:Description, rdf:nodeID blank nodes, SWRL, AllDifferent, etc.)
  restoreCache savedCache
  modify fun st => { st with pos := nodeStart }
  let _ ← parseNodeToResidual parentScope

/-! ### 14. Fast Indexed Residual Triple Mapper (Phase 2) -/

private structure ResState where
  docId : String
  keepAnnotations : Bool
  triples : Array RDFTriple
  consumed : Array Bool
  bySubject : Std.HashMap RDFTerm (Array Nat)
  declSets : DeclSets
  bnodeClassCache : Std.HashMap String ClassExpr := {}
  bnodeDataRangeCache : Std.HashMap String DataRange := {}
  bnodeObjPropCache : Std.HashMap String ObjectProperty := {}
  ontologyHeaderTerm : Option RDFTerm := none
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  imports : Array IRI := #[]
  declarations : Array EntityDecl := #[]
  annotationAxioms : Array AnnotationAxiom := #[]
  axioms : Array Axiom := #[]
  swrlVars : Std.HashSet RDFTerm := {}
  rules : Array SWRL.SWRLRule := #[]

private abbrev ResM (α : Type) := StateT ResState (Except String) α

@[inline] private def rMarkConsumed (idx : Nat) : ResM Unit :=
  modify fun st => { st with consumed := st.consumed.set! idx true }

@[inline] private def rIsConsumed (idx : Nat) : ResM Bool := do
  return (← get).consumed.getD idx true

private def rFindActiveBySP (s : RDFTerm) (p : IRI) : ResM (List (Nat × RDFTerm)) := do
  let st ← get
  let idxs := st.bySubject.getD s #[]
  return idxs.foldr (fun i acc =>
    if !st.consumed.getD i true then
      if h : i < st.triples.size then
        let t := st.triples[i]
        if t.predicate == p then (i, t.object) :: acc else acc
      else acc
    else acc) []

private def rFindActiveByS (s : RDFTerm) : ResM (List (Nat × RDFTriple)) := do
  let st ← get
  let idxs := st.bySubject.getD s #[]
  return idxs.foldr (fun i acc =>
    if !st.consumed.getD i true then
      if h : i < st.triples.size then (i, st.triples[i]) :: acc else acc
    else acc) []

private def rHasType (s : RDFTerm) (ty : IRI) : ResM (Option Nat) := do
  let hits ← rFindActiveBySP s rdfType
  for (i, o) in hits do
    if o == .iri ty then return some i
  return none

@[inline] private def rIsObjProp (st : ResState) (iri : IRI) : Bool :=
  isBuiltInObjProp iri || st.declSets.objProps.contains iri

@[inline] private def rIsDataProp (st : ResState) (iri : IRI) : Bool :=
  isBuiltInDataProp iri || st.declSets.dataProps.contains iri

@[inline] private def rIsAnnotProp (st : ResState) (iri : IRI) : Bool :=
  isBuiltInAnnotProp iri || st.declSets.annotProps.contains iri

@[inline] private def rIsDatatype (st : ResState) (iri : IRI) : Bool :=
  isBuiltInDatatype iri || st.declSets.datatypes.contains iri

@[inline] private def rIsClass (st : ResState) (iri : IRI) : Bool :=
  isBuiltInClass iri || st.declSets.classes.contains iri

private def isKnownMetadataVocab (iri : IRI) : Bool :=
  iri.startsWith "http://purl.org/dc/terms/" ||
  iri.startsWith "http://purl.org/dc/elements/1.1/" ||
  iri.startsWith "http://www.w3.org/2004/02/skos/core#" ||
  iri.startsWith "http://purl.org/vocab/vann/" ||
  iri.startsWith "http://www.geneontology.org/formats/oboInOwl#" ||
  iri.startsWith "http://xmlns.com/foaf/0.1/"

private def rTermToInd (docId : String) : RDFTerm → Except String Individual
  | .iri i => .ok (.named i)
  | .bnode b => .ok (.anonymous docId b)
  | .literal _ _ _ => .error "expected IRI or blank node for individual, got literal"

private def rTermToAnnotSubj (docId : String) : RDFTerm → Except String AnnotationSubject
  | .iri i => .ok (.iri i)
  | .bnode b => .ok (.anonymous docId b)
  | .literal _ _ _ => .error "expected IRI or blank node for annotation subject, got literal"

private def rTermToAnnotVal (docId : String) : RDFTerm → Except String AnnotationValue
  | .iri i => .ok (.iri i)
  | .bnode b => .ok (.anonymous docId b)
  | t@(.literal _ _ _) =>
    match t.toOwlLiteral with
    | some l => .ok (.literal l)
    | none => .error "invalid literal in annotation value"

private def rParseNonNegInt (t : RDFTerm) : Except String Nat :=
  match t with
  | .literal lex _ _ =>
    match parseNonNegIntStr lex with
    | some n => .ok n
    | none => .error s!"expected non-negative integer literal, got '{lex}'"
  | _ => .error "expected non-negative integer literal for cardinality"

private def rConsumeRDFListAux : Nat → RDFTerm → List RDFTerm → List RDFTerm → ResM (List RDFTerm)
  | 0, _, _, _ => throw "rdf:List exceeded graph size"
  | fuel + 1, cur, visited, items => do
    if cur == .iri rdfNil then return items.reverse
    if visited.contains cur then throw "cyclic rdf:List in OWL 2 RDF graph"
    let firsts ← rFindActiveBySP cur rdfFirst
    let rests ← rFindActiveBySP cur rdfRest
    match firsts, rests with
    | [(i1, item)], [(i2, nextNode)] =>
      rMarkConsumed i1; rMarkConsumed i2
      if let some iTy ← rHasType cur (rdfNS ++ "List") then rMarkConsumed iTy
      if let some iTy2 ← rHasType cur swrlAtomList then rMarkConsumed iTy2
      rConsumeRDFListAux fuel nextNode (cur :: visited) (item :: items)
    | _, _ => throw s!"malformed rdf:List cell at {repr cur}"

private def rConsumeRDFList (head : RDFTerm) : ResM (List RDFTerm) := do
  let maxSteps := (← get).triples.size + 1
  rConsumeRDFListAux maxSteps head [] []

private def rConsumeObjProp (term : RDFTerm) : ResM ObjectProperty := do
  match term with
  | .iri iri => return .named iri
  | .bnode bid =>
    let st0 ← get
    if let some cached := st0.bnodeObjPropCache[bid]? then return cached
    let invs ← rFindActiveBySP term owlInverseOf
    match invs with
    | [(i, .iri r)] =>
      rMarkConsumed i
      if let some iTy ← rHasType term owlObjectProperty then rMarkConsumed iTy
      let res := ObjectProperty.inverse r
      modify fun st => { st with bnodeObjPropCache := st.bnodeObjPropCache.insert bid res }
      return res
    | _ => throw s!"malformed anonymous object property expression {repr term}"
  | .literal _ _ _ => throw "expected object property expression, got literal"

private def rParseFacetCell (cell : RDFTerm) : ResM Facet := do
  let props ← rFindActiveByS cell
  match props with
  | [(i, t)] =>
    match t.object.toOwlLiteral with
    | some lit => rMarkConsumed i; return ⟨t.predicate, lit⟩
    | none => throw "expected literal value in owl:withRestrictions facet"
  | _ => throw s!"expected single facet triple on restriction cell {repr cell}"

private def rConsumeDataRange (fuel : Nat) (term : RDFTerm) : ResM DataRange := do
  match fuel with
  | 0 => throw "data range nesting depth exceeded"
  | fuel + 1 =>
    match term with
    | .iri iri => return .datatype iri
    | .literal _ _ _ => throw "expected data range, got literal"
    | .bnode bid =>
      let st0 ← get
      if let some cached := st0.bnodeDataRangeCache[bid]? then return cached
      let cacheRet (dr : DataRange) : ResM DataRange := do
        modify fun st => { st with bnodeDataRangeCache := st.bnodeDataRangeCache.insert bid dr }
        return dr
      if let some iTy ← rHasType term rdfsDatatype then rMarkConsumed iTy
      if let [(i, inner)] := ← rFindActiveBySP term owlDatatypeComplementOf then
        rMarkConsumed i
        return ← cacheRet (.complement (← rConsumeDataRange fuel inner))
      if let [(i, listHead)] := ← rFindActiveBySP term owlIntersectionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let drs ← items.mapM (rConsumeDataRange fuel)
        return ← cacheRet (DataRange.intersect drs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlUnionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let drs ← items.mapM (rConsumeDataRange fuel)
        return ← cacheRet (DataRange.unite drs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlOneOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let lits ← items.mapM fun x =>
          match x.toOwlLiteral with | some l => pure l | none => throw "expected literal in DataOneOf"
        return ← cacheRet (.oneOf lits)
      let onDts ← rFindActiveBySP term owlOnDatatype
      let withRs ← rFindActiveBySP term owlWithRestrictions
      match onDts, withRs with
      | [(i1, .iri dtIRI)], [(i2, listHead)] =>
        rMarkConsumed i1; rMarkConsumed i2
        let cells ← rConsumeRDFList listHead
        let facets ← cells.mapM rParseFacetCell
        return ← cacheRet (.restriction dtIRI facets)
      | _, _ => throw s!"unrecognized blank-node data range {repr term}"

private def rLooksLikeDataRange (term : RDFTerm) : ResM Bool := do
  let st ← get
  match term with
  | .iri iri => return rIsDatatype st iri && !rIsClass st iri
  | .literal _ _ _ => return false
  | .bnode bid =>
    if st.bnodeDataRangeCache.contains bid then return true
    if st.bnodeClassCache.contains bid then return false
    if (← rHasType term rdfsDatatype).isSome then return true
    if !(← rFindActiveBySP term owlDatatypeComplementOf).isEmpty then return true
    if !(← rFindActiveBySP term owlOnDatatype).isEmpty then return true
    if let [(_, listHead)] := ← rFindActiveBySP term owlOneOf then
      if let [(_, .literal _ _ _)] := ← rFindActiveBySP listHead rdfFirst then return true
    return false

private def rConsumeClassExpr (fuel : Nat) (term : RDFTerm) : ResM ClassExpr := do
  match fuel with
  | 0 => throw "class expression nesting depth exceeded"
  | fuel + 1 =>
    match term with
    | .iri iri => return .named iri
    | .literal _ _ _ => throw "expected class expression, got literal"
    | .bnode bid =>
      let st0 ← get
      if let some cached := st0.bnodeClassCache[bid]? then return cached
      let cacheRet (ce : ClassExpr) : ResM ClassExpr := do
        modify fun st => { st with bnodeClassCache := st.bnodeClassCache.insert bid ce }
        return ce
      let docId := st0.docId
      if let some iTy ← rHasType term owlClass then rMarkConsumed iTy
      if let [(iOnProp, propTerm)] := ← rFindActiveBySP term owlOnProperty then
        if let some iRestr ← rHasType term owlRestriction then rMarkConsumed iRestr
        rMarkConsumed iOnProp
        let st ← get
        let isDataProp := match propTerm with | .iri p => rIsDataProp st p | _ => false
        let isObjProp := match propTerm with | .iri p => rIsObjProp st p | .bnode _ => true | _ => false
        if let [(i, filler)] := ← rFindActiveBySP term owlSomeValuesFrom then
          rMarkConsumed i
          let fillerIsData ← rLooksLikeDataRange filler
          if isDataProp || (!isObjProp && fillerIsData) then
            let .iri dp := propTerm | throw "data restriction requires named data property"
            return ← cacheRet (.dataSome dp (← rConsumeDataRange fuel filler))
          else
            return ← cacheRet (.objectSome (← rConsumeObjProp propTerm) (← rConsumeClassExpr fuel filler))
        if let [(i, filler)] := ← rFindActiveBySP term owlAllValuesFrom then
          rMarkConsumed i
          let fillerIsData ← rLooksLikeDataRange filler
          if isDataProp || (!isObjProp && fillerIsData) then
            let .iri dp := propTerm | throw "data restriction requires named data property"
            return ← cacheRet (.dataAll dp (← rConsumeDataRange fuel filler))
          else
            return ← cacheRet (.objectAll (← rConsumeObjProp propTerm) (← rConsumeClassExpr fuel filler))
        if let [(i, val)] := ← rFindActiveBySP term owlHasValue then
          rMarkConsumed i
          match val with
          | .literal _ _ _ =>
            let .iri dp := propTerm | throw "DataHasValue requires named data property"
            match val.toOwlLiteral with
            | some lit => return ← cacheRet (.dataValue dp lit)
            | none => throw "invalid literal in DataHasValue"
          | _ =>
            return ← cacheRet (.objectValue (← rConsumeObjProp propTerm) (← match rTermToInd docId val with | .ok x => pure x | .error e => throw e))
        if let [(i, val)] := ← rFindActiveBySP term owlHasSelf then
          rMarkConsumed i
          match val with
          | .literal "true" _ _ => return ← cacheRet (.objectSelf (← rConsumeObjProp propTerm))
          | _ => throw "owl:hasSelf requires literal \"true\"^^xsd:boolean"
        for (cardPred, mkObj, mkData) in [
          (owlMinQualifiedCardinality, ClassExpr.objectMin, ClassExpr.dataMin),
          (owlMaxQualifiedCardinality, ClassExpr.objectMax, ClassExpr.dataMax),
          (owlQualifiedCardinality, ClassExpr.objectExact, ClassExpr.dataExact)
        ] do
          if let [(iCard, numTerm)] := ← rFindActiveBySP term cardPred then
            rMarkConsumed iCard
            let n ← match rParseNonNegInt numTerm with | .ok k => pure k | .error e => throw e
            if let [(iOnC, cTerm)] := ← rFindActiveBySP term owlOnClass then
              rMarkConsumed iOnC
              return ← cacheRet (mkObj n (← rConsumeObjProp propTerm) (← rConsumeClassExpr fuel cTerm))
            else if let [(iOnD, dTerm)] := ← rFindActiveBySP term owlOnDataRange then
              rMarkConsumed iOnD
              let .iri dp := propTerm | throw "qualified data cardinality requires named data property"
              return ← cacheRet (mkData n dp (← rConsumeDataRange fuel dTerm))
            else throw s!"qualified cardinality {cardPred} missing owl:onClass or owl:onDataRange"
        for (cardPred, mkObj, mkData) in [
          (owlMinCardinality, ClassExpr.objectMin, ClassExpr.dataMin),
          (owlMaxCardinality, ClassExpr.objectMax, ClassExpr.dataMax),
          (owlCardinality, ClassExpr.objectExact, ClassExpr.dataExact)
        ] do
          if let [(iCard, numTerm)] := ← rFindActiveBySP term cardPred then
            rMarkConsumed iCard
            let n ← match rParseNonNegInt numTerm with | .ok k => pure k | .error e => throw e
            if isDataProp then
              let .iri dp := propTerm | throw "data cardinality requires named data property"
              return ← cacheRet (mkData n dp (.datatype literalDatatype))
            else
              return ← cacheRet (mkObj n (← rConsumeObjProp propTerm) (.named thing))
        throw s!"unrecognized owl:Restriction on {repr propTerm}"
      if let [(i, inner)] := ← rFindActiveBySP term owlComplementOf then
        rMarkConsumed i
        return ← cacheRet (.complement (← rConsumeClassExpr fuel inner))
      if let [(i, listHead)] := ← rFindActiveBySP term owlIntersectionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let cs ← items.mapM (rConsumeClassExpr fuel)
        return ← cacheRet (ClassExpr.intersect cs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlUnionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let cs ← items.mapM (rConsumeClassExpr fuel)
        return ← cacheRet (ClassExpr.unite cs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlOneOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let inds ← items.mapM fun x => match rTermToInd docId x with | .ok a => pure a | .error e => throw e
        return ← cacheRet (.oneOf inds)
      throw s!"unrecognized blank-node class expression {repr term}"

private def rAddAxiom (ax : Axiom) : ResM Unit :=
  modify fun st => { st with axioms := st.axioms.push ax }

private def rAddAnnot (a : AnnotationAxiom) : ResM Unit :=
  modify fun st =>
    if st.keepAnnotations then { st with annotationAxioms := st.annotationAxioms.push a }
    else st

private def rAddDecl (kind : EntityKind) (iri : IRI) : ResM Unit :=
  modify fun st =>
    let { docId, keepAnnotations, triples, consumed, bySubject, declSets, bnodeClassCache,
          bnodeDataRangeCache, bnodeObjPropCache, ontologyHeaderTerm, ontologyIRI, versionIRI,
          imports, declarations, annotationAxioms, axioms, swrlVars, rules } := st
    let (declSets, declarations) := declSets.insertDecl kind iri declarations
    { docId, keepAnnotations, triples, consumed, bySubject, declSets, bnodeClassCache,
      bnodeDataRangeCache, bnodeObjPropCache, ontologyHeaderTerm, ontologyIRI, versionIRI,
      imports, declarations, annotationAxioms, axioms, swrlVars, rules }

private def rDecodeSWRLIArg (term : RDFTerm) : ResM SWRL.IArg := do
  let st ← get
  if st.swrlVars.contains term then
    match term with
    | .iri u => return .var u
    | .bnode b => return .var s!"urn:swrl:bnode:{st.docId}:{b}"
    | .literal _ _ _ => throw "SWRL variable cannot be a literal"
  else
    match term with
    | .iri u => if u.startsWith "urn:swrl" then return .var u else return .ind (.named u)
    | .bnode b => return .ind (.anonymous st.docId b)
    | .literal _ _ _ => throw "expected individual or SWRL variable, got literal"

private def rDecodeSWRLDArg (term : RDFTerm) : ResM SWRL.DArg := do
  let st ← get
  if st.swrlVars.contains term then
    match term with
    | .iri u => return .var u
    | .bnode b => return .var s!"urn:swrl:bnode:{st.docId}:{b}"
    | .literal _ _ _ => throw "SWRL variable cannot be a literal"
  else
    match term with
    | .iri u => return .var u
    | .bnode b => return .var s!"urn:swrl:bnode:{st.docId}:{b}"
    | .literal _ _ _ =>
      match term.toOwlLiteral with
      | some l => return .lit l
      | none => throw "invalid literal in SWRL data argument"

private def rConsumeSWRLAtom (fuel : Nat) (atomNode : RDFTerm) : ResM SWRL.SWRLAtom := do
  if let some iTy ← rHasType atomNode swrlClassAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlClassPredicate, ← rFindActiveBySP atomNode swrlArgument1 with
    | [(i1, clsTerm)], [(i2, a1Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .classAtom (← rConsumeClassExpr fuel clsTerm) (← rDecodeSWRLIArg a1Term)
    | _, _ => throw "malformed swrl:ClassAtom (requires swrl:classPredicate and swrl:argument1)"
  else if let some iTy ← rHasType atomNode swrlDataRangeAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlDataRange, ← rFindActiveBySP atomNode swrlArgument1 with
    | [(i1, drTerm)], [(i2, a1Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .dataRangeAtom (← rConsumeDataRange fuel drTerm) (← rDecodeSWRLDArg a1Term)
    | _, _ => throw "malformed swrl:DataRangeAtom (requires swrl:dataRange and swrl:argument1)"
  else if let some iTy ← rHasType atomNode swrlIndividualPropertyAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlPropertyPredicate, ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, pTerm)], [(i2, a1Term)], [(i3, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
      return .objectPropertyAtom (← rConsumeObjProp pTerm) (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLIArg a2Term)
    | _, _, _ => throw "malformed swrl:IndividualPropertyAtom"
  else if let some iTy ← rHasType atomNode swrlDatavaluedPropertyAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlPropertyPredicate, ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, .iri pIRI)], [(i2, a1Term)], [(i3, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
      return .dataPropertyAtom pIRI (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLDArg a2Term)
    | _, _, _ => throw "malformed swrl:DatavaluedPropertyAtom"
  else if let some iTy ← rHasType atomNode swrlSameIndividualAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, a1Term)], [(i2, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .sameIndividualAtom (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLIArg a2Term)
    | _, _ => throw "malformed swrl:SameIndividualAtom"
  else if let some iTy ← rHasType atomNode swrlDifferentIndividualsAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, a1Term)], [(i2, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .differentIndividualsAtom (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLIArg a2Term)
    | _, _ => throw "malformed swrl:DifferentIndividualsAtom"
  else if let some iTy ← rHasType atomNode swrlBuiltinAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlBuiltin, ← rFindActiveBySP atomNode swrlArguments with
    | [(i1, .iri bIRI)], [(i2, listHead)] =>
      rMarkConsumed i1; rMarkConsumed i2
      let items ← rConsumeRDFList listHead
      return .builtinAtom bIRI (← items.mapM rDecodeSWRLDArg)
    | _, _ => throw "malformed swrl:BuiltinAtom"
  else throw s!"unrecognized SWRL atom node {repr atomNode}"

private def isStructuralBNodeType (o : RDFTerm) : Bool :=
  o == .iri owlClass || o == .iri owlRestriction || o == .iri rdfsDatatype ||
  o == .iri owlObjectProperty || o == .iri owlDatatypeProperty || o == .iri (rdfNS ++ "List")

private def buildSubjectIndexFast (triples : Array RDFTriple) : Std.HashMap RDFTerm (Array Nat) := Id.run do
  let mut m : Std.HashMap RDFTerm (Array Nat) := Std.HashMap.emptyWithCapacity (triples.size / 2 + 1)
  for h : i in [0:triples.size] do
    let s := triples[i].subject
    m := m.alter s fun
      | some arr => some (arr.push i)
      | none => some #[i]
  return m

private def runResidualMapper (st0 : ResState) (strictUnconsumed : Bool) : Except String ResState := do
  let n := st0.triples.size
  let fuel := n + 32
  let action : ResM Unit := do
    -- Pass 1: Reification wrappers & any residual owl:Ontology headers
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType && (t.object == .iri owlAxiom || t.object == .iri owlAnnotation) then
        rMarkConsumed i
        for (j, _) in ← rFindActiveByS t.subject do rMarkConsumed j
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType && t.object == .iri owlOntology then
        let st ← get
        if st.ontologyHeaderTerm.isSome && st.ontologyHeaderTerm != some t.subject then
          throw "multiple owl:Ontology headers in a single RDF graph"
        rMarkConsumed i
        modify fun s => { s with
          ontologyHeaderTerm := some t.subject
          ontologyIRI := match t.subject with | .iri u => some u | _ => s.ontologyIRI
        }
        for (j, obj) in ← rFindActiveBySP t.subject owlVersionIRI do
          let .iri vIRI := obj | throw "owl:versionIRI must be an IRI"
          rMarkConsumed j
          modify fun s => { s with versionIRI := some vIRI }
        for (j, obj) in ← rFindActiveBySP t.subject owlImports do
          let .iri impIRI := obj | throw "owl:imports must be an IRI"
          rMarkConsumed j
          modify fun s => { s with imports := s.imports.push impIRI }
    -- Pass 2: Residual explicit declarations & SWRL vars & header annotations
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType then
        if t.object == .iri swrlVariable then
          rMarkConsumed i
          modify fun s => { s with swrlVars := s.swrlVars.insert t.subject }
        else if let .iri iri := t.subject then
          if t.object == .iri owlClass then rMarkConsumed i; rAddDecl .cls iri
          else if t.object == .iri rdfsDatatype then rMarkConsumed i; rAddDecl .datatype iri
          else if t.object == .iri owlObjectProperty then rMarkConsumed i; rAddDecl .objectProperty iri
          else if t.object == .iri owlDatatypeProperty then rMarkConsumed i; rAddDecl .dataProperty iri
          else if t.object == .iri owlAnnotationProperty then rMarkConsumed i; rAddDecl .annotationProperty iri
          else if t.object == .iri owlNamedIndividual then rMarkConsumed i; rAddDecl .namedIndividual iri
    if let some hdrTerm := (← get).ontologyHeaderTerm then
      for (i, t) in ← rFindActiveByS hdrTerm do
        if t.predicate != rdfType then rMarkConsumed i
    -- Pass 2.5: SWRL rules
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate != rdfType || t.object != .iri swrlImp then continue
      rMarkConsumed i
      let impNode := t.subject
      match ← rFindActiveBySP impNode swrlBody, ← rFindActiveBySP impNode swrlHead with
      | [(ib, bodyHead)], [(ih, headHead)] =>
        rMarkConsumed ib; rMarkConsumed ih
        let st ← get
        for (ia, ta) in ← rFindActiveByS impNode do
          if rIsAnnotProp st ta.predicate || ta.predicate.startsWith swrlaNS ||
              isKnownMetadataVocab ta.predicate then
            rMarkConsumed ia
        let bodyTerms ← rConsumeRDFList bodyHead
        let headTerms ← rConsumeRDFList headHead
        let bodyAtoms ← bodyTerms.mapM (rConsumeSWRLAtom fuel)
        let headAtoms ← headTerms.mapM (rConsumeSWRLAtom fuel)
        modify fun s => { s with rules := s.rules.push { body := bodyAtoms, head := headAtoms } }
      | _, _ => throw "malformed swrl:Imp (requires swrl:body and swrl:head)"
    -- Pass 3: Compound blank-node axioms
    let docId := (← get).docId
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate != rdfType then continue
      if t.object == .iri owlAllDisjointClasses then
        rMarkConsumed i
        match ← rFindActiveBySP t.subject owlMembers with
        | [(im, head)] =>
          rMarkConsumed im
          let items ← rConsumeRDFList head
          rAddAxiom (.disjointClasses (← items.mapM (rConsumeClassExpr fuel)))
        | _ => throw "owl:AllDisjointClasses missing owl:members list"
      else if t.object == .iri owlAllDisjointProperties then
        rMarkConsumed i
        match ← rFindActiveBySP t.subject owlMembers with
        | [(im, head)] =>
          rMarkConsumed im
          let items ← rConsumeRDFList head
          let st ← get
          let isData := items.any fun x => match x with | .iri p => rIsDataProp st p | _ => false
          if isData then
            let ds ← items.mapM fun x => match x with | .iri p => pure p | _ => throw "expected data property IRI in AllDisjointProperties"
            rAddAxiom (.disjointDataProperties ds)
          else
            rAddAxiom (.disjointObjectProperties (← items.mapM rConsumeObjProp))
        | _ => throw "owl:AllDisjointProperties missing owl:members list"
      else if t.object == .iri owlAllDifferent then
        rMarkConsumed i
        let (im, head) ← match ← rFindActiveBySP t.subject owlMembers, ← rFindActiveBySP t.subject owlDistinctMembers with
          | [(im, h)], [] => pure (im, h)
          | [], [(im, h)] => pure (im, h)
          | _, _ => throw "owl:AllDifferent requires owl:members or owl:distinctMembers list"
        rMarkConsumed im
        let items ← rConsumeRDFList head
        let inds ← items.mapM fun x => match rTermToInd docId x with | .ok a => pure a | .error e => throw e
        rAddAxiom (.differentIndividuals inds)
      else if t.object == .iri owlNegativePropertyAssertion then
        rMarkConsumed i
        match ← rFindActiveBySP t.subject owlSourceIndividual,
              ← rFindActiveBySP t.subject owlAssertionProperty,
              ← rFindActiveBySP t.subject owlTargetIndividual,
              ← rFindActiveBySP t.subject owlTargetValue with
        | [(i1, sTerm)], [(i2, pTerm)], [(i3, oTerm)], [] =>
          rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
          let sInd ← match rTermToInd docId sTerm with | .ok a => pure a | .error e => throw e
          let oInd ← match rTermToInd docId oTerm with | .ok a => pure a | .error e => throw e
          rAddAxiom (.negativeObjectAssertion (← rConsumeObjProp pTerm) sInd oInd)
        | [(i1, sTerm)], [(i2, .iri dp)], [], [(i3, vTerm)] =>
          rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
          let sInd ← match rTermToInd docId sTerm with | .ok a => pure a | .error e => throw e
          let lit ← match vTerm.toOwlLiteral with | some l => pure l | none => throw "expected literal in owl:targetValue"
          rAddAxiom (.negativeDataAssertion dp sInd lit)
        | _, _, _, _ => throw "malformed owl:NegativePropertyAssertion"
    -- Pass 4: Single-triple TBox/RBox axioms
    let keepAnn := (← get).keepAnnotations
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType then
        if t.object == .iri owlFunctionalProperty then
          rMarkConsumed i
          match t.subject with
          | .iri p =>
            if rIsDataProp (← get) p then rAddAxiom (.functionalDataProperty p)
            else rAddAxiom (.functionalObjectProperty (.named p))
          | _ => rAddAxiom (.functionalObjectProperty (← rConsumeObjProp t.subject))
          continue
        else if t.object == .iri owlInverseFunctionalProperty then
          rMarkConsumed i; rAddAxiom (.inverseFunctionalObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlReflexiveProperty then
          rMarkConsumed i; rAddAxiom (.reflexiveObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlIrreflexiveProperty then
          rMarkConsumed i; rAddAxiom (.irreflexiveObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlSymmetricProperty then
          rMarkConsumed i; rAddAxiom (.symmetricObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlAsymmetricProperty then
          rMarkConsumed i; rAddAxiom (.asymmetricObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlTransitiveProperty then
          rMarkConsumed i; rAddAxiom (.transitiveObjectProperty (← rConsumeObjProp t.subject)); continue
      if t.predicate == rdfsSubClassOf then
        rMarkConsumed i
        rAddAxiom (.subClassOf (← rConsumeClassExpr fuel t.subject) (← rConsumeClassExpr fuel t.object))
      else if t.predicate == owlEquivalentClass then
        rMarkConsumed i
        match t.subject with
        | .iri dtIRI =>
          if rIsDatatype (← get) dtIRI && !rIsClass (← get) dtIRI then
            rAddAxiom (.datatypeDefinition dtIRI (← rConsumeDataRange fuel t.object))
          else
            rAddAxiom (.equivalentClasses [.named dtIRI, ← rConsumeClassExpr fuel t.object])
        | _ =>
          rAddAxiom (.equivalentClasses [← rConsumeClassExpr fuel t.subject, ← rConsumeClassExpr fuel t.object])
      else if t.predicate == owlDisjointWith then
        rMarkConsumed i
        rAddAxiom (.disjointClasses [← rConsumeClassExpr fuel t.subject, ← rConsumeClassExpr fuel t.object])
      else if t.predicate == owlDisjointUnionOf then
        let .iri hIRI := t.subject | throw "owl:disjointUnionOf subject must be a named class IRI"
        rMarkConsumed i
        let items ← rConsumeRDFList t.object
        rAddAxiom (.disjointUnion hIRI (← items.mapM (rConsumeClassExpr fuel)))
      else if t.predicate == owlPropertyChainAxiom then
        rMarkConsumed i
        let sup ← rConsumeObjProp t.subject
        let items ← rConsumeRDFList t.object
        rAddAxiom (.subObjectPropertyChain (← items.mapM rConsumeObjProp) sup)
      else if t.predicate == rdfsSubPropertyOf then
        rMarkConsumed i
        match t.subject, t.object with
        | .iri p, .iri q =>
          if rIsAnnotProp (← get) p || rIsAnnotProp (← get) q then rAddAnnot (.subProperty p q)
          else if rIsDataProp (← get) p || rIsDataProp (← get) q then rAddAxiom (.subDataProperty p q)
          else rAddAxiom (.subObjectProperty (.named p) (.named q))
        | _, _ => rAddAxiom (.subObjectProperty (← rConsumeObjProp t.subject) (← rConsumeObjProp t.object))
      else if t.predicate == owlEquivalentProperty then
        rMarkConsumed i
        match t.subject, t.object with
        | .iri p, .iri q =>
          if rIsDataProp (← get) p || rIsDataProp (← get) q then rAddAxiom (.equivalentDataProperties [p, q])
          else rAddAxiom (.equivalentObjectProperties [.named p, .named q])
        | _, _ => rAddAxiom (.equivalentObjectProperties [← rConsumeObjProp t.subject, ← rConsumeObjProp t.object])
      else if t.predicate == owlPropertyDisjointWith then
        rMarkConsumed i
        match t.subject, t.object with
        | .iri p, .iri q =>
          if rIsDataProp (← get) p || rIsDataProp (← get) q then rAddAxiom (.disjointDataProperties [p, q])
          else rAddAxiom (.disjointObjectProperties [.named p, .named q])
        | _, _ => rAddAxiom (.disjointObjectProperties [← rConsumeObjProp t.subject, ← rConsumeObjProp t.object])
      else if t.predicate == owlInverseOf then
        if let .iri r := t.subject then
          rMarkConsumed i
          rAddAxiom (.inverseObjectProperties (.named r) (← rConsumeObjProp t.object))
      else if t.predicate == rdfsDomain then
        rMarkConsumed i
        match t.subject with
        | .iri p =>
          if rIsAnnotProp (← get) p then
            let .iri dom := t.object | throw "AnnotationPropertyDomain requires an IRI"
            rAddAnnot (.domain p dom)
          else if rIsDataProp (← get) p then
            rAddAxiom (.dataPropertyDomain p (← rConsumeClassExpr fuel t.object))
          else
            rAddAxiom (.objectPropertyDomain (.named p) (← rConsumeClassExpr fuel t.object))
        | _ => rAddAxiom (.objectPropertyDomain (← rConsumeObjProp t.subject) (← rConsumeClassExpr fuel t.object))
      else if t.predicate == rdfsRange then
        rMarkConsumed i
        match t.subject with
        | .iri p =>
          if rIsAnnotProp (← get) p then
            let .iri rng := t.object | throw "AnnotationPropertyRange requires an IRI"
            rAddAnnot (.range p rng)
          else if rIsDataProp (← get) p then
            rAddAxiom (.dataPropertyRange p (← rConsumeDataRange fuel t.object))
          else
            let objIsData ← rLooksLikeDataRange t.object
            if !rIsObjProp (← get) p && objIsData then
              rAddAxiom (.dataPropertyRange p (← rConsumeDataRange fuel t.object))
            else
              rAddAxiom (.objectPropertyRange (.named p) (← rConsumeClassExpr fuel t.object))
        | _ => rAddAxiom (.objectPropertyRange (← rConsumeObjProp t.subject) (← rConsumeClassExpr fuel t.object))
      else if t.predicate == owlHasKey then
        rMarkConsumed i
        let dom ← rConsumeClassExpr fuel t.subject
        let items ← rConsumeRDFList t.object
        let mut os : List ObjectProperty := []
        let mut ds : List IRI := []
        for item in items do
          match item with
          | .iri p => if rIsDataProp (← get) p then ds := p :: ds else os := .named p :: os
          | _ => os := (← rConsumeObjProp item) :: os
        rAddAxiom (.hasKey dom os.reverse ds.reverse)
    -- Pass 5: ABox & Annotation assertions
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == owlSameAs then
        rMarkConsumed i
        let a ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        let b ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
        rAddAxiom (.sameIndividuals [a, b])
      else if t.predicate == owlDifferentFrom then
        rMarkConsumed i
        let a ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        let b ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
        rAddAxiom (.differentIndividuals [a, b])
      else if t.predicate == rdfType then
        match t.subject with
        | .bnode _ => if isStructuralBNodeType t.object then continue
        | _ => pure ()
        rMarkConsumed i
        let ind ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        rAddAxiom (.classAssertion (← rConsumeClassExpr fuel t.object) ind)
      else if rIsAnnotProp (← get) t.predicate then
        rMarkConsumed i
        if keepAnn then
          let subj ← match rTermToAnnotSubj docId t.subject with | .ok x => pure x | .error e => throw e
          let val ← match rTermToAnnotVal docId t.object with | .ok x => pure x | .error e => throw e
          rAddAnnot (.assertion t.predicate subj val)
      else if rIsDataProp (← get) t.predicate then
        rMarkConsumed i
        let ind ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        match t.object with
        | .literal _ _ _ =>
          let lit ← match t.object.toOwlLiteral with
            | some l => pure l
            | none => throw s!"data property assertion '{t.predicate}' requires literal object"
          rAddAxiom (.dataAssertion t.predicate ind lit)
        | _ =>
          -- A declared data property used with an IRI/blank-node value (e.g. `qudt:dbpediaMatch`) is
          -- read as an object property assertion on the same IRI (sound punning: separate maps).
          let oInd ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
          rAddAxiom (.objectAssertion (.named t.predicate) ind oInd)
      else if rIsObjProp (← get) t.predicate then
        rMarkConsumed i
        let sInd ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        match t.object with
        | .literal _ _ _ =>
          -- Lax mode: a declared object property used with a literal value (e.g. `qudt:value`)
          -- is read as a data property assertion on the same IRI, as the OWL API does. Object
          -- and data property names are interpreted by separate maps, so this punning is sound.
          if strictUnconsumed then
            throw s!"object property '{t.predicate}' used with a literal object"
          let lit ← match t.object.toOwlLiteral with | some l => pure l | none => throw "invalid literal"
          rAddAxiom (.dataAssertion t.predicate sInd lit)
        | _ =>
          let oInd ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
          rAddAxiom (.objectAssertion (.named t.predicate) sInd oInd)
      else if isKnownMetadataVocab t.predicate then
        rMarkConsumed i
        if keepAnn then
          let subj ← match rTermToAnnotSubj docId t.subject with | .ok x => pure x | .error e => throw e
          let val ← match rTermToAnnotVal docId t.object with | .ok x => pure x | .error e => throw e
          rAddAnnot (.assertion t.predicate subj val)
      else if !WellFormed.isReservedPrefix t.predicate then
        rMarkConsumed i
        let sInd ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        match t.object with
        | .literal _ _ _ =>
          let lit ← match t.object.toOwlLiteral with | some l => pure l | none => throw "invalid literal"
          rAddAxiom (.dataAssertion t.predicate sInd lit)
        | _ =>
          let oInd ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
          rAddAxiom (.objectAssertion (.named t.predicate) sInd oInd)
    if strictUnconsumed then
      let st ← get
      for i in [0:n] do
        if !st.consumed.getD i true then
          let t := st.triples[i]!
          throw s!"unconsumed RDF triple in OWL 2 DL mapping: ({repr t.subject}, {t.predicate}, {repr t.object})"
  let ((), stFinal) ← action.run st0
  return stFinal

/-! ### 15. Public Streaming Entry Points & Import-Closure Resolver -/

private structure StreamedRDFDoc where
  docId : String
  rawInput : String
  keepAnnotations : Bool
  prefixes : PrefixMap
  ontologyHeaderTerm : Option RDFTerm
  ontologyIRI : Option IRI
  versionIRI : Option IRI
  imports : List IRI
  declarations : Array EntityDecl
  declSets : DeclSets
  usedAsObjProp : Std.HashSet IRI
  directAxioms : Array Axiom
  directAnnots : Array AnnotationAxiom
  residualTriples : Array RDFTriple
  needsFallback : Bool

private def streamRDFXMLDoc (docId : String) (input : String) (keepAnnotations : Bool) :
    Except String StreamedRDFDoc := do
  let len := input.utf8ByteSize
  let startPos :=
    if len >= 3 && byteAt input 0 == 0xEF && byteAt input 1 == 0xBB && byteAt input 2 == 0xBF then 3
    else 0
  let initSt : StreamState := {
    src := input
    len := len
    pos := startPos
    docId := docId
    keepAnnotations := keepAnnotations
  }
  let action : StreamM Unit := do
    skipProlog
    let st1 ← get
    let rootStart := st1.pos
    if rootStart >= len || byteAt input rootStart != 0x3C then
      throw "RDF/XML root must be an XML element"
    set { st1 with pos := rootStart + 1 }
    let (ts, te) ← scanNameRange
    let (rawAttrs, selfClose) ← scanAttrs
    let (rootScope, _) ← updateScope defaultNsScope rawAttrs
    let (_, rootKind) ← resolveElemTag rootScope ts te
    if rootKind == .rdfRDF then
      if !selfClose then
        while true do
          if ← skipToNextTagOrClose ts te then break
          streamTopLevelNode rootScope
    else
      -- Single non-rdf:RDF root element
      modify fun s => { s with pos := rootStart, elemCache := {} }
      streamTopLevelNode defaultNsScope
    skipProlog
  let ((), st) ← action.run initSt
  -- Also scan residualTriples for any header/decl info needed for Phase 1 AllDecl(G)
  let { prefixes, ontologyHeaderTerm, ontologyIRI, versionIRI, imports, declarations,
        declSets, usedAsObjProp, directAxioms, directAnnots, residualTriples, needsFallback, .. } := st
  let mut hdrTerm := ontologyHeaderTerm
  let mut ontIRI := ontologyIRI
  let mut verIRI := versionIRI
  let mut imps := imports
  let mut decls := declarations
  let mut ds := declSets
  if !residualTriples.isEmpty then
    for t in residualTriples do
      if t.predicate == rdfType then
        if t.object == .iri owlOntology then
          hdrTerm := some t.subject
          if let .iri i := t.subject then ontIRI := some i
        else if let .iri i := t.subject then
          let dk? : Option EntityKind :=
            if t.object == .iri owlClass then some .cls
            else if t.object == .iri rdfsDatatype then some .datatype
            else if t.object == .iri owlObjectProperty then some .objectProperty
            else if t.object == .iri owlDatatypeProperty then some .dataProperty
            else if t.object == .iri owlAnnotationProperty then some .annotationProperty
            else if t.object == .iri owlNamedIndividual then some .namedIndividual
            else none
          if let some dk := dk? then
            let (ds', decls') := ds.insertDecl dk i decls
            ds := ds'
            decls := decls'
    if let some ht := hdrTerm then
      for t in residualTriples do
        if t.subject == ht then
          if t.predicate == owlVersionIRI then
            if let .iri v := t.object then verIRI := some v
          else if t.predicate == owlImports then
            if let .iri imp := t.object then imps := imps.push imp
  return {
    docId := docId
    rawInput := input
    keepAnnotations := keepAnnotations
    prefixes := prefixes.toList ++ [
      ("owl", owlNS), ("rdf", rdfNS), ("rdfs", rdfsNS), ("xsd", xsdNS)
    ]
    ontologyHeaderTerm := hdrTerm
    ontologyIRI := ontIRI
    versionIRI := verIRI
    imports := imps.toList
    declarations := decls
    declSets := ds
    usedAsObjProp := usedAsObjProp
    directAxioms := directAxioms
    directAnnots := directAnnots
    residualTriples := residualTriples
    needsFallback := needsFallback
  }

private def finalizeStreamedDoc (doc : StreamedRDFDoc) (strictRDF : Bool)
    (closureDecls : List EntityDecl) : Except String ParsedDocument := do
  -- Check if any imported DataProperty collides with an ObjectProperty used directly
  let mut needFb := doc.needsFallback
  if !needFb && !doc.usedAsObjProp.isEmpty then
    for d in closureDecls do
      if d.kind == .dataProperty && doc.usedAsObjProp.contains d.iri then
        needFb := true; break
  if needFb then
    let g ← XML.parseRDFXML doc.rawInput
    return ← mapRDFGraph doc.docId g strictRDF closureDecls
  if doc.residualTriples.isEmpty then
    return {
      prefixes := doc.prefixes
      ontologyIRI := doc.ontologyIRI
      versionIRI := doc.versionIRI
      imports := doc.imports
      declarations := doc.declarations.toList
      annotationAxioms := doc.directAnnots.toList
      ontology := doc.directAxioms.toList
      rules := []
    }
  -- Seed DeclSets with closureDecls (without adding imported decls to this doc's declarations list)
  let mut ds := doc.declSets
  for d in closureDecls do
    ds := match d.kind with
      | .cls => { ds with classes := ds.classes.insert d.iri }
      | .datatype => { ds with datatypes := ds.datatypes.insert d.iri }
      | .objectProperty => { ds with objProps := ds.objProps.insert d.iri }
      | .dataProperty => { ds with dataProps := ds.dataProps.insert d.iri }
      | .annotationProperty => { ds with annotProps := ds.annotProps.insert d.iri }
      | .namedIndividual => { ds with namedInds := ds.namedInds.insert d.iri }
  let resInit : ResState := {
    docId := doc.docId
    keepAnnotations := doc.keepAnnotations
    triples := doc.residualTriples
    consumed := Array.replicate doc.residualTriples.size false
    bySubject := buildSubjectIndexFast doc.residualTriples
    declSets := ds
    ontologyHeaderTerm := doc.ontologyHeaderTerm
    ontologyIRI := doc.ontologyIRI
    versionIRI := doc.versionIRI
    imports := doc.imports.toArray
    declarations := doc.declarations
    annotationAxioms := doc.directAnnots
    axioms := doc.directAxioms
  }
  let res ← runResidualMapper resInit strictRDF
  return {
    prefixes := doc.prefixes
    ontologyIRI := res.ontologyIRI
    versionIRI := res.versionIRI
    imports := res.imports.toList
    declarations := res.declarations.toList
    annotationAxioms := res.annotationAxioms.toList
    ontology := res.axioms.toList
    rules := res.rules.toList
  }

/-- Stream-parse a single W3C RDF/XML document directly to `ParsedDocument`. -/
def parseRDFXMLStreaming (docId : String) (input : String)
    (strictRDF : Bool := true) (keepAnnotations : Bool := true)
    (importedDecls : List EntityDecl := []) : Except String ParsedDocument := do
  let streamed ← streamRDFXMLDoc docId input keepAnnotations
  finalizeStreamedDoc streamed strictRDF importedDecls

/-- Auto-detect and fast-parse a single OWL 2 document (FSS, RDF/XML, or Turtle). -/
def parseDocumentAutoFastWithId (docId : String) (input : String)
    (strictRDF : Bool := true) (keepAnnotations : Bool := true) :
    Except String ParsedDocument := do
  match detectSyntaxFast input with
  | .fss => parseDocumentWithId docId input
  | .rdfxml => parseRDFXMLStreaming docId input strictRDF keepAnnotations
  | .turtle =>
    let g ← Turtle.parseTurtle input
    mapRDFGraph docId g strictRDF

def parseDocumentAutoFast (input : String) (strictRDF : Bool := true)
    (keepAnnotations : Bool := true) : Except String ParsedDocument :=
  parseDocumentAutoFastWithId "doc:0" input strictRDF keepAnnotations

private inductive FastRawDoc where
  | fss (doc : ParsedDocument)
  | rdfxml (doc : StreamedRDFDoc)
  | turtle (docId : String) (g : RDFGraph)
      (ontologyIRI : Option IRI) (versionIRI : Option IRI)
      (imports : List IRI) (decls : List EntityDecl)

private def scanTurtleHeaderAndDecls (g : RDFGraph) :
    Option IRI × Option IRI × List IRI × List EntityDecl := Id.run do
  let mut hdrTerm : Option RDFTerm := none
  let mut ontIRI : Option IRI := none
  let mut verIRI : Option IRI := none
  let mut imps : List IRI := []
  let mut decls : List EntityDecl := []
  for t in g.triples do
    if t.predicate == rdfType then
      if t.object == .iri owlOntology then
        hdrTerm := some t.subject
        if let .iri i := t.subject then ontIRI := some i
      else if let .iri i := t.subject then
        if t.object == .iri owlClass then decls := ⟨.cls, i⟩ :: decls
        else if t.object == .iri rdfsDatatype then decls := ⟨.datatype, i⟩ :: decls
        else if t.object == .iri owlObjectProperty then decls := ⟨.objectProperty, i⟩ :: decls
        else if t.object == .iri owlDatatypeProperty then decls := ⟨.dataProperty, i⟩ :: decls
        else if t.object == .iri owlAnnotationProperty then decls := ⟨.annotationProperty, i⟩ :: decls
        else if t.object == .iri owlNamedIndividual then decls := ⟨.namedIndividual, i⟩ :: decls
  if let some ht := hdrTerm then
    for t in g.triples do
      if t.subject == ht then
        if t.predicate == owlVersionIRI then
          if let .iri v := t.object then verIRI := some v
        else if t.predicate == owlImports then
          if let .iri imp := t.object then imps := imp :: imps
  return (ontIRI, verIRI, imps.reverse, decls.reverse)

private def parseFastRawWithId (docId : String) (input : String) (keepAnnotations : Bool) :
    Except String FastRawDoc := do
  match detectSyntaxFast input with
  | .fss => return .fss (← parseDocumentWithId docId input)
  | .rdfxml => return .rdfxml (← streamRDFXMLDoc docId input keepAnnotations)
  | .turtle =>
    let g ← Turtle.parseTurtle input
    let (oi, vi, imps, ds) := scanTurtleHeaderAndDecls g
    return .turtle docId g oi vi imps ds

private def FastRawDoc.ontologyIRI : FastRawDoc → Option IRI
  | .fss d => d.ontologyIRI
  | .rdfxml d => d.ontologyIRI
  | .turtle _ _ oi _ _ _ => oi

private def FastRawDoc.versionIRI : FastRawDoc → Option IRI
  | .fss d => d.versionIRI
  | .rdfxml d => d.versionIRI
  | .turtle _ _ _ vi _ _ => vi

private def FastRawDoc.imports : FastRawDoc → List IRI
  | .fss d => d.imports
  | .rdfxml d => d.imports
  | .turtle _ _ _ _ imps _ => imps

private def FastRawDoc.decls : FastRawDoc → List EntityDecl
  | .fss d => d.declarations
  | .rdfxml d => d.declarations.toList
  | .turtle _ _ _ _ _ ds => ds

private def FastRawDoc.finalize (strictRDF : Bool) (closureDecls : List EntityDecl) :
    FastRawDoc → Except String ParsedDocument
  | .fss d => .ok d
  | .rdfxml d => finalizeStreamedDoc d strictRDF closureDecls
  | .turtle docId g _ _ _ _ => mapRDFGraph docId g strictRDF closureDecls

/-- Streaming drop-in replacement for `OWLMapping.resolveImportClosureAuto`,
    preserving exact W3C §3.1.2 Table 5 `AllDecl(G)` multi-document declaration
    sharing and `strictRDF` validation while avoiding `XMLNode` / `RDFGraph`
    materialization for RDF/XML inputs. Set `keepAnnotations := false` when the
    caller does not inspect `annotationAxioms` (e.g. non-strict classification /
    saturation / query). -/
def resolveImportClosureAutoFast (rootText : String) (library : List (IRI × String))
    (strictRDF : Bool := true) (keepAnnotations : Bool := strictRDF) :
    Except String ResolvedOFNClosure := do
  let keepAnn := keepAnnotations || strictRDF
  let rootRaw ← parseFastRawWithId "doc:0" rootText keepAnn
  -- Fast path: single-document closure with no imports (avoids building closureDecls copy!)
  if rootRaw.imports.isEmpty then
    let doc ← rootRaw.finalize strictRDF []
    return {
      prefixes := doc.prefixes
      declarations := doc.declarations
      annotationAxioms := doc.annotationAxioms
      ontology := doc.ontology
      ontologyIRI := doc.ontologyIRI
      versionIRI := doc.versionIRI
      rules := doc.rules
    }
  let mut parsedLib : List (IRI × FastRawDoc) := []
  let mut idx := 1
  for (key, text) in library do
    let raw ← parseFastRawWithId s!"doc:{idx}" text keepAnn
    parsedLib := (key, raw) :: parsedLib
    idx := idx + 1
  parsedLib := parsedLib.reverse
  let findRaw (target : IRI) : Option FastRawDoc :=
    match parsedLib.find? (fun (k, _) => k == target) with
    | some (_, d) => some d
    | none =>
      match parsedLib.find? (fun (_, d) => d.versionIRI == some target) with
      | some (_, d) => some d
      | none =>
        match parsedLib.find? (fun (_, d) => d.ontologyIRI == some target) with
        | some (_, d) => some d
        | none => none
  let mut visited : List IRI := []
  if let some iri := rootRaw.ontologyIRI then visited := iri :: visited
  if let some iri := rootRaw.versionIRI then visited := iri :: visited
  let mut queue : List IRI := rootRaw.imports
  let mut reachable : List FastRawDoc := [rootRaw]
  let mut closureDecls : List EntityDecl := rootRaw.decls
  let mut fuel := (parsedLib.length + 1) * (parsedLib.length + 2) + 64
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match queue with
    | [] => break
    | imp :: rest =>
      queue := rest
      if visited.contains imp then continue
      match findRaw imp with
      | none => throw s!"missing imported ontology: {imp}"
      | some raw =>
        visited := imp :: visited
        if let some iri := raw.ontologyIRI then visited := iri :: visited
        if let some iri := raw.versionIRI then visited := iri :: visited
        reachable := raw :: reachable
        closureDecls := closureDecls ++ raw.decls
        queue := queue ++ raw.imports
  let reachableOrd := reachable.reverse
  let mut rootDoc? : Option ParsedDocument := none
  let mut allDecls : Array EntityDecl := #[]
  let mut allAnnots : Array AnnotationAxiom := #[]
  let mut allAxioms : Array Axiom := #[]
  let mut allRules : Array SWRL.SWRLRule := #[]
  for raw in reachableOrd do
    let doc ← raw.finalize strictRDF closureDecls
    if rootDoc?.isNone then rootDoc? := some doc
    allDecls := allDecls ++ doc.declarations.toArray
    allAnnots := allAnnots ++ doc.annotationAxioms.toArray
    allAxioms := allAxioms ++ doc.ontology.toArray
    allRules := allRules ++ doc.rules.toArray
  let rootDoc := rootDoc?.getD { prefixes := [], ontology := [] }
  return {
    prefixes := rootDoc.prefixes
    declarations := allDecls.toList
    annotationAxioms := allAnnots.toList
    ontology := allAxioms.toList
    ontologyIRI := rootDoc.ontologyIRI
    versionIRI := rootDoc.versionIRI
    rules := allRules.toList
  }

end Sabrina.OWL2.RDF.StreamingXML
