import Sabrina.Frontend.IO.FunctionalSyntax
import Std.Data.HashMap
import Sabrina.Frontend.IO.ByteScan

/-! Byte-level, on-demand recursive-descent parser for W3C OWL 2 Functional-Style Syntax
    (`.ofn`), producing the same `FunctionalSyntax.ParsedDocument` as the reference reader
    in `FunctionalSyntax.lean` while avoiding whole-document character arrays, token lists,
    and per-occurrence IRI string copies.

    Design (P-PARSE stages 1 and 2):
    - **On-demand byte scanning (`scanNext`)**: tokens are scanned directly from UTF-8 byte
      offsets in the input `String` via `byteAt` / `rawExtract`. ASCII bytes take a fast
      byte-only path; non-ASCII bytes (`>= 0x80`) decode via `String.Pos.Raw.get` / `next`
      so whitespace, `<IRI>`, string-escape, and identifier rules match `FunctionalSyntax.lean`
      even on non-ASCII or malformed UTF-8 inputs.
    - **Zero-copy slice tokens (`TokSlice`)**: a token is a `(kind, kw, start, stop, hasEsc,
      nextPos)` slice into `src` with 1-token lookahead (`peek` / `nextTok`). Keywords are
      recognized once during scanning into an unboxed `KwTag`, so parser dispatch avoids
      repeated byte comparisons and allocations.
    - **Borrowed input and linear state (`Parser`)**: the input `String` and end offset `len`
      are passed as read-only `ReaderT` arguments (never stored in `ParseState`), so Lean's
      borrow inference avoids atomic refcount traffic on the shared input buffer across
      parallel workers. `ParseState` is threaded linearly so `iriPool` and `expanded` stay
      uniquely referenced and update in place.
    - **IRI sharing (`iriPool` and `expanded`)**: every `<IRI>` and every expanded prefixed
      name is interned through `iriPool : Std.HashMap String IRI`, so each distinct IRI string
      is stored once (per chunk in parallel mode).
    - **Parallel top-level axiom parsing (`Task.spawn`)**: once `Prefix(...)` declarations and
      the `Ontology(...)` header IRIs are read, documents with bodies >= 1 MiB run a fast
      allocation-free byte scan (`scanChunkBoundaries`) that tracks strings, `<IRI>`s,
      comments, and parenthesis depth to locate top-level item boundaries and the closing `)`.
      Chunks are parsed in parallel with `Task.spawn` (up to 16 chunks) sharing the read-only
      input and prefix map, then joined in exact document order. Unbalanced or small inputs
      fall back seamlessly to the sequential loop.
    - **Conformance**: enforces the same W3C 2012 lexical/grammar rules plus E1–E4 as
      `FunctionalSyntax.lean` (`Reads`). Equivalence proofs are deferred to Stage 3. -/

namespace Sabrina.OWL2.FunctionalSyntaxFast

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.ByteScan (byteAt rawExtract isAsciiWS)

/-! ### 1. Byte-Level Primitives and Lookup Tables -/

@[inline] private def isDelimiterByte (b : UInt8) : Bool :=
  b == 0x3D || b == 0x28 || b == 0x29 || b == 0x3C ||
  b == 0x3E || b == 0x40 || b == 0x5E

@[inline] private def isAsciiAlphaByte (b : UInt8) : Bool :=
  (b >= 0x61 && b <= 0x7A) || (b >= 0x41 && b <= 0x5A)

@[inline] private def isAsciiDigitByte (b : UInt8) : Bool :=
  b >= 0x30 && b <= 0x39

@[inline] private def isSchemeContByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == 0x2B || b == 0x2D || b == 0x2E

@[inline] private def isAsciiIRICharByte (b : UInt8) : Bool :=
  b > 0x20 && b != 0x3C && b != 0x3E && b != 0x22 &&
  b != 0x7B && b != 0x7D && b != 0x7C && b != 0x5E && b != 0x60 && b != 0x5C

/-- ASCII bytes permitted in E2 local names / word tokens (all XML chars < 0x80 except WS,
    W3C delimiters `= ( ) < > @ ^`, `"`, and `#`). -/
@[inline] private def isAsciiE2LocalByte (b : UInt8) : Bool :=
  b >= 0x21 && b != 0x22 && b != 0x23 && b != 0x28 && b != 0x29 &&
  b != 0x3C && b != 0x3D && b != 0x3E && b != 0x40 && b != 0x5E

@[inline] private def isAsciiPNCharsByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == 0x5F || b == 0x2D

@[inline] private def isLangTagByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == 0x2D

/-- 256-byte lookup table for `<IRI>` scanning:
    `0` = invalid ASCII, `1` = valid ASCII IRI char, `2` = `>`, `3` = non-ASCII (`>= 0x80`). -/
private def iriByteTab : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i =>
    let b := UInt8.ofNat i.val
    if b >= 0x80 then 3
    else if b == 0x3E then 2
    else if isAsciiIRICharByte b then 1
    else 0)

private theorem iriByteTab_size : iriByteTab.size = 256 := by
  simp [iriByteTab, ByteArray.size]

@[inline] private def iriByteClass (b : UInt8) : UInt8 :=
  iriByteTab.uget b.toUSize (by rw [iriByteTab_size, UInt8.toNat_toUSize]; exact b.toNat_lt)

/-- 256-byte lookup table for E2 word scanning:
    `0` = non-E2 ASCII, `1` = E2 ASCII char (not `:`), `2` = `:`, `3` = non-ASCII (`>= 0x80`). -/
private def wordByteTab : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i =>
    let b := UInt8.ofNat i.val
    if b >= 0x80 then 3
    else if b == 0x3A then 2
    else if isAsciiE2LocalByte b then 1
    else 0)

private theorem wordByteTab_size : wordByteTab.size = 256 := by
  simp [wordByteTab, ByteArray.size]

@[inline] private def wordByteClass (b : UInt8) : UInt8 :=
  wordByteTab.uget b.toUSize (by rw [wordByteTab_size, UInt8.toNat_toUSize]; exact b.toNat_lt)

/-- 256-byte lookup table for W3C §2.2 Step 6 boundaries:
    `1` iff W3C whitespace, `#`, or a W3C delimiter (`= ( ) < > @ ^`). -/
private def boundaryByteTab : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i =>
    let b := UInt8.ofNat i.val
    if isAsciiWS b || b == 0x23 || isDelimiterByte b then 1 else 0)

private theorem boundaryByteTab_size : boundaryByteTab.size = 256 := by
  simp [boundaryByteTab, ByteArray.size]

@[inline] private def isBoundaryByte (b : UInt8) : Bool :=
  boundaryByteTab.uget b.toUSize (by rw [boundaryByteTab_size, UInt8.toNat_toUSize]; exact b.toNat_lt) == 1

/-- W3C §2.2 Step 6 boundary check after a non-delimiter-ending terminal:
    EOF, W3C whitespace, `#`, or a W3C delimiter (`= ( ) < > @ ^`). -/
@[inline] private def isBoundaryAt (s : String) (len p : Nat) : Bool :=
  if p >= len then true
  else isBoundaryByte (byteAt s p)

/-- Zero-allocation byte-range equality against a literal string, using statically bounded
    `getUTF8Byte` (no `Id.run`, no per-byte bounds checks). -/
@[inline] private def rangeEqLitGo (s : String) (start : Nat) (lit : String) (k n : Nat)
    (hs : start + n ≤ s.utf8ByteSize) (hl : n ≤ lit.utf8ByteSize) : Bool :=
  if hlt : k < n then
    if s.getUTF8Byte ⟨start + k⟩ (Nat.lt_of_lt_of_le (by dsimp; omega) hs) !=
       lit.getUTF8Byte ⟨k⟩ (Nat.lt_of_lt_of_le (by dsimp; omega) hl) then false
    else rangeEqLitGo s start lit (k + 1) n hs hl
  else true
termination_by n - k

@[inline] private def rangeEqLitFast (s : String) (start stop : Nat) (lit : String) : Bool :=
  let n := stop - start
  if n != lit.utf8ByteSize then false
  else if hs : start + n ≤ s.utf8ByteSize then
    if hl : n ≤ lit.utf8ByteSize then
      rangeEqLitGo s start lit 0 n hs hl
    else false
  else false

/-- Check SPARQL `PN_PREFIX` on `[start, stop)`. -/
private def isPNPrefixRange (s : String) (start stop : Nat) : Bool :=
  if start >= stop then false
  else
    let b0 := byteAt s start
    if b0 < 0x80 then
      if !isAsciiAlphaByte b0 then false
      else go (start + 1) false
    else
      let ch := String.Pos.Raw.get s ⟨start⟩
      if !isPNCharsBase ch then false
      else go (String.Pos.Raw.next s ⟨start⟩).byteIdx false
where
  go (p : Nat) (lastDot : Bool) : Bool :=
    if hlt : p < stop then
      let b := byteAt s p
      if b < 0x80 then
        if b == 0x2E then go (p + 1) true
        else if isAsciiPNCharsByte b then go (p + 1) false
        else false
      else
        let ch := String.Pos.Raw.get s ⟨p⟩
        if isPNChars ch then
          let np := (String.Pos.Raw.next s ⟨p⟩).byteIdx
          if np > p then go np false else false
        else false
    else !lastDot
  termination_by stop - p

private def allDigitsRangeGo (s : String) (i stop : Nat) : Bool :=
  if _ : i < stop then
    if isAsciiDigitByte (byteAt s i) then allDigitsRangeGo s (i + 1) stop
    else false
  else true
termination_by stop - i

@[inline] private def allDigitsRange (s : String) (start stop : Nat) : Bool :=
  start < stop && allDigitsRangeGo s start stop

/-- Skip W3C §2.2 whitespace (` `, `\t`, `\n`, `\r`) and `#` comments terminated by `\n`, `\r`,
    or EOF. Returns an unboxed byte offset (`≤ len`), or `len + 1` as a sentinel if a non-XML
    character was encountered inside a comment (zero `Except` allocation on the hot path). -/
private partial def skipWSAndCommentsOFN (s : String) (len p : Nat) : Nat :=
  if p >= len then p
  else
    let b := byteAt s p
    if isAsciiWS b then skipWSAndCommentsOFN s len (p + 1)
    else if b == 0x23 then skipComment s len (p + 1)
    else p
where
  skipComment (s : String) (len p : Nat) : Nat :=
    if p >= len then p
    else
      let b := byteAt s p
      if b < 0x80 then
        if b == 0x0A || b == 0x0D then skipWSAndCommentsOFN s len (p + 1)
        else if b >= 0x20 || b == 0x09 then skipComment s len (p + 1)
        else len + 1
      else
        let ch := String.Pos.Raw.get s ⟨p⟩
        if isXMLChar ch then skipComment s len (String.Pos.Raw.next s ⟨p⟩).byteIdx
        else len + 1

/-! ### 2. Keyword Tag Table and On-Demand Slice Tokenizer -/

/-- Unboxed tag for the 82 W3C OWL 2 + SWRL keywords (`.none` for non-keyword tokens). -/
private inductive KwTag where
  | none
  | kwPrefix | kwOntology | kwImport
  | kwDeclaration | kwClass | kwDatatype | kwObjectProperty | kwDataProperty
  | kwAnnotationProperty | kwNamedIndividual
  | kwAnnotation | kwAnnotationAssertion | kwSubAnnotationPropertyOf
  | kwAnnotationPropertyDomain | kwAnnotationPropertyRange
  | kwObjectInverseOf
  | kwDataIntersectionOf | kwDataUnionOf | kwDataComplementOf | kwDataOneOf
  | kwDatatypeRestriction
  | kwObjectIntersectionOf | kwObjectUnionOf | kwObjectComplementOf | kwObjectOneOf
  | kwObjectSomeValuesFrom | kwObjectAllValuesFrom | kwObjectHasValue | kwObjectHasSelf
  | kwObjectMinCardinality | kwObjectMaxCardinality | kwObjectExactCardinality
  | kwDataSomeValuesFrom | kwDataAllValuesFrom | kwDataHasValue
  | kwDataMinCardinality | kwDataMaxCardinality | kwDataExactCardinality
  | kwSubClassOf | kwEquivalentClasses | kwDisjointClasses | kwDisjointUnion
  | kwSubObjectPropertyOf | kwObjectPropertyChain
  | kwEquivalentObjectProperties | kwDisjointObjectProperties | kwInverseObjectProperties
  | kwObjectPropertyDomain | kwObjectPropertyRange
  | kwFunctionalObjectProperty | kwInverseFunctionalObjectProperty
  | kwReflexiveObjectProperty | kwIrreflexiveObjectProperty
  | kwSymmetricObjectProperty | kwAsymmetricObjectProperty | kwTransitiveObjectProperty
  | kwSubDataPropertyOf | kwEquivalentDataProperties | kwDisjointDataProperties
  | kwDataPropertyDomain | kwDataPropertyRange | kwFunctionalDataProperty
  | kwDatatypeDefinition | kwHasKey
  | kwSameIndividual | kwDifferentIndividuals | kwClassAssertion
  | kwObjectPropertyAssertion | kwNegativeObjectPropertyAssertion
  | kwDataPropertyAssertion | kwNegativeDataPropertyAssertion
  | kwDLSafeRule | kwBody | kwHead | kwVariable
  | kwClassAtom | kwDataRangeAtom | kwObjectPropertyAtom | kwDataPropertyAtom
  | kwSameIndividualAtom | kwDifferentIndividualsAtom | kwBuiltInAtom
  deriving BEq, Inhabited

/-- Allocation-free keyword recognizer on `[start, stop)`, dispatched by first byte and length. -/
private def matchKeywordRange (s : String) (start stop : Nat) : KwTag :=
  let n := stop - start
  match byteAt s start with
  | 0x41 => -- 'A'
    match n with
    | 10 => if rangeEqLitFast s start stop "Annotation" then .kwAnnotation else .none
    | 18 => if rangeEqLitFast s start stop "AnnotationProperty" then .kwAnnotationProperty else .none
    | 19 => if rangeEqLitFast s start stop "AnnotationAssertion" then .kwAnnotationAssertion else .none
    | 23 => if rangeEqLitFast s start stop "AnnotationPropertyRange" then .kwAnnotationPropertyRange else .none
    | 24 =>
      if rangeEqLitFast s start stop "AnnotationPropertyDomain" then .kwAnnotationPropertyDomain
      else if rangeEqLitFast s start stop "AsymmetricObjectProperty" then .kwAsymmetricObjectProperty
      else .none
    | _ => .none
  | 0x42 => -- 'B'
    match n with
    | 4 => if rangeEqLitFast s start stop "Body" then .kwBody else .none
    | 11 => if rangeEqLitFast s start stop "BuiltInAtom" then .kwBuiltInAtom else .none
    | _ => .none
  | 0x43 => -- 'C'
    match n with
    | 5 => if rangeEqLitFast s start stop "Class" then .kwClass else .none
    | 9 => if rangeEqLitFast s start stop "ClassAtom" then .kwClassAtom else .none
    | 14 => if rangeEqLitFast s start stop "ClassAssertion" then .kwClassAssertion else .none
    | _ => .none
  | 0x44 => -- 'D'
    match n with
    | 8 => if rangeEqLitFast s start stop "Datatype" then .kwDatatype else .none
    | 9 => if rangeEqLitFast s start stop "DataOneOf" then .kwDataOneOf else .none
    | 10 => if rangeEqLitFast s start stop "DLSafeRule" then .kwDLSafeRule else .none
    | 11 =>
      if rangeEqLitFast s start stop "Declaration" then .kwDeclaration
      else if rangeEqLitFast s start stop "DataUnionOf" then .kwDataUnionOf
      else .none
    | 12 =>
      if rangeEqLitFast s start stop "DataProperty" then .kwDataProperty
      else if rangeEqLitFast s start stop "DataHasValue" then .kwDataHasValue
      else .none
    | 13 =>
      if rangeEqLitFast s start stop "DisjointUnion" then .kwDisjointUnion
      else if rangeEqLitFast s start stop "DataRangeAtom" then .kwDataRangeAtom
      else .none
    | 15 => if rangeEqLitFast s start stop "DisjointClasses" then .kwDisjointClasses else .none
    | 16 =>
      if rangeEqLitFast s start stop "DataComplementOf" then .kwDataComplementOf
      else if rangeEqLitFast s start stop "DataPropertyAtom" then .kwDataPropertyAtom
      else .none
    | 17 =>
      if rangeEqLitFast s start stop "DataPropertyRange" then .kwDataPropertyRange
      else if rangeEqLitFast s start stop "DataAllValuesFrom" then .kwDataAllValuesFrom
      else .none
    | 18 =>
      if rangeEqLitFast s start stop "DataSomeValuesFrom" then .kwDataSomeValuesFrom
      else if rangeEqLitFast s start stop "DataPropertyDomain" then .kwDataPropertyDomain
      else if rangeEqLitFast s start stop "DataIntersectionOf" then .kwDataIntersectionOf
      else if rangeEqLitFast s start stop "DataMinCardinality" then .kwDataMinCardinality
      else if rangeEqLitFast s start stop "DataMaxCardinality" then .kwDataMaxCardinality
      else if rangeEqLitFast s start stop "DatatypeDefinition" then .kwDatatypeDefinition
      else .none
    | 19 => if rangeEqLitFast s start stop "DatatypeRestriction" then .kwDatatypeRestriction else .none
    | 20 =>
      if rangeEqLitFast s start stop "DataExactCardinality" then .kwDataExactCardinality
      else if rangeEqLitFast s start stop "DifferentIndividuals" then .kwDifferentIndividuals
      else .none
    | 21 => if rangeEqLitFast s start stop "DataPropertyAssertion" then .kwDataPropertyAssertion else .none
    | 22 => if rangeEqLitFast s start stop "DisjointDataProperties" then .kwDisjointDataProperties else .none
    | 24 =>
      if rangeEqLitFast s start stop "DisjointObjectProperties" then .kwDisjointObjectProperties
      else if rangeEqLitFast s start stop "DifferentIndividualsAtom" then .kwDifferentIndividualsAtom
      else .none
    | _ => .none
  | 0x45 => -- 'E'
    match n with
    | 17 => if rangeEqLitFast s start stop "EquivalentClasses" then .kwEquivalentClasses else .none
    | 24 => if rangeEqLitFast s start stop "EquivalentDataProperties" then .kwEquivalentDataProperties else .none
    | 26 => if rangeEqLitFast s start stop "EquivalentObjectProperties" then .kwEquivalentObjectProperties else .none
    | _ => .none
  | 0x46 => -- 'F'
    match n with
    | 22 => if rangeEqLitFast s start stop "FunctionalDataProperty" then .kwFunctionalDataProperty else .none
    | 24 => if rangeEqLitFast s start stop "FunctionalObjectProperty" then .kwFunctionalObjectProperty else .none
    | _ => .none
  | 0x48 => -- 'H'
    match n with
    | 4 => if rangeEqLitFast s start stop "Head" then .kwHead else .none
    | 6 => if rangeEqLitFast s start stop "HasKey" then .kwHasKey else .none
    | _ => .none
  | 0x49 => -- 'I'
    match n with
    | 6 => if rangeEqLitFast s start stop "Import" then .kwImport else .none
    | 23 => if rangeEqLitFast s start stop "InverseObjectProperties" then .kwInverseObjectProperties else .none
    | 25 => if rangeEqLitFast s start stop "IrreflexiveObjectProperty" then .kwIrreflexiveObjectProperty else .none
    | 31 => if rangeEqLitFast s start stop "InverseFunctionalObjectProperty" then .kwInverseFunctionalObjectProperty else .none
    | _ => .none
  | 0x4E => -- 'N'
    match n with
    | 15 => if rangeEqLitFast s start stop "NamedIndividual" then .kwNamedIndividual else .none
    | 29 => if rangeEqLitFast s start stop "NegativeDataPropertyAssertion" then .kwNegativeDataPropertyAssertion else .none
    | 31 => if rangeEqLitFast s start stop "NegativeObjectPropertyAssertion" then .kwNegativeObjectPropertyAssertion else .none
    | _ => .none
  | 0x4F => -- 'O'
    match n with
    | 8 => if rangeEqLitFast s start stop "Ontology" then .kwOntology else .none
    | 11 => if rangeEqLitFast s start stop "ObjectOneOf" then .kwObjectOneOf else .none
    | 13 =>
      if rangeEqLitFast s start stop "ObjectUnionOf" then .kwObjectUnionOf
      else if rangeEqLitFast s start stop "ObjectHasSelf" then .kwObjectHasSelf
      else .none
    | 14 =>
      if rangeEqLitFast s start stop "ObjectProperty" then .kwObjectProperty
      else if rangeEqLitFast s start stop "ObjectHasValue" then .kwObjectHasValue
      else .none
    | 15 => if rangeEqLitFast s start stop "ObjectInverseOf" then .kwObjectInverseOf else .none
    | 18 =>
      if rangeEqLitFast s start stop "ObjectComplementOf" then .kwObjectComplementOf
      else if rangeEqLitFast s start stop "ObjectPropertyAtom" then .kwObjectPropertyAtom
      else .none
    | 19 =>
      if rangeEqLitFast s start stop "ObjectAllValuesFrom" then .kwObjectAllValuesFrom
      else if rangeEqLitFast s start stop "ObjectPropertyRange" then .kwObjectPropertyRange
      else if rangeEqLitFast s start stop "ObjectPropertyChain" then .kwObjectPropertyChain
      else .none
    | 20 =>
      if rangeEqLitFast s start stop "ObjectSomeValuesFrom" then .kwObjectSomeValuesFrom
      else if rangeEqLitFast s start stop "ObjectIntersectionOf" then .kwObjectIntersectionOf
      else if rangeEqLitFast s start stop "ObjectPropertyDomain" then .kwObjectPropertyDomain
      else if rangeEqLitFast s start stop "ObjectMinCardinality" then .kwObjectMinCardinality
      else if rangeEqLitFast s start stop "ObjectMaxCardinality" then .kwObjectMaxCardinality
      else .none
    | 22 => if rangeEqLitFast s start stop "ObjectExactCardinality" then .kwObjectExactCardinality else .none
    | 23 => if rangeEqLitFast s start stop "ObjectPropertyAssertion" then .kwObjectPropertyAssertion else .none
    | _ => .none
  | 0x50 => -- 'P'
    if n == 6 && rangeEqLitFast s start stop "Prefix" then .kwPrefix else .none
  | 0x52 => -- 'R'
    if n == 23 && rangeEqLitFast s start stop "ReflexiveObjectProperty" then .kwReflexiveObjectProperty else .none
  | 0x53 => -- 'S'
    match n with
    | 10 => if rangeEqLitFast s start stop "SubClassOf" then .kwSubClassOf else .none
    | 14 => if rangeEqLitFast s start stop "SameIndividual" then .kwSameIndividual else .none
    | 17 => if rangeEqLitFast s start stop "SubDataPropertyOf" then .kwSubDataPropertyOf else .none
    | 18 => if rangeEqLitFast s start stop "SameIndividualAtom" then .kwSameIndividualAtom else .none
    | 19 => if rangeEqLitFast s start stop "SubObjectPropertyOf" then .kwSubObjectPropertyOf else .none
    | 23 =>
      if rangeEqLitFast s start stop "SubAnnotationPropertyOf" then .kwSubAnnotationPropertyOf
      else if rangeEqLitFast s start stop "SymmetricObjectProperty" then .kwSymmetricObjectProperty
      else .none
    | _ => .none
  | 0x54 => -- 'T'
    if n == 24 && rangeEqLitFast s start stop "TransitiveObjectProperty" then .kwTransitiveObjectProperty else .none
  | 0x56 => -- 'V'
    if n == 8 && rangeEqLitFast s start stop "Variable" then .kwVariable else .none
  | _ => .none

private inductive TokKind where
  | lparen
  | rparen
  | eq
  | caret2
  | iri
  | str
  | langTag
  | keyword
  | nat
  | prefixName
  | abbrevIRI
  | nodeID
  deriving BEq, Repr, Inhabited

private structure TokSlice where
  kind : TokKind
  kw : KwTag
  start : Nat
  stop : Nat
  hasEsc : Bool
  nextPos : Nat
  deriving Inhabited

/-- Decode a validated string literal slice `[tok.start, tok.stop)`, dropping `\` before
    each `\"` or `\\` escape. -/
private def decodeStr (s : String) (tok : TokSlice) : String :=
  if !tok.hasEsc then rawExtract s tok.start tok.stop
  else Id.run do
    let stop := tok.stop
    let mut out := ""
    let mut segStart := tok.start
    let mut p := tok.start
    while p < stop do
      if byteAt s p == 0x5C && p + 1 < stop then
        if p > segStart then out := out ++ rawExtract s segStart p
        out := out ++ rawExtract s (p + 1) (p + 2)
        p := p + 2
        segStart := p
      else
        p := p + 1
    if segStart < stop then out := out ++ rawExtract s segStart stop
    return out

private def tokRepr (s : String) (tok : TokSlice) : String :=
  match tok.kind with
  | .lparen => "lparen"
  | .rparen => "rparen"
  | .eq => "eq"
  | .caret2 => "caret2"
  | .iri => s!"iri \"{rawExtract s tok.start tok.stop}\""
  | .str => s!"str \"{decodeStr s tok}\""
  | .langTag => s!"langTag \"@{rawExtract s tok.start tok.stop}\""
  | .keyword => s!"keyword \"{rawExtract s tok.start tok.stop}\""
  | .nat => s!"nat {rawExtract s tok.start tok.stop}"
  | .prefixName => s!"prefixName \"{rawExtract s tok.start tok.stop}\""
  | .abbrevIRI => s!"abbrevIRI \"{rawExtract s tok.start tok.stop}\""
  | .nodeID => s!"nodeID \"{rawExtract s tok.start tok.stop}\""

/-- Single-pass tail-recursive body scanner for `<IRI>` once the absolute scheme (`ALPHA ... ':'`)
    has been validated. Uses `iriByteClass` for 1-lookup per-byte validation. -/
private partial def scanIRIBody (s : String) (len start p : Nat) (hstop : len ≤ s.utf8ByteSize) :
    Except String (Option TokSlice) :=
  if hlt : p < len then
    let bi := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    let cls := iriByteClass bi
    if cls == 1 then scanIRIBody s len start (p + 1) hstop
    else if cls == 2 then .ok (some ⟨.iri, .none, start, p, false, p + 1⟩)
    else if cls == 3 then
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isXMLChar ch then scanIRIBody s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx hstop
      else .error s!"invalid character '{ch}' inside <IRI>"
    else
      .error s!"invalid character '{Char.ofNat bi.toNat}' inside <IRI>"
  else
    .error "unterminated <IRI>"

/-- Error-path scanner for `<IRI>` with an invalid scheme: verifies characters up to `>` so
    unterminated / invalid-char errors match `FunctionalSyntax`. -/
private partial def scanIRIBadScheme (s : String) (len start p : Nat)
    (hstop : len ≤ s.utf8ByteSize) : Except String (Option TokSlice) :=
  if hlt : p < len then
    let bi := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    let cls := iriByteClass bi
    if cls == 1 then scanIRIBadScheme s len start (p + 1) hstop
    else if cls == 2 then .error s!"relative or invalid <IRI>: <{rawExtract s start p}>"
    else if cls == 3 then
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isXMLChar ch then scanIRIBadScheme s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx hstop
      else .error s!"invalid character '{ch}' inside <IRI>"
    else
      .error s!"invalid character '{Char.ofNat bi.toNat}' inside <IRI>"
  else
    .error "unterminated <IRI>"

/-- Single-pass scheme scanner for `<IRI>` after its first ASCII alpha character. -/
private partial def scanIRIScheme (s : String) (len start p : Nat) (hstop : len ≤ s.utf8ByteSize) :
    Except String (Option TokSlice) :=
  if hlt : p < len then
    let bi := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if bi == 0x3A then scanIRIBody s len start (p + 1) hstop
    else if isSchemeContByte bi then scanIRIScheme s len start (p + 1) hstop
    else scanIRIBadScheme s len start p hstop
  else
    .error "unterminated <IRI>"

/-- Entry point for `<IRI>` after `<`. -/
@[inline] private def scanIRITail (s : String) (len start : Nat) (hstop : len ≤ s.utf8ByteSize) :
    Except String (Option TokSlice) :=
  if hlt : start < len then
    let b0 := s.getUTF8Byte ⟨start⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if isAsciiAlphaByte b0 then scanIRIScheme s len start (start + 1) hstop
    else scanIRIBadScheme s len start start hstop
  else
    .error "unterminated <IRI>"

/-- Tail-recursive inner scanner for `"..."` after `"`, enforcing `\"`/`\\` escapes, XML `Char`,
    and W3C §2.2 Step 6 boundary after the closing `"`. -/
private partial def scanStrTail (s : String) (len start p : Nat) (hasEsc : Bool) :
    Except String (Option TokSlice) :=
  if p >= len then .error "unterminated string literal"
  else
    let bi := byteAt s p
    if bi == 0x22 then
      if isBoundaryAt s len (p + 1) then
        .ok (some ⟨.str, .none, start, p, hasEsc, p + 1⟩)
      else
        .error "missing whitespace or delimiter after string literal"
    else if bi == 0x5C then
      if p + 1 < len then
        let b2 := byteAt s (p + 1)
        if b2 == 0x22 || b2 == 0x5C then scanStrTail s len start (p + 2) true
        else .error "invalid escape sequence in string literal (only \\\" and \\\\ are permitted)"
      else
        .error "invalid escape sequence in string literal (only \\\" and \\\\ are permitted)"
    else if bi < 0x80 then
      if bi >= 0x20 || bi == 0x09 || bi == 0x0A || bi == 0x0D then
        scanStrTail s len start (p + 1) hasEsc
      else
        .error "invalid non-XML character in string literal"
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isXMLChar ch then scanStrTail s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx hasEsc
      else .error "invalid non-XML character in string literal"

/-- Tail-recursive scanner for `@langtag` after `@`, enforcing RFC 5646 §2.1 and Step 6 boundary. -/
private partial def scanLangTail (s : String) (len start p : Nat) :
    Except String (Option TokSlice) :=
  if p < len && isLangTagByte (byteAt s p) then
    scanLangTail s len start (p + 1)
  else if !isBoundaryAt s len p then
    .error s!"invalid language tag '@{rawExtract s start p}'"
  else
    let tag := rawExtract s start p
    if isBCP47LanguageTag tag then
      .ok (some ⟨.langTag, .none, start, p, false, p⟩)
    else
      .error s!"invalid BCP 47 language tag '@{tag}'"

/-- Classify a maximal run of E2 word characters `[start, stop)` with first colon at `colonPos`
    (`colonPos == len` means no colon). -/
@[inline] private def classifyWordRange (s : String) (len start stop colonPos : Nat) :
    Except String (Option TokSlice) :=
  if !isBoundaryAt s len stop then
    .error s!"missing whitespace or delimiter after '{rawExtract s start stop}'"
  else if colonPos < len then
    if colonPos == start then
      if colonPos + 1 == stop then
        .ok (some ⟨.prefixName, .none, start, stop, false, stop⟩)
      else
        .ok (some ⟨.abbrevIRI, .none, start, stop, false, stop⟩)
    else if colonPos == start + 1 && byteAt s start == 0x5F then
      if colonPos + 1 == stop then
        .error "empty blank node label '_:'"
      else
        .ok (some ⟨.nodeID, .none, start, stop, false, stop⟩)
    else if isPNPrefixRange s start colonPos then
      if colonPos + 1 == stop then
        .ok (some ⟨.prefixName, .none, start, stop, false, stop⟩)
      else
        .ok (some ⟨.abbrevIRI, .none, start, stop, false, stop⟩)
    else
      .error s!"invalid prefix name '{rawExtract s start colonPos}:' in '{rawExtract s start stop}'"
  else
    let b0 := byteAt s start
    if isAsciiDigitByte b0 then
      if allDigitsRange s start stop then
        .ok (some ⟨.nat, .none, start, stop, false, stop⟩)
      else
        .error s!"invalid token '{rawExtract s start stop}' in Functional Syntax"
    else
      let kw := matchKeywordRange s start stop
      if kw != .none then
        .ok (some ⟨.keyword, kw, start, stop, false, stop⟩)
      else
        .error s!"invalid token '{rawExtract s start stop}' in Functional Syntax"

/-- Tail-recursive inner scanner for a maximal E2 word token, tracking the first `:` offset. -/
private partial def scanWordTail (s : String) (len start p colonPos : Nat)
    (hstop : len ≤ s.utf8ByteSize) : Except String (Option TokSlice) :=
  if hlt : p < len then
    let bi := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    let cls := wordByteClass bi
    if cls == 1 then scanWordTail s len start (p + 1) colonPos hstop
    else if cls == 2 then
      let cp := if colonPos == len then p else colonPos
      scanWordTail s len start (p + 1) cp hstop
    else if cls == 0 then
      classifyWordRange s len start p colonPos
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isXMLChar ch then
        scanWordTail s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx colonPos hstop
      else
        classifyWordRange s len start p colonPos
  else
    classifyWordRange s len start p colonPos

/-- Scan the next token starting at or after byte offset `pos0`. -/
private def scanNext (s : String) (len : Nat) (pos0 : Nat) : Except String (Option TokSlice) :=
  let p := skipWSAndCommentsOFN s len pos0
  if p > len then .error "invalid non-XML character in comment"
  else if hlt : p < len then
    if hstop : len ≤ s.utf8ByteSize then
      let b := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
      if b == 0x3C then scanIRITail s len (p + 1) hstop
      else if b == 0x28 then .ok (some ⟨.lparen, .none, p, p + 1, false, p + 1⟩)
      else if b == 0x29 then .ok (some ⟨.rparen, .none, p, p + 1, false, p + 1⟩)
      else if b == 0x22 then scanStrTail s len (p + 1) (p + 1) false
      else if b == 0x3D then .ok (some ⟨.eq, .none, p, p + 1, false, p + 1⟩)
      else if b == 0x40 then scanLangTail s len (p + 1) (p + 1)
      else if b == 0x5E then
        if p + 1 < len && byteAt s (p + 1) == 0x5E then
          .ok (some ⟨.caret2, .none, p, p + 2, false, p + 2⟩)
        else
          .error "unexpected single '^' in Functional Syntax"
      else
        let cls := wordByteClass b
        if cls == 1 then scanWordTail s len p (p + 1) len hstop
        else if cls == 2 then scanWordTail s len p (p + 1) p hstop
        else if cls == 3 then
          let ch := String.Pos.Raw.get s ⟨p⟩
          if isXMLChar ch then
            scanWordTail s len p (String.Pos.Raw.next s ⟨p⟩).byteIdx len hstop
          else
            .error s!"unexpected character '{ch}' in Functional Syntax"
        else
          .error s!"unexpected character '{Char.ofNat b.toNat}' in Functional Syntax"
    else .ok none
  else .ok none

/-! ### 3. Parser State and Linear Primitives -/

private def defaultPrefixes : PrefixMap := [
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#")
]

private def xsdStringIRI : IRI := "http://www.w3.org/2001/XMLSchema#string"
private def rdfPlainLiteralIRI : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

/-- Flat open-addressed hash table mapping byte ranges `[start, stop)` of an immutable input
    `String` directly to canonical interned `IRI`s, avoiding `rawExtract` / `utf8_strlen` /
    `hash_str` / `malloc` on cache hits. The input `src` is passed per call so it is never
    stored or refcount-bumped in buckets. Slot `stop == 0` denotes empty (valid token slices
    always satisfy `start < stop`, hence `stop ≥ 1`). -/
private structure SlicePool where
  starts : Array UInt32 := Array.replicate 256 0
  stops  : Array UInt32 := Array.replicate 256 0
  /-- Upper 32 bits of FNV-1a hash (unboxed scalar `UInt32` on 64-bit Lean — zero heap alloc). -/
  hashes : Array UInt32 := Array.replicate 256 0
  vals   : Array IRI := Array.replicate 256 ""
  count  : Nat := 0

@[inline] private def fnvHashRangeGo (src : String) (i stop : Nat) (hstop : stop ≤ src.utf8ByteSize)
    (h : UInt64) : UInt64 :=
  if hlt : i < stop then
    let b := (src.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le hlt hstop)).toUInt64
    fnvHashRangeGo src (i + 1) stop hstop ((h ^^^ b) * 1099511628211)
  else h
termination_by stop - i

@[inline] private def hashRange (src : String) (start stop : Nat) : UInt64 :=
  if hstop : stop ≤ src.utf8ByteSize then
    fnvHashRangeGo src start stop hstop 14695981039346656037
  else 14695981039346656037

/-- Compare byte slices backwards so OWL IRIs with shared namespace prefixes reject on the
    first byte checked. Uses statically bounded `String.getUTF8Byte` (zero per-byte bounds check,
    zero `unsafe`). -/
@[inline] private def sliceEqRevGo (src : String) (a b rem : Nat)
    (ha : a + rem ≤ src.utf8ByteSize) (hb : b + rem ≤ src.utf8ByteSize) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    if src.getUTF8Byte ⟨a + r⟩ (Nat.lt_of_lt_of_le (by dsimp; omega) ha) !=
       src.getUTF8Byte ⟨b + r⟩ (Nat.lt_of_lt_of_le (by dsimp; omega) hb) then false
    else sliceEqRevGo src a b r (by omega) (by omega)

@[inline] private def sliceEq (src : String) (s1 e1 s2 e2 : Nat) : Bool :=
  let n := e1 - s1
  if n != (e2 - s2) then false
  else if h1 : s1 + n ≤ src.utf8ByteSize then
    if h2 : s2 + n ≤ src.utf8ByteSize then
      sliceEqRevGo src s1 s2 n h1 h2
    else false
  else false

@[inline] private def slicePoolProbeGet (p : SlicePool) (src : String) (start stop : Nat)
    (hTag : UInt32) (mask slot fuel : Nat) : Option IRI :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let stp := (p.stops[slot]!).toNat
    if stp == 0 then none
    else if p.hashes[slot]! == hTag && sliceEq src (p.starts[slot]!).toNat stp start stop then
      some p.vals[slot]!
    else slicePoolProbeGet p src start stop hTag mask ((slot + 1) &&& mask) fuel'

@[inline] private def SlicePool.get? (p : SlicePool) (src : String) (start stop : Nat) :
    Option IRI :=
  let cap := p.stops.size
  if cap == 0 || stop == 0 then none
  else
    let h := hashRange src start stop
    let hTag := (h >>> 32).toUInt32
    let mask := cap - 1
    let slot := h.toNat &&& mask
    slicePoolProbeGet p src start stop hTag mask slot cap

@[inline] private def slicePoolProbeInsert (starts stops hashes : Array UInt32)
    (vals : Array IRI) (src : String) (start stop : Nat) (hTag : UInt32) (iri : IRI)
    (mask slot fuel : Nat) : Array UInt32 × Array UInt32 × Array UInt32 × Array IRI × Bool :=
  match fuel with
  | 0 => (starts, stops, hashes, vals, false)
  | fuel' + 1 =>
    let stp := (stops[slot]!).toNat
    if stp == 0 then
      (starts.set! slot start.toUInt32, stops.set! slot stop.toUInt32,
       hashes.set! slot hTag, vals.set! slot iri, true)
    else if hashes[slot]! == hTag && sliceEq src (starts[slot]!).toNat stp start stop then
      (starts, stops, hashes, vals.set! slot iri, false)
    else
      slicePoolProbeInsert starts stops hashes vals src start stop hTag iri mask
        ((slot + 1) &&& mask) fuel'

private def slicePoolRehashGo (oldStarts oldStops oldHashes : Array UInt32)
    (oldVals : Array IRI) (src : String) (newMask i oldCap : Nat)
    (starts stops hashes : Array UInt32) (vals : Array IRI) :
    Array UInt32 × Array UInt32 × Array UInt32 × Array IRI :=
  if _ : i < oldCap then
    let stp := (oldStops[i]!).toNat
    if stp == 0 then
      slicePoolRehashGo oldStarts oldStops oldHashes oldVals src newMask (i + 1) oldCap
        starts stops hashes vals
    else
      let strt := (oldStarts[i]!).toNat
      let hTag := oldHashes[i]!
      let iri := oldVals[i]!
      let slot := (hashRange src strt stp).toNat &&& newMask
      let (starts', stops', hashes', vals', _) :=
        slicePoolProbeInsert starts stops hashes vals src strt stp hTag iri newMask slot (newMask + 1)
      slicePoolRehashGo oldStarts oldStops oldHashes oldVals src newMask (i + 1) oldCap
        starts' stops' hashes' vals'
  else (starts, stops, hashes, vals)
termination_by oldCap - i

private def SlicePool.insertNew (p : SlicePool) (src : String) (start stop : Nat) (iri : IRI) :
    SlicePool :=
  if stop == 0 || stop ≥ 4294967296 then p
  else
    let { starts, stops, hashes, vals, count } := p
    let cap := stops.size
    let (starts, stops, hashes, vals, cap) :=
      if cap == 0 then
        (Array.replicate 256 (0 : UInt32), Array.replicate 256 (0 : UInt32),
         Array.replicate 256 (0 : UInt32), Array.replicate 256 "", 256)
      else if (count + 1) * 4 ≥ cap * 3 then
        let newCap := cap * 2
        let (ns, ne, nh, nv) := slicePoolRehashGo starts stops hashes vals src (newCap - 1) 0 cap
          (Array.replicate newCap 0) (Array.replicate newCap 0)
          (Array.replicate newCap 0) (Array.replicate newCap "")
        (ns, ne, nh, nv, newCap)
      else (starts, stops, hashes, vals, cap)
    let h := hashRange src start stop
    let hTag := (h >>> 32).toUInt32
    let mask := cap - 1
    let slot := h.toNat &&& mask
    let (starts, stops, hashes, vals, added) :=
      slicePoolProbeInsert starts stops hashes vals src start stop hTag iri mask slot cap
    { starts, stops, hashes, vals, count := if added then count + 1 else count }

private structure ParseState where
  pos : Nat := 0
  peeked : Option TokSlice := none
  prefixes : PrefixMap := defaultPrefixes
  prefixIndex : Std.HashMap String IRI := {}
  expanded : Std.HashMap String IRI := {}
  iriPool : Std.HashMap String IRI := {}
  iriSlicePool : SlicePool := {}
  expandedSlice : SlicePool := {}
  /-- Bytes of expanded names still allowed (`iriExpansionBudget`). -/
  iriBudget : Nat := iriExpansionBudget 0
  docId : String := "doc:0"

private abbrev Parser (α : Type) := ReaderT String (ReaderT Nat (StateT ParseState (Except String))) α

@[inline] private def peek : Parser (Option TokSlice) := fun src len st =>
  match st.peeked with
  | some tok => .ok (some tok, st)
  | none =>
    match scanNext src len st.pos with
    | .ok (some tok) => .ok (some tok, { st with peeked := some tok })
    | .ok none => .ok (none, st)
    | .error e => .error e

@[inline] private def nextTok : Parser TokSlice := fun src len st =>
  match st.peeked with
  | some tok => .ok (tok, { st with pos := tok.nextPos, peeked := none })
  | none =>
    match scanNext src len st.pos with
    | .ok (some tok) => .ok (tok, { st with pos := tok.nextPos })
    | .ok none => .error "unexpected end of Functional Syntax input"
    | .error e => .error e

@[inline] private def expectLParen : Parser Unit := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == .lparen then .ok ((), st)
    else .error s!"expected '(', got {tokRepr src tok}"

@[inline] private def expectRParen : Parser Unit := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == .rparen then .ok ((), st)
    else .error s!"expected ')', got {tokRepr src tok}"

@[inline] private def peekIsRParen : Parser Bool := fun src len st =>
  match peek src len st with
  | .error e => .error e
  | .ok (some tok, st) => .ok (tok.kind == .rparen, st)
  | .ok (none, st) => .ok (false, st)

@[inline] private def peekIsKwTag (tag : KwTag) : Parser Bool := fun src len st =>
  match peek src len st with
  | .error e => .error e
  | .ok (none, st) => .ok (false, st)
  | .ok (some tok, st) => .ok (tok.kw == tag, st)

@[inline] private def internSlice (tok : TokSlice) : Parser IRI := fun src len st =>
  if len < 4294967296 && tok.stop > 0 then
    match st.iriSlicePool.get? src tok.start tok.stop with
    | some interned => .ok (interned, st)
    | none =>
      let raw := rawExtract src tok.start tok.stop
      let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
            expandedSlice, iriBudget, docId } := st
      let (iri, iriPool) :=
        match iriPool.get? raw with
        | some interned => (interned, iriPool)
        | none => (raw, iriPool.insert raw raw)
      let iriSlicePool := iriSlicePool.insertNew src tok.start tok.stop iri
      .ok (iri, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                  expandedSlice, iriBudget, docId })
  else
    let raw := rawExtract src tok.start tok.stop
    match st.iriPool.get? raw with
    | some interned => .ok (interned, st)
    | none =>
      let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
            expandedSlice, iriBudget, docId } := st
      let iriPool := iriPool.insert raw raw
      .ok (raw, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                  expandedSlice, iriBudget, docId })

private def splitPrefixFast (s : String) : Option (String × String) := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n do
    if byteAt s i == 0x3A then
      return some (rawExtract s 0 i, rawExtract s (i + 1) n)
    i := i + 1
  return none

private def expandIRITok (tok : TokSlice) : Parser IRI := fun src len st =>
  if len < 4294967296 && tok.stop > 0 then
    match st.expandedSlice.get? src tok.start tok.stop with
    | some iri => .ok (iri, st)
    | none =>
      let s := rawExtract src tok.start tok.stop
      match st.expanded.get? s with
      | some iri =>
        let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
              expandedSlice, iriBudget, docId } := st
        let expandedSlice := expandedSlice.insertNew src tok.start tok.stop iri
        .ok (iri, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                    expandedSlice, iriBudget, docId })
      | none =>
        match splitPrefixFast s with
        | some (pfx, loc) =>
          match st.prefixIndex.get? pfx <|> st.prefixes.lookup pfx with
          | some base =>
            let raw := base ++ loc
            let k := raw.utf8ByteSize
            if k > st.iriBudget then .error iriExpansionError else
            let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                  expandedSlice, iriBudget, docId } := st
            let iriBudget := iriBudget - k
            let (iri, iriPool) :=
              match iriPool.get? raw with
              | some interned => (interned, iriPool)
              | none => (raw, iriPool.insert raw raw)
            let expanded := expanded.insert s iri
            let expandedSlice := expandedSlice.insertNew src tok.start tok.stop iri
            .ok (iri, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                        expandedSlice, iriBudget, docId })
          | none => .error s!"undeclared prefix '{pfx}:' in '{s}'"
        | none => .error s!"expected <IRI> or prefixed name, got '{s}'"
  else
    let s := rawExtract src tok.start tok.stop
    match st.expanded.get? s with
    | some iri => .ok (iri, st)
    | none =>
      match splitPrefixFast s with
      | some (pfx, loc) =>
        match st.prefixIndex.get? pfx <|> st.prefixes.lookup pfx with
        | some base =>
          let raw := base ++ loc
          let k := raw.utf8ByteSize
          if k > st.iriBudget then .error iriExpansionError else
          let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                expandedSlice, iriBudget, docId } := st
          let iriBudget := iriBudget - k
          let (iri, iriPool) :=
            match iriPool.get? raw with
            | some interned => (interned, iriPool)
            | none => (raw, iriPool.insert raw raw)
          let expanded := expanded.insert s iri
          .ok (iri, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriSlicePool,
                      expandedSlice, iriBudget, docId })
        | none => .error s!"undeclared prefix '{pfx}:' in '{s}'"
      | none => .error s!"expected <IRI> or prefixed name, got '{s}'"

@[inline] private def parseIRI : Parser IRI := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    match tok.kind with
    | .iri => internSlice tok src len st
    | .abbrevIRI | .prefixName => expandIRITok tok src len st
    | _ => .error s!"expected IRI, got {tokRepr src tok}"

private def parseIndividual : Parser Individual := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    match tok.kind with
    | .iri =>
      match internSlice tok src len st with
      | .ok (iri, st) => .ok (.named iri, st)
      | .error e => .error e
    | .abbrevIRI | .prefixName =>
      match expandIRITok tok src len st with
      | .ok (iri, st) => .ok (.named iri, st)
      | .error e => .error e
    | .nodeID =>
      .ok (.anonymous st.docId (rawExtract src (tok.start + 2) tok.stop), st)
    | _ => .error s!"expected individual, got {tokRepr src tok}"

private def parseNatRange (s : String) (start stop : Nat) : Nat := Id.run do
  let mut acc : Nat := 0
  let mut i := start
  while i < stop do
    acc := acc * 10 + ((byteAt s i).toNat - 0x30)
    i := i + 1
  return acc

private def parseNat : Parser Nat := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == .nat then
      .ok (parseNatRange src tok.start tok.stop, st)
    else
      .error s!"expected nonnegative integer, got {tokRepr src tok}"

private def parseLiteral : Parser Literal := fun src len st => do
  let (tok, st) ← nextTok src len st
  match tok.kind with
  | .str =>
    let raw := decodeStr src tok
    let (ptok?, st) ← peek src len st
    match ptok? with
    | some ptok =>
      if ptok.kind == .caret2 then
        let (_, st) ← nextTok src len st
        let (dt, st) ← parseIRI src len st
        return (⟨raw, dt⟩, st)
      else if ptok.kind == .langTag then
        let (_, st) ← nextTok src len st
        let lang := rawExtract src ptok.start ptok.stop
        return (⟨s!"{raw}@{lang}", rdfPlainLiteralIRI⟩, st)
      else
        return (⟨raw, xsdStringIRI⟩, st)
    | none => return (⟨raw, xsdStringIRI⟩, st)
  | _ => throw s!"expected string literal, got {tokRepr src tok}"

private def parseObjProp : Parser ObjectProperty := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kw == .kwObjectInverseOf then
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (r, st) ← parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.inverse r, st)
    else
      let (r, st) ← parseIRI src len st
      return (.named r, st)
  | none =>
    let (r, st) ← parseIRI src len st
    return (.named r, st)

private partial def skipBalanced : Parser Unit := do
  expectLParen
  let mut depth := 1
  while depth > 0 do
    let tok ← nextTok
    if tok.kind == .lparen then depth := depth + 1
    else if tok.kind == .rparen then depth := depth - 1

private partial def skipAnnotations : Parser Unit := do
  while ← peekIsKwTag .kwAnnotation do
    let _ ← nextTok
    skipBalanced

private partial def parseManyUntilRParen {α : Type} (p : Parser α) : Parser (List α) := do
  let mut acc : Array α := #[]
  while !(← peekIsRParen) do
    acc := acc.push (← p)
  expectRParen
  return acc.toList

private def parseAtLeastOne {α : Type} (what : String) (p : Parser α) : Parser (List α) := do
  let xs ← parseManyUntilRParen p
  if xs.isEmpty then throw s!"{what} requires at least 1 argument"
  return xs

private def parseAtLeastTwo {α : Type} (what : String) (p : Parser α) : Parser (List α) := do
  let xs ← parseManyUntilRParen p
  if xs.length < 2 then throw s!"{what} requires at least 2 arguments"
  return xs

/-! ### 4. Expressions, Declarations, Rules, and Axioms -/

private def foldDataIntersect : List DataRange → DataRange
  | [] => .datatype literalDatatype
  | [d] => d
  | d :: ds => .intersection d (foldDataIntersect ds)

private def foldDataUnite : List DataRange → DataRange
  | [] => .complement (.datatype literalDatatype)
  | [d] => d
  | d :: ds => .union d (foldDataUnite ds)

private def foldClassIntersect : List ClassExpr → ClassExpr
  | [] => .named thing
  | [c] => c
  | c :: cs => .intersection c (foldClassIntersect cs)

private def foldClassUnite : List ClassExpr → ClassExpr
  | [] => .named nothing
  | [c] => c
  | c :: cs => .union c (foldClassUnite cs)

private partial def parseDataRange : Parser DataRange := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    match tok.kw with
    | .kwDataIntersectionOf =>
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (ds, st) ← parseAtLeastTwo "DataIntersectionOf" parseDataRange src len st
      return (foldDataIntersect ds, st)
    | .kwDataUnionOf =>
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (ds, st) ← parseAtLeastTwo "DataUnionOf" parseDataRange src len st
      return (foldDataUnite ds, st)
    | .kwDataComplementOf =>
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (d, st) ← parseDataRange src len st
      let (_, st) ← expectRParen src len st
      return (.complement d, st)
    | .kwDataOneOf =>
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (ls, st) ← parseAtLeastOne "DataOneOf" parseLiteral src len st
      return (.oneOf ls, st)
    | .kwDatatypeRestriction =>
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (dt, st) ← parseIRI src len st
      let (fs, st) ← parseAtLeastOne "DatatypeRestriction" (do
        let f ← parseIRI
        let b ← parseLiteral
        return ⟨f, b⟩) src len st
      return (.restriction dt fs, st)
    | _ =>
      let (iri, st) ← parseIRI src len st
      return (.datatype iri, st)
  | none =>
    let (iri, st) ← parseIRI src len st
    return (.datatype iri, st)

private partial def parseClassExpr : Parser ClassExpr := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    match tok.kind with
    | .iri =>
      let (_, st) ← nextTok src len st
      let (iri, st) ← internSlice tok src len st
      return (.named iri, st)
    | .abbrevIRI | .prefixName =>
      let (_, st) ← nextTok src len st
      let (iri, st) ← expandIRITok tok src len st
      return (.named iri, st)
    | .keyword =>
      match tok.kw with
      | .kwObjectSomeValuesFrom =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (r, st) ← parseObjProp src len st
        let (c, st) ← parseClassExpr src len st
        let (_, st) ← expectRParen src len st
        return (.objectSome r c, st)
      | .kwObjectIntersectionOf =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (cs, st) ← parseAtLeastTwo "ObjectIntersectionOf" parseClassExpr src len st
        return (foldClassIntersect cs, st)
      | .kwObjectAllValuesFrom =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (r, st) ← parseObjProp src len st
        let (c, st) ← parseClassExpr src len st
        let (_, st) ← expectRParen src len st
        return (.objectAll r c, st)
      | .kwObjectUnionOf =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (cs, st) ← parseAtLeastTwo "ObjectUnionOf" parseClassExpr src len st
        return (foldClassUnite cs, st)
      | .kwObjectComplementOf =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (c, st) ← parseClassExpr src len st
        let (_, st) ← expectRParen src len st
        return (.complement c, st)
      | .kwObjectOneOf =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (inds, st) ← parseAtLeastOne "ObjectOneOf" parseIndividual src len st
        return (.oneOf inds, st)
      | .kwObjectHasValue =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (r, st) ← parseObjProp src len st
        let (a, st) ← parseIndividual src len st
        let (_, st) ← expectRParen src len st
        return (.objectValue r a, st)
      | .kwObjectHasSelf =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (r, st) ← parseObjProp src len st
        let (_, st) ← expectRParen src len st
        return (.objectSelf r, st)
      | .kwObjectMinCardinality =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (n, st) ← parseNat src len st
        let (r, st) ← parseObjProp src len st
        let (isRP, st) ← peekIsRParen src len st
        let (c, st) ← if isRP then pure (.named thing, st) else parseClassExpr src len st
        let (_, st) ← expectRParen src len st
        return (.objectMin n r c, st)
      | .kwObjectMaxCardinality =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (n, st) ← parseNat src len st
        let (r, st) ← parseObjProp src len st
        let (isRP, st) ← peekIsRParen src len st
        let (c, st) ← if isRP then pure (.named thing, st) else parseClassExpr src len st
        let (_, st) ← expectRParen src len st
        return (.objectMax n r c, st)
      | .kwObjectExactCardinality =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (n, st) ← parseNat src len st
        let (r, st) ← parseObjProp src len st
        let (isRP, st) ← peekIsRParen src len st
        let (c, st) ← if isRP then pure (.named thing, st) else parseClassExpr src len st
        let (_, st) ← expectRParen src len st
        return (.objectExact n r c, st)
      | .kwDataSomeValuesFrom =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (dp, st) ← parseIRI src len st
        let (d, st) ← parseDataRange src len st
        let (_, st) ← expectRParen src len st
        return (.dataSome dp d, st)
      | .kwDataAllValuesFrom =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (dp, st) ← parseIRI src len st
        let (d, st) ← parseDataRange src len st
        let (_, st) ← expectRParen src len st
        return (.dataAll dp d, st)
      | .kwDataHasValue =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (dp, st) ← parseIRI src len st
        let (l, st) ← parseLiteral src len st
        let (_, st) ← expectRParen src len st
        return (.dataValue dp l, st)
      | .kwDataMinCardinality =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (n, st) ← parseNat src len st
        let (dp, st) ← parseIRI src len st
        let (isRP, st) ← peekIsRParen src len st
        let (d, st) ← if isRP then pure (.datatype literalDatatype, st)
          else parseDataRange src len st
        let (_, st) ← expectRParen src len st
        return (.dataMin n dp d, st)
      | .kwDataMaxCardinality =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (n, st) ← parseNat src len st
        let (dp, st) ← parseIRI src len st
        let (isRP, st) ← peekIsRParen src len st
        let (d, st) ← if isRP then pure (.datatype literalDatatype, st)
          else parseDataRange src len st
        let (_, st) ← expectRParen src len st
        return (.dataMax n dp d, st)
      | .kwDataExactCardinality =>
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (n, st) ← parseNat src len st
        let (dp, st) ← parseIRI src len st
        let (isRP, st) ← peekIsRParen src len st
        let (d, st) ← if isRP then pure (.datatype literalDatatype, st)
          else parseDataRange src len st
        let (_, st) ← expectRParen src len st
        return (.dataExact n dp d, st)
      | _ =>
        throw s!"expected class expression, got {tokRepr src tok}"
    | _ =>
      throw s!"expected class expression, got {tokRepr src tok}"
  | none =>
    throw "unexpected end of Functional Syntax input"

private def parseAnnotationSubject : Parser AnnotationSubject := fun src len st => do
  let (tok, st) ← nextTok src len st
  match tok.kind with
  | .iri =>
    let (iri, st) ← internSlice tok src len st
    return (.iri iri, st)
  | .abbrevIRI | .prefixName =>
    let (iri, st) ← expandIRITok tok src len st
    return (.iri iri, st)
  | .nodeID =>
    return (.anonymous st.docId (rawExtract src (tok.start + 2) tok.stop), st)
  | _ => throw s!"expected annotation subject (IRI or anonymous individual), got {tokRepr src tok}"

private def parseAnnotationValue : Parser AnnotationValue := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kind == .str then
      let (l, st) ← parseLiteral src len st
      return (.literal l, st)
  | none => pure ()
  let (tok, st) ← nextTok src len st
  match tok.kind with
  | .iri =>
    let (iri, st) ← internSlice tok src len st
    return (.iri iri, st)
  | .abbrevIRI | .prefixName =>
    let (iri, st) ← expandIRITok tok src len st
    return (.iri iri, st)
  | .nodeID =>
    return (.anonymous st.docId (rawExtract src (tok.start + 2) tok.stop), st)
  | _ =>
    throw s!"expected annotation value (IRI, anonymous individual, or literal), got {tokRepr src tok}"

private def parseEntityDecl : Parser EntityDecl := fun src len st => do
  let (_, st) ← expectLParen src len st
  let (_, st) ← skipAnnotations src len st
  let (tok, st) ← nextTok src len st
  let kind ← match tok.kw with
    | .kwClass => pure EntityKind.cls
    | .kwObjectProperty => pure EntityKind.objectProperty
    | .kwNamedIndividual => pure EntityKind.namedIndividual
    | .kwAnnotationProperty => pure EntityKind.annotationProperty
    | .kwDataProperty => pure EntityKind.dataProperty
    | .kwDatatype => pure EntityKind.datatype
    | _ =>
      throw s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr src tok}"
  let (_, st) ← expectLParen src len st
  let (iri, st) ← parseIRI src len st
  let (_, st) ← expectRParen src len st
  let (_, st) ← expectRParen src len st
  return (⟨kind, iri⟩, st)

private def parseSWRLIArg : Parser SWRL.IArg := do
  if ← peekIsKwTag .kwVariable then
    let _ ← nextTok; expectLParen
    let v ← parseIRI
    expectRParen
    return .var v
  else
    return .ind (← parseIndividual)

private def parseSWRLDArg : Parser SWRL.DArg := do
  if ← peekIsKwTag .kwVariable then
    let _ ← nextTok; expectLParen
    let v ← parseIRI
    expectRParen
    return .var v
  else
    return .lit (← parseLiteral)

private def parseSWRLAtom : Parser SWRL.SWRLAtom := fun src len st => do
  let (tok, st) ← nextTok src len st
  match tok.kw with
  | .kwClassAtom =>
    let (_, st) ← expectLParen src len st
    let (c, st) ← parseClassExpr src len st
    let (a, st) ← parseSWRLIArg src len st
    let (_, st) ← expectRParen src len st
    return (.classAtom c a, st)
  | .kwDataRangeAtom =>
    let (_, st) ← expectLParen src len st
    let (dr, st) ← parseDataRange src len st
    let (a, st) ← parseSWRLDArg src len st
    let (_, st) ← expectRParen src len st
    return (.dataRangeAtom dr a, st)
  | .kwObjectPropertyAtom =>
    let (_, st) ← expectLParen src len st
    let (r, st) ← parseObjProp src len st
    let (a1, st) ← parseSWRLIArg src len st
    let (a2, st) ← parseSWRLIArg src len st
    let (_, st) ← expectRParen src len st
    return (.objectPropertyAtom r a1 a2, st)
  | .kwDataPropertyAtom =>
    let (_, st) ← expectLParen src len st
    let (p, st) ← parseIRI src len st
    let (a1, st) ← parseSWRLIArg src len st
    let (a2, st) ← parseSWRLDArg src len st
    let (_, st) ← expectRParen src len st
    return (.dataPropertyAtom p a1 a2, st)
  | .kwSameIndividualAtom =>
    let (_, st) ← expectLParen src len st
    let (a1, st) ← parseSWRLIArg src len st
    let (a2, st) ← parseSWRLIArg src len st
    let (_, st) ← expectRParen src len st
    return (.sameIndividualAtom a1 a2, st)
  | .kwDifferentIndividualsAtom =>
    let (_, st) ← expectLParen src len st
    let (a1, st) ← parseSWRLIArg src len st
    let (a2, st) ← parseSWRLIArg src len st
    let (_, st) ← expectRParen src len st
    return (.differentIndividualsAtom a1 a2, st)
  | .kwBuiltInAtom =>
    let (_, st) ← expectLParen src len st
    let (b, st) ← parseIRI src len st
    let (args, st) ← parseManyUntilRParen parseSWRLDArg src len st
    return (.builtinAtom b args, st)
  | _ =>
    throw s!"expected SWRL atom keyword, got {tokRepr src tok}"

private def parseSWRLRule : Parser SWRL.SWRLRule := fun src len st => do
  let (_, st) ← expectLParen src len st
  let (_, st) ← skipAnnotations src len st
  let (btok, st) ← nextTok src len st
  if btok.kw != .kwBody then
    throw s!"expected 'Body' in DLSafeRule, got {tokRepr src btok}"
  let (_, st) ← expectLParen src len st
  let (body, st) ← parseManyUntilRParen parseSWRLAtom src len st
  let (htok, st) ← nextTok src len st
  if htok.kw != .kwHead then
    throw s!"expected 'Head' in DLSafeRule, got {tokRepr src htok}"
  let (_, st) ← expectLParen src len st
  let (head, st) ← parseManyUntilRParen parseSWRLAtom src len st
  let (_, st) ← expectRParen src len st
  return ({ body, head }, st)

private inductive ParsedItem where
  | logical (ax : Axiom)
  | decl (d : EntityDecl)
  | annot (a : AnnotationAxiom)
  | rule (r : SWRL.SWRLRule)
  | ontAnnot

private partial def parseItem : Parser ParsedItem := fun src len st => do
  let (tok, st) ← nextTok src len st
  match tok.kw with
  | .kwSubClassOf =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (a, st) ← parseClassExpr src len st
    let (b, st) ← parseClassExpr src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.subClassOf a b), st)
  | .kwDeclaration =>
    let (d, st) ← parseEntityDecl src len st
    return (.decl d, st)
  | .kwAnnotationAssertion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (prop, st) ← parseIRI src len st
    let (subj, st) ← parseAnnotationSubject src len st
    let (val, st) ← parseAnnotationValue src len st
    let (_, st) ← expectRParen src len st
    return (.annot (.assertion prop subj val), st)
  | .kwEquivalentClasses =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (cs, st) ← parseAtLeastTwo "EquivalentClasses" parseClassExpr src len st
    return (.logical (.equivalentClasses cs), st)
  | .kwDisjointClasses =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (cs, st) ← parseAtLeastTwo "DisjointClasses" parseClassExpr src len st
    return (.logical (.disjointClasses cs), st)
  | .kwClassAssertion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (c, st) ← parseClassExpr src len st
    let (a, st) ← parseIndividual src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.classAssertion c a), st)
  | .kwObjectPropertyAssertion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (a, st) ← parseIndividual src len st
    let (b, st) ← parseIndividual src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.objectAssertion r a b), st)
  | .kwDataPropertyAssertion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (dp, st) ← parseIRI src len st
    let (a, st) ← parseIndividual src len st
    let (l, st) ← parseLiteral src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.dataAssertion dp a l), st)
  | .kwAnnotation =>
    let (_, st) ← skipBalanced src len st
    return (.ontAnnot, st)
  | .kwSubObjectPropertyOf =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (isChain, st) ← peekIsKwTag .kwObjectPropertyChain src len st
    if isChain then
      let (_, st) ← nextTok src len st
      let (_, st) ← expectLParen src len st
      let (rs, st) ← parseAtLeastTwo "ObjectPropertyChain" parseObjProp src len st
      let (sup, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.subObjectPropertyChain rs sup), st)
    else
      let (r, st) ← parseObjProp src len st
      let (s', st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.subObjectProperty r s'), st)
  | .kwObjectPropertyDomain =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (c, st) ← parseClassExpr src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.objectPropertyDomain r c), st)
  | .kwObjectPropertyRange =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (c, st) ← parseClassExpr src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.objectPropertyRange r c), st)
  | .kwSubAnnotationPropertyOf =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (sub, st) ← parseIRI src len st
    let (sup, st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.annot (.subProperty sub sup), st)
  | .kwAnnotationPropertyDomain =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (prop, st) ← parseIRI src len st
    let (dom, st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.annot (.domain prop dom), st)
  | .kwAnnotationPropertyRange =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (prop, st) ← parseIRI src len st
    let (rng, st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.annot (.range prop rng), st)
  | .kwDisjointUnion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (h, st) ← parseIRI src len st
    let (cs, st) ← parseAtLeastTwo "DisjointUnion" parseClassExpr src len st
    return (.logical (.disjointUnion h cs), st)
  | .kwEquivalentObjectProperties =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (rs, st) ← parseAtLeastTwo "EquivalentObjectProperties" parseObjProp src len st
    return (.logical (.equivalentObjectProperties rs), st)
  | .kwDisjointObjectProperties =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (rs, st) ← parseAtLeastTwo "DisjointObjectProperties" parseObjProp src len st
    return (.logical (.disjointObjectProperties rs), st)
  | .kwInverseObjectProperties =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (s', st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.inverseObjectProperties r s'), st)
  | .kwFunctionalObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.functionalObjectProperty r), st)
  | .kwInverseFunctionalObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.inverseFunctionalObjectProperty r), st)
  | .kwReflexiveObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.reflexiveObjectProperty r), st)
  | .kwIrreflexiveObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.irreflexiveObjectProperty r), st)
  | .kwSymmetricObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.symmetricObjectProperty r), st)
  | .kwAsymmetricObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.asymmetricObjectProperty r), st)
  | .kwTransitiveObjectProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.transitiveObjectProperty r), st)
  | .kwSubDataPropertyOf =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseIRI src len st
    let (s', st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.subDataProperty r s'), st)
  | .kwEquivalentDataProperties =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (ds, st) ← parseAtLeastTwo "EquivalentDataProperties" parseIRI src len st
    return (.logical (.equivalentDataProperties ds), st)
  | .kwDisjointDataProperties =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (ds, st) ← parseAtLeastTwo "DisjointDataProperties" parseIRI src len st
    return (.logical (.disjointDataProperties ds), st)
  | .kwDataPropertyDomain =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (dp, st) ← parseIRI src len st
    let (c, st) ← parseClassExpr src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.dataPropertyDomain dp c), st)
  | .kwDataPropertyRange =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (dp, st) ← parseIRI src len st
    let (d, st) ← parseDataRange src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.dataPropertyRange dp d), st)
  | .kwFunctionalDataProperty =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (dp, st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.functionalDataProperty dp), st)
  | .kwDatatypeDefinition =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (dt, st) ← parseIRI src len st
    let (d, st) ← parseDataRange src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.datatypeDefinition dt d), st)
  | .kwHasKey =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (c, st) ← parseClassExpr src len st
    let (_, st) ← expectLParen src len st
    let (os, st) ← parseManyUntilRParen parseObjProp src len st
    let (_, st) ← expectLParen src len st
    let (ds, st) ← parseManyUntilRParen parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.hasKey c os ds), st)
  | .kwSameIndividual =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (inds, st) ← parseAtLeastTwo "SameIndividual" parseIndividual src len st
    return (.logical (.sameIndividuals inds), st)
  | .kwDifferentIndividuals =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (inds, st) ← parseAtLeastTwo "DifferentIndividuals" parseIndividual src len st
    return (.logical (.differentIndividuals inds), st)
  | .kwNegativeObjectPropertyAssertion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (r, st) ← parseObjProp src len st
    let (a, st) ← parseIndividual src len st
    let (b, st) ← parseIndividual src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.negativeObjectAssertion r a b), st)
  | .kwNegativeDataPropertyAssertion =>
    let (_, st) ← expectLParen src len st
    let (_, st) ← skipAnnotations src len st
    let (dp, st) ← parseIRI src len st
    let (a, st) ← parseIndividual src len st
    let (l, st) ← parseLiteral src len st
    let (_, st) ← expectRParen src len st
    return (.logical (.negativeDataAssertion dp a l), st)
  | .kwDLSafeRule =>
    let (r, st) ← parseSWRLRule src len st
    return (.rule r, st)
  | _ =>
    throw s!"expected axiom keyword, got {tokRepr src tok}"

/-- Extension E1: add `pfx := iri`, shadowing any previous binding (including standard
    prefixes); clears expansion caches so subsequent lookups see the new IRI. -/
private def addPrefix (pfx : String) (iri : IRI) : Parser Unit := fun _ _ st =>
  let { pos, peeked, prefixes, prefixIndex, expanded := _, iriPool, iriSlicePool,
        expandedSlice := _, iriBudget, docId } := st
  let prefixIndex := prefixIndex.insert pfx iri
  .ok ((), { pos, peeked, prefixes := (pfx, iri) :: prefixes, prefixIndex, expanded := {},
             iriPool, iriSlicePool, expandedSlice := {}, iriBudget, docId })

private def parsePrefixDecls : Parser Unit := fun src len st => do
  let mut st := st
  while true do
    let (isPfx, st1) ← peekIsKwTag .kwPrefix src len st
    if !isPfx then return ((), st1)
    let (_, st1) ← nextTok src len st1
    let (_, st1) ← expectLParen src len st1
    let (pfxTok, st1) ← nextTok src len st1
    let pfx ← match pfxTok.kind with
      | .prefixName =>
        pure (rawExtract src pfxTok.start (pfxTok.stop - 1))
      | _ => throw s!"expected prefix name ending with ':', got {tokRepr src pfxTok}"
    let (eqTok, st1) ← nextTok src len st1
    if eqTok.kind != .eq then
      throw s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}"
    let (iriTok, st1) ← nextTok src len st1
    let (iri, st1) ← match iriTok.kind with
      | .iri => internSlice iriTok src len st1
      | _ => throw s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
    let (_, st1) ← expectRParen src len st1
    let (_, st1) ← addPrefix pfx iri src len st1
    st := st1
  return ((), st)

private def parseOptionalHeaderIRI : Parser (Option IRI) := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    match tok.kind with
    | .iri =>
      let (_, st) ← nextTok src len st
      let (iri, st) ← internSlice tok src len st
      return (some iri, st)
    | .abbrevIRI | .prefixName =>
      let (_, st) ← nextTok src len st
      let (iri, st) ← expandIRITok tok src len st
      return (some iri, st)
    | _ => return (none, st)
  | none => return (none, st)

/-! ### 5. Parallel Top-Level Body Parsing (Stage 2) -/

private def parallelMinBytes : Nat := 1024 * 1024 -- 1 MiB
private def maxParallelChunks : Nat := 16

private structure ChunkResult where
  imps : Array IRI
  decls : Array EntityDecl
  annots : Array AnnotationAxiom
  axioms : Array Axiom
  rules : Array SWRL.SWRLRule
  /-- `iriBudget` at the end of the chunk. -/
  iriLeft : Nat

/-- Allocation-free tail-recursive scan from `bodyStart` to the matching closing `)` of
    `Ontology(...)` (depth 0), skipping `<IRI>`s, string literals (with `\"`/`\\` escapes),
    `# ... (\n|\r)` comments, and E2 word tokens. Records split offsets right after top-level
    `)` tokens (depth returning from 1 to 0) approximately every `chunkBytes`. Returns
    `some (splits, bodyEnd)` or `none` if EOF or a malformed string/IRI is reached before `)`. -/
private partial def scanChunkBoundaries (s : String) (len bodyStart chunkBytes : Nat) :
    Option (Array Nat × Nat) :=
  go bodyStart 0 (bodyStart + chunkBytes) #[]
where
  skipIRI (p : Nat) : Nat :=
    if p >= len then p
    else if byteAt s p == 0x3E then p + 1
    else skipIRI (p + 1)
  skipStr (p : Nat) : Option Nat :=
    if p >= len then none
    else
      let bi := byteAt s p
      if bi == 0x22 then some (p + 1)
      else if bi == 0x5C then
        if p + 1 < len then
          let b2 := byteAt s (p + 1)
          if b2 == 0x22 || b2 == 0x5C then skipStr (p + 2)
          else none
        else none
      else skipStr (p + 1)
  skipComment (p : Nat) : Nat :=
    if p >= len then p
    else
      let b := byteAt s p
      if b == 0x0A || b == 0x0D then p + 1
      else skipComment (p + 1)
  skipWord (p : Nat) : Nat :=
    if p >= len then p
    else if wordByteClass (byteAt s p) != 0 then skipWord (p + 1)
    else p
  go (p depth nextTarget : Nat) (splits : Array Nat) : Option (Array Nat × Nat) :=
    if p >= len then none
    else
      let b := byteAt s p
      if b == 0x3C then -- '<'
        let p' := skipIRI (p + 1)
        if p' >= len && (p' == 0 || byteAt s (p' - 1) != 0x3E) then none
        else go p' depth nextTarget splits
      else if b == 0x28 then -- '('
        go (p + 1) (depth + 1) nextTarget splits
      else if b == 0x29 then -- ')'
        if depth == 0 then some (splits, p)
        else
          let d' := depth - 1
          let p' := p + 1
          if d' == 0 && p' >= nextTarget then
            go p' d' (p' + chunkBytes) (splits.push p')
          else
            go p' d' nextTarget splits
      else if isAsciiWS b then
        go (p + 1) depth nextTarget splits
      else if b == 0x22 then -- '"'
        match skipStr (p + 1) with
        | some p' => go p' depth nextTarget splits
        | none => none
      else if b == 0x23 then -- '#'
        go (skipComment (p + 1)) depth nextTarget splits
      else if wordByteClass b != 0 then
        go (skipWord (p + 1)) depth nextTarget splits
      else
        go (p + 1) depth nextTarget splits

/-- Parse all top-level items (`Import` or `parseItem`) within byte slice `[lo, hi)`. -/
private def parseBodyChunk (input : String) (docId : String) (prefixes : PrefixMap)
    (prefixIndex : Std.HashMap String IRI) (iriBudget : Nat) (lo hi : Nat) :
    Except String ChunkResult := do
  let initState : ParseState := {
    pos := lo
    prefixes := prefixes
    prefixIndex := prefixIndex
    iriBudget := iriBudget
    docId := docId
  }
  let (res, st) ← (do
    let mut imps : Array IRI := #[]
    let mut decls : Array EntityDecl := #[]
    let mut annots : Array AnnotationAxiom := #[]
    let mut axioms : Array Axiom := #[]
    let mut rules : Array SWRL.SWRLRule := #[]
    while (← peek).isSome do
      if ← peekIsKwTag .kwImport then
        let _ ← nextTok
        expectLParen
        let target ← parseIRI
        expectRParen
        imps := imps.push target
      else
        match ← parseItem with
        | .logical ax => axioms := axioms.push ax
        | .decl d => decls := decls.push d
        | .annot a => annots := annots.push a
        | .rule r => rules := rules.push r
        | .ontAnnot => pure ()
    return ({ imps, decls, annots, axioms, rules, iriLeft := 0 } : ChunkResult)
  ) input hi initState
  return { res with iriLeft := st.iriBudget }

private def concatChunksToList {α : Type} (chunks : Array ChunkResult)
    (proj : ChunkResult → Array α) : List α :=
  chunks.foldr (fun c acc => (proj c).foldr List.cons acc) []

/-! ### 6. Public Entry Point -/

/-- Internal entry point with configurable parallel-splitting thresholds (`minBytes` and
    `minChunkBytes`), used by `parseDocumentWithId` and by small-document split tests. -/
def parseDocumentWithIdWith (docId : String) (input : String) (numWorkers : Nat := 4)
    (minBytes : Nat := parallelMinBytes) (minChunkBytes : Nat := 512 * 1024) :
    Except String ParsedDocument := do
  let len := input.utf8ByteSize
  let initState : ParseState := {
    docId := docId
    prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
    iriBudget := iriExpansionBudget len
  }
  let ((ontIRI, verIRI), stHdr) ← (do
    parsePrefixDecls
    let hdr ← nextTok
    if hdr.kw != KwTag.kwOntology then
      throw s!"expected 'Ontology', got {tokRepr input hdr}"
    expectLParen
    let ontIRI ← parseOptionalHeaderIRI
    let verIRI ← if ontIRI.isSome then parseOptionalHeaderIRI else pure none
    return (ontIRI, verIRI)
  ) input len initState
  let bodyStart := stHdr.pos
  let remaining := len - bodyStart
  let maxChunks := min numWorkers maxParallelChunks
  -- Parallel path for large document bodies (>= minBytes)
  if maxChunks >= 2 && remaining >= minBytes then
    let targetChunks := max 1 (min maxChunks (remaining / max 1 minChunkBytes))
    let chunkBytes := max 1 (remaining / targetChunks)
    if let some (splits, bodyEnd) := scanChunkBoundaries input len bodyStart chunkBytes then
      if !splits.isEmpty then
        let prefixes := stHdr.prefixes
        let prefixIndex := stHdr.prefixIndex
        let mut ranges : Array (Nat × Nat) := Array.mkEmpty (splits.size + 1)
        let mut cur := bodyStart
        for sp in splits do
          if sp > cur then
            ranges := ranges.push (cur, sp)
            cur := sp
        if bodyEnd > cur then
          ranges := ranges.push (cur, bodyEnd)
        if ranges.size >= 2 then
          let tasks := ranges.map fun (lo, hi) =>
            Task.spawn fun () =>
              parseBodyChunk input docId prefixes prefixIndex stHdr.iriBudget lo hi
          let mut chunkResults : Array ChunkResult := Array.mkEmpty tasks.size
          -- Each chunk starts with its own expansion cache; if the chunks together exceed
          -- the budget (or any chunk fails), fall back to sequential parsing for exact
          -- shared-cache budget accounting and error reporting.
          let mut iriUsed := 0
          let mut okAll := true
          for t in tasks do
            match t.get with
            | .ok r =>
              iriUsed := iriUsed + (stHdr.iriBudget - r.iriLeft)
              chunkResults := chunkResults.push r
            | .error _ =>
              okAll := false
          if okAll && iriUsed <= stHdr.iriBudget then
            match scanNext input len (bodyEnd + 1) with
            | .error e => throw e
            | .ok (some _) => throw "trailing tokens after Ontology(...)"
            | .ok none =>
              return {
                prefixes := prefixes
                ontologyIRI := ontIRI
                versionIRI := verIRI
                imports := concatChunksToList chunkResults (·.imps)
                declarations := concatChunksToList chunkResults (·.decls)
                annotationAxioms := concatChunksToList chunkResults (·.annots)
                ontology := concatChunksToList chunkResults (·.axioms)
                rules := concatChunksToList chunkResults (·.rules)
              }
  -- Sequential path (small documents, cross-chunk budget fallback, or unbalanced bodies)
  let ((imps, decls, annots, ont, rules), st) ← (do
    let mut imps : Array IRI := #[]
    let mut decls : Array EntityDecl := #[]
    let mut annots : Array AnnotationAxiom := #[]
    let mut axioms : Array Axiom := #[]
    let mut rules : Array SWRL.SWRLRule := #[]
    while !(← peekIsRParen) do
      if ← peekIsKwTag .kwImport then
        let _ ← nextTok
        expectLParen
        let target ← parseIRI
        expectRParen
        imps := imps.push target
      else
        match ← parseItem with
        | .logical ax => axioms := axioms.push ax
        | .decl d => decls := decls.push d
        | .annot a => annots := annots.push a
        | .rule r => rules := rules.push r
        | .ontAnnot => pure ()
    expectRParen
    return (imps.toList, decls.toList, annots.toList, axioms.toList, rules.toList)
  ) input len stHdr
  match scanNext input len st.pos with
  | .error e => throw e
  | .ok (some _) => throw "trailing tokens after Ontology(...)"
  | .ok none =>
    return {
      prefixes := st.prefixes
      ontologyIRI := ontIRI
      versionIRI := verIRI
      imports := imps
      declarations := decls
      annotationAxioms := annots
      ontology := ont
      rules := rules
    }

/-- Byte-level drop-in replacement for `FunctionalSyntax.parseDocumentWithId`.
    When `numWorkers >= 2` and the ontology body is at least 1 MiB, top-level items are
    parsed in parallel across up to `min numWorkers 16` chunks via `Task.spawn`. -/
def parseDocumentWithId (docId : String) (input : String) (numWorkers : Nat := 4) :
    Except String ParsedDocument :=
  parseDocumentWithIdWith docId input numWorkers parallelMinBytes (512 * 1024)

/-- Byte-level drop-in replacement for `FunctionalSyntax.parseDocument`. -/
def parseDocument (input : String) : Except String ParsedDocument :=
  parseDocumentWithId "doc:0" input

end Sabrina.OWL2.FunctionalSyntaxFast
