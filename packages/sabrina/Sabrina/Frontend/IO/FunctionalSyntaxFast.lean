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

@[inline] def isDelimiterByte (b : UInt8) : Bool :=
  b == 0x3D || b == 0x28 || b == 0x29 || b == 0x3C ||
  b == 0x3E || b == 0x40 || b == 0x5E

@[inline] def isAsciiAlphaByte (b : UInt8) : Bool :=
  (b >= 0x61 && b <= 0x7A) || (b >= 0x41 && b <= 0x5A)

@[inline] def isAsciiDigitByte (b : UInt8) : Bool :=
  b >= 0x30 && b <= 0x39

@[inline] def isSchemeContByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == 0x2B || b == 0x2D || b == 0x2E

@[inline] def isAsciiIRICharByte (b : UInt8) : Bool :=
  b > 0x20 && b != 0x3C && b != 0x3E && b != 0x22 &&
  b != 0x7B && b != 0x7D && b != 0x7C && b != 0x5E && b != 0x60 && b != 0x5C

/-- ASCII bytes permitted in E2 local names / word tokens (all XML chars < 0x80 except WS,
    W3C delimiters `= ( ) < > @ ^`, `"`, and `#`). -/
@[inline] def isAsciiE2LocalByte (b : UInt8) : Bool :=
  b >= 0x21 && b != 0x22 && b != 0x23 && b != 0x28 && b != 0x29 &&
  b != 0x3C && b != 0x3D && b != 0x3E && b != 0x40 && b != 0x5E

@[inline] def isAsciiPNCharsByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == 0x5F || b == 0x2D

@[inline] def isLangTagByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == 0x2D

/-- 256-byte lookup table for `<IRI>` scanning:
    `0` = invalid ASCII, `1` = valid ASCII IRI char, `2` = `>`, `3` = non-ASCII (`>= 0x80`). -/
def iriByteTab : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i =>
    let b := UInt8.ofNat i.val
    if b >= 0x80 then 3
    else if b == 0x3E then 2
    else if isAsciiIRICharByte b then 1
    else 0)

private theorem iriByteTab_size : iriByteTab.size = 256 := by
  simp [iriByteTab, ByteArray.size]

@[inline] def iriByteClass (b : UInt8) : UInt8 :=
  iriByteTab.uget b.toUSize (by rw [iriByteTab_size, UInt8.toNat_toUSize]; exact b.toNat_lt)

/-- 256-byte lookup table for E2 word scanning:
    `0` = non-E2 ASCII, `1` = E2 ASCII char (not `:`), `2` = `:`, `3` = non-ASCII (`>= 0x80`). -/
def wordByteTab : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i =>
    let b := UInt8.ofNat i.val
    if b >= 0x80 then 3
    else if b == 0x3A then 2
    else if isAsciiE2LocalByte b then 1
    else 0)

private theorem wordByteTab_size : wordByteTab.size = 256 := by
  simp [wordByteTab, ByteArray.size]

@[inline] def wordByteClass (b : UInt8) : UInt8 :=
  wordByteTab.uget b.toUSize (by rw [wordByteTab_size, UInt8.toNat_toUSize]; exact b.toNat_lt)

/-- 256-byte lookup table for W3C §2.2 Step 6 boundaries:
    `1` iff W3C whitespace, `#`, or a W3C delimiter (`= ( ) < > @ ^`). -/
def boundaryByteTab : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i =>
    let b := UInt8.ofNat i.val
    if isAsciiWS b || b == 0x23 || isDelimiterByte b then 1 else 0)

private theorem boundaryByteTab_size : boundaryByteTab.size = 256 := by
  simp [boundaryByteTab, ByteArray.size]

@[inline] def isBoundaryByte (b : UInt8) : Bool :=
  boundaryByteTab.uget b.toUSize (by rw [boundaryByteTab_size, UInt8.toNat_toUSize]; exact b.toNat_lt) == 1

/-- W3C §2.2 Step 6 boundary check after a non-delimiter-ending terminal:
    EOF, W3C whitespace, `#`, or a W3C delimiter (`= ( ) < > @ ^`). -/
@[inline] def isBoundaryAt (s : String) (len p : Nat) : Bool :=
  if p >= len then true
  else isBoundaryByte (byteAt s p)

private theorem rawNext_gt (s : String) (p : Nat) :
    p < (String.Pos.Raw.next s ⟨p⟩).byteIdx :=
  String.Pos.Raw.lt_next s ⟨p⟩

/-- Zero-allocation byte-range equality against a literal string, using statically bounded
    `getUTF8Byte` (no `Id.run`, no per-byte bounds checks). -/
@[inline] def rangeEqLitGo (s : String) (p : Nat) (lit : String) (k n : Nat)
    (hs : p + (n - k) ≤ s.utf8ByteSize) (hl : n ≤ lit.utf8ByteSize) : Bool :=
  if hlt : k < n then
    if s.getUTF8Byte ⟨p⟩ (show p < s.utf8ByteSize by omega) !=
       lit.getUTF8Byte ⟨k⟩ (show k < lit.utf8ByteSize by omega) then false
    else rangeEqLitGo s (p + 1) lit (k + 1) n (by omega) hl
  else true
termination_by n - k

@[inline] def rangeEqLitFast (s : String) (start stop : Nat) (lit : String) : Bool :=
  let n := stop - start
  if n != lit.utf8ByteSize then false
  else if hs : start + n ≤ s.utf8ByteSize then
    if hl : n ≤ lit.utf8ByteSize then
      rangeEqLitGo s start lit 0 n (by simpa using hs) hl
    else false
  else false

/-- Check SPARQL `PN_PREFIX` on `[start, stop)`. -/
def isPNPrefixRange (s : String) (start stop : Nat) : Bool :=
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
          go (String.Pos.Raw.next s ⟨p⟩).byteIdx false
        else false
    else !lastDot
  termination_by stop - p
  decreasing_by
    all_goals (try have := rawNext_gt s p); omega

def allDigitsRangeGo (s : String) (i stop : Nat) : Bool :=
  if _ : i < stop then
    if isAsciiDigitByte (byteAt s i) then allDigitsRangeGo s (i + 1) stop
    else false
  else true
termination_by stop - i

@[inline] def allDigitsRange (s : String) (start stop : Nat) : Bool :=
  start < stop && allDigitsRangeGo s start stop

mutual
/-- Tail-recursive loop for `skipWSAndCommentsOFN`. -/
def skipWSAndCommentsOFNLoop (s : String) (len p : Nat) : Nat :=
  if _ : p < len then
    let b := byteAt s p
    if isAsciiWS b then skipWSAndCommentsOFNLoop s len (p + 1)
    else if b == 0x23 then skipCommentOFNLoop s len (p + 1)
    else p
  else p
termination_by len - p

def skipCommentOFNLoop (s : String) (len p : Nat) : Nat :=
  if _ : p < len then
    let b := byteAt s p
    if b < 0x80 then
      if b == 0x0A || b == 0x0D then skipWSAndCommentsOFNLoop s len (p + 1)
      else if b >= 0x20 || b == 0x09 then skipCommentOFNLoop s len (p + 1)
      else len + 1
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isXMLChar ch then skipCommentOFNLoop s len (String.Pos.Raw.next s ⟨p⟩).byteIdx
      else len + 1
  else p
termination_by len - p
decreasing_by
  all_goals (try have := rawNext_gt s p); omega
end

/-- Skip W3C §2.2 whitespace (` `, `\t`, `\n`, `\r`) and `#` comments terminated by `\n`, `\r`,
    or EOF. Returns an unboxed byte offset (`≤ len`), or `len + 1` as a sentinel if a non-XML
    character was encountered inside a comment (zero `Except` allocation on the hot path).
    Inlines 0- and 1-byte ASCII whitespace so `scanNext` avoids a call on typical token gaps. -/
@[inline] def skipWSAndCommentsOFN (s : String) (len p : Nat) : Nat :=
  if p < len then
    let b := byteAt s p
    if isAsciiWS b then
      let p1 := p + 1
      if p1 < len then
        let b1 := byteAt s p1
        if isAsciiWS b1 then skipWSAndCommentsOFNLoop s len (p1 + 1)
        else if b1 == 0x23 then skipCommentOFNLoop s len (p1 + 1)
        else p1
      else p1
    else if b == 0x23 then skipCommentOFNLoop s len (p + 1)
    else p
  else p

theorem skipWSAndCommentsOFN_eq_loop (s : String) (len p : Nat) :
    skipWSAndCommentsOFN s len p = skipWSAndCommentsOFNLoop s len p := by
  unfold skipWSAndCommentsOFN
  conv => rhs; rw [skipWSAndCommentsOFNLoop]
  split
  · dsimp only
    split
    · conv => rhs; rw [skipWSAndCommentsOFNLoop]
      split <;> simp_all
    · simp_all
  · simp_all

private theorem skipWSAndCommentsOFNLoop_ge (s : String) (len p : Nat) :
    p ≤ skipWSAndCommentsOFNLoop s len p ∧
    p ≤ skipCommentOFNLoop s len p := by
  suffices ∀ n p, len - p ≤ n →
      p ≤ skipWSAndCommentsOFNLoop s len p ∧ p ≤ skipCommentOFNLoop s len p from
    this (len - p) p (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro p hp
    have hge : ¬ p < len := by omega
    constructor
    · rw [skipWSAndCommentsOFNLoop]; simp [hge]
    · rw [skipCommentOFNLoop]; simp [hge]
  | succ n ih =>
    intro p hp
    constructor
    · rw [skipWSAndCommentsOFNLoop]
      split
      · rename_i hlt; dsimp only
        split
        · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega)).1
        · split
          · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega)).2
          · exact Nat.le_refl p
      · exact Nat.le_refl p
    · rw [skipCommentOFNLoop]
      split
      · rename_i hlt; dsimp only
        split
        · split
          · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega)).1
          · split
            · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega)).2
            · omega
        · split
          · have hgt := rawNext_gt s p
            exact Nat.le_trans (Nat.le_of_lt hgt) (ih _ (by omega)).2
          · omega
      · exact Nat.le_refl p

private theorem skipWSAndCommentsOFN_ge (s : String) (len p : Nat) :
    p ≤ skipWSAndCommentsOFN s len p ∧
    p ≤ skipCommentOFNLoop s len p := by
  rw [skipWSAndCommentsOFN_eq_loop]
  exact skipWSAndCommentsOFNLoop_ge s len p

/-! ### 2. Keyword Tag Table and On-Demand Slice Tokenizer -/

/-- Unboxed tag for the 82 W3C OWL 2 + SWRL keywords (`.none` for non-keyword tokens). -/
inductive KwTag where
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
def matchKeywordRange (s : String) (start stop : Nat) : KwTag :=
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

inductive TokKind where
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

structure TokSlice where
  kind : TokKind
  kw : KwTag
  start : Nat
  stop : Nat
  hasEsc : Bool
  nextPos : Nat
  deriving Inhabited

/-- Tail-recursive escape decoder for string literals containing `\"` or `\\`. -/
def decodeStrGo (s : String) (stop p segStart : Nat) (out : String) : String :=
  if hlt : p < stop then
    if byteAt s p == 0x5C && p + 1 < stop then
      let out := if p > segStart then out ++ rawExtract s segStart p else out
      let out := out ++ rawExtract s (p + 1) (p + 2)
      decodeStrGo s stop (p + 2) (p + 2) out
    else
      decodeStrGo s stop (p + 1) segStart out
  else
    if segStart < stop then out ++ rawExtract s segStart stop else out
termination_by stop - p

/-- Decode a validated string literal slice `[tok.start, tok.stop)`, dropping `\` before
    each `\"` or `\\` escape. -/
def decodeStr (s : String) (tok : TokSlice) : String :=
  if !tok.hasEsc then rawExtract s tok.start tok.stop
  else decodeStrGo s tok.stop tok.start tok.start ""

def tokRepr (s : String) (tok : TokSlice) : String :=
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
def scanIRIBody (s : String) (len start p : Nat) (hstop : len ≤ s.utf8ByteSize) :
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
termination_by len - p
decreasing_by
  all_goals (try have := rawNext_gt s p); omega

/-- Error-path scanner for `<IRI>` with an invalid scheme: verifies characters up to `>` so
    unterminated / invalid-char errors match `FunctionalSyntax`. -/
def scanIRIBadScheme (s : String) (len start p : Nat)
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
termination_by len - p
decreasing_by
  all_goals (try have := rawNext_gt s p); omega

/-- Single-pass scheme scanner for `<IRI>` after its first ASCII alpha character. -/
def scanIRIScheme (s : String) (len start p : Nat) (hstop : len ≤ s.utf8ByteSize) :
    Except String (Option TokSlice) :=
  if hlt : p < len then
    let bi := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if bi == 0x3A then scanIRIBody s len start (p + 1) hstop
    else if isSchemeContByte bi then scanIRIScheme s len start (p + 1) hstop
    else scanIRIBadScheme s len start p hstop
  else
    .error "unterminated <IRI>"
termination_by len - p

/-- Entry point for `<IRI>` after `<`. -/
@[inline] def scanIRITail (s : String) (len start : Nat) (hstop : len ≤ s.utf8ByteSize) :
    Except String (Option TokSlice) :=
  if hlt : start < len then
    let b0 := s.getUTF8Byte ⟨start⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if isAsciiAlphaByte b0 then scanIRIScheme s len start (start + 1) hstop
    else scanIRIBadScheme s len start start hstop
  else
    .error "unterminated <IRI>"

/-- Tail-recursive inner scanner for `"..."` after `"`, enforcing `\"`/`\\` escapes, XML `Char`,
    and W3C §2.2 Step 6 boundary after the closing `"`. -/
def scanStrTail (s : String) (len start p : Nat) (hasEsc : Bool) :
    Except String (Option TokSlice) :=
  if hlt : p < len then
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
  else .error "unterminated string literal"
termination_by len - p
decreasing_by
  all_goals (try have := rawNext_gt s p); omega

/-- Tail-recursive scanner for `@langtag` after `@`, enforcing RFC 5646 §2.1 and Step 6 boundary. -/
def scanLangTail (s : String) (len start p : Nat) :
    Except String (Option TokSlice) :=
  if _hlt : p < len then
    if isLangTagByte (byteAt s p) then
      scanLangTail s len start (p + 1)
    else if !isBoundaryAt s len p then
      .error s!"invalid language tag '@{rawExtract s start p}'"
    else
      let tag := rawExtract s start p
      if isBCP47LanguageTag tag then
        .ok (some ⟨.langTag, .none, start, p, false, p⟩)
      else
        .error s!"invalid BCP 47 language tag '@{tag}'"
  else if !isBoundaryAt s len p then
    .error s!"invalid language tag '@{rawExtract s start p}'"
  else
    let tag := rawExtract s start p
    if isBCP47LanguageTag tag then
      .ok (some ⟨.langTag, .none, start, p, false, p⟩)
    else
      .error s!"invalid BCP 47 language tag '@{tag}'"
termination_by len - p

/-- Classify a maximal run of E2 word characters `[start, stop)` with first colon at `colonPos`
    (`colonPos == len` means no colon). -/
@[inline] def classifyWordRange (s : String) (len start stop colonPos : Nat) :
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
def scanWordTail (s : String) (len start p colonPos : Nat)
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
termination_by len - p
decreasing_by
  all_goals (try have := rawNext_gt s p); omega

/-- Scan the next token starting at byte offset `p` (already past whitespace/comments). -/
@[inline] def scanNextAt (s : String) (len p : Nat) : Except String (Option TokSlice) :=
  if hlt : p < len then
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
  else if p > len then .error "invalid non-XML character in comment"
  else .ok none

/-- Scan the next token starting at or after byte offset `pos0`. -/
def scanNext (s : String) (len : Nat) (pos0 : Nat) : Except String (Option TokSlice) :=
  scanNextAt s len (skipWSAndCommentsOFN s len pos0)

private theorem scanIRIBody_nextPos {s : String} {len start p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {tok : TokSlice}
    (h : scanIRIBody s len start p hstop = .ok (some tok)) : p < tok.nextPos := by
  suffices ∀ n p, len - p ≤ n → scanIRIBody s len start p hstop = .ok (some tok) →
      p < tok.nextPos from this (len - p) p (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro p hp h; rw [scanIRIBody] at h; simp [show ¬ p < len by omega] at h
  | succ n ih =>
    intro p hp h; rw [scanIRIBody] at h
    split at h
    · rename_i hlt; dsimp only at h
      split at h
      · exact Nat.lt_trans (Nat.lt_succ_self p) (ih (p + 1) (by omega) h)
      · split at h
        · injection h with h'; injection h' with h'; subst h'; exact Nat.lt_succ_self p
        · split at h
          · split at h
            · exact Nat.lt_trans (rawNext_gt s p) (ih _ (by have := rawNext_gt s p; omega) h)
            · cases h
          · cases h
    · cases h

private theorem scanIRIBadScheme_ne_ok {s : String} {len start p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {tok : TokSlice} :
    scanIRIBadScheme s len start p hstop ≠ .ok (some tok) := by
  suffices ∀ n p, len - p ≤ n → scanIRIBadScheme s len start p hstop ≠ .ok (some tok) from
    this (len - p) p (Nat.le_refl _)
  intro n; induction n with
  | zero =>
    intro p hp h; rw [scanIRIBadScheme] at h; simp [show ¬ p < len by omega] at h
  | succ n ih =>
    intro p hp h; rw [scanIRIBadScheme] at h
    split at h
    · rename_i hlt; dsimp only at h
      split at h
      · exact ih (p + 1) (by omega) h
      · split at h
        · cases h
        · split at h
          · split at h
            · exact ih _ (by have := rawNext_gt s p; omega) h
            · cases h
          · cases h
    · cases h

private theorem scanIRIScheme_nextPos {s : String} {len start p : Nat}
    {hstop : len ≤ s.utf8ByteSize} {tok : TokSlice}
    (h : scanIRIScheme s len start p hstop = .ok (some tok)) : p < tok.nextPos := by
  suffices ∀ n p, len - p ≤ n → scanIRIScheme s len start p hstop = .ok (some tok) →
      p < tok.nextPos from this (len - p) p (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro p hp h; rw [scanIRIScheme] at h; simp [show ¬ p < len by omega] at h
  | succ n ih =>
    intro p hp h; rw [scanIRIScheme] at h
    split at h
    · rename_i hlt; dsimp only at h
      split at h
      · exact Nat.lt_trans (Nat.lt_succ_self p) (scanIRIBody_nextPos h)
      · split at h
        · exact Nat.lt_trans (Nat.lt_succ_self p) (ih (p + 1) (by omega) h)
        · exact False.elim (scanIRIBadScheme_ne_ok h)
    · cases h

private theorem scanStrTail_nextPos {s : String} {len start p : Nat} {hasEsc : Bool}
    {tok : TokSlice} (h : scanStrTail s len start p hasEsc = .ok (some tok)) :
    p < tok.nextPos := by
  suffices ∀ n p hasEsc, len - p ≤ n → scanStrTail s len start p hasEsc = .ok (some tok) →
      p < tok.nextPos from this (len - p) p hasEsc (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro p hasEsc hp h; rw [scanStrTail] at h; simp [show ¬ p < len by omega] at h
  | succ n ih =>
    intro p hasEsc hp h; rw [scanStrTail] at h
    split at h
    · rename_i hlt; dsimp only at h
      split at h
      · split at h
        · injection h with h'; injection h' with h'; subst h'; exact Nat.lt_succ_self p
        · cases h
      · split at h
        · split at h
          · split at h
            · exact Nat.lt_trans (by omega) (ih (p + 2) true (by omega) h)
            · cases h
          · cases h
        · split at h
          · split at h
            · exact Nat.lt_trans (Nat.lt_succ_self p) (ih (p + 1) hasEsc (by omega) h)
            · cases h
          · split at h
            · exact Nat.lt_trans (rawNext_gt s p) (ih _ hasEsc (by have := rawNext_gt s p; omega) h)
            · cases h
    · cases h

private theorem scanLangTail_nextPos {s : String} {len start p : Nat} {tok : TokSlice}
    (h : scanLangTail s len start p = .ok (some tok)) : p ≤ tok.nextPos := by
  suffices ∀ n p, len - p ≤ n → scanLangTail s len start p = .ok (some tok) →
      p ≤ tok.nextPos from this (len - p) p (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro p hp h; rw [scanLangTail] at h
    simp only [show ¬ p < len by omega, ↓reduceDIte] at h
    split at h
    · cases h
    · split at h
      · injection h with h'; injection h' with h'; subst h'; exact Nat.le_refl p
      · cases h
  | succ n ih =>
    intro p hp h; rw [scanLangTail] at h
    split at h
    · rename_i hlt
      split at h
      · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega) h)
      · split at h
        · cases h
        · dsimp only at h; split at h
          · injection h with h'; injection h' with h'; subst h'; exact Nat.le_refl p
          · cases h
    · split at h
      · cases h
      · dsimp only at h; split at h
        · injection h with h'; injection h' with h'; subst h'; exact Nat.le_refl p
        · cases h

private theorem classifyWordRange_nextPos {s : String} {len start stop colonPos : Nat}
    {tok : TokSlice} (h : classifyWordRange s len start stop colonPos = .ok (some tok)) :
    tok.nextPos = stop := by
  unfold classifyWordRange at h
  by_cases h1 : (!isBoundaryAt s len stop) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : colonPos < len
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (colonPos == start) = true
      · simp only [h3, ↓reduceIte] at h
        split at h <;> (injection h with h'; injection h' with h'; subst h'; rfl)
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : (colonPos == start + 1 && byteAt s start == 0x5F) = true
        · simp only [h4, ↓reduceIte] at h
          split at h
          · cases h
          · injection h with h'; injection h' with h'; subst h'; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h5 : isPNPrefixRange s start colonPos = true
          · simp only [h5, ↓reduceIte] at h
            split at h <;> (injection h with h'; injection h' with h'; subst h'; rfl)
          · simp [h5] at h
    · simp only [h2, ↓reduceIte] at h
      by_cases h6 : isAsciiDigitByte (byteAt s start) = true
      · simp only [h6, ↓reduceIte] at h
        split at h
        · injection h with h'; injection h' with h'; subst h'; rfl
        · cases h
      · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · injection h with h'; injection h' with h'; subst h'; rfl
        · cases h

private theorem scanWordTail_nextPos {s : String} {len start p colonPos : Nat}
    {hstop : len ≤ s.utf8ByteSize} {tok : TokSlice}
    (h : scanWordTail s len start p colonPos hstop = .ok (some tok)) : p ≤ tok.nextPos := by
  suffices ∀ n p colonPos, len - p ≤ n →
      scanWordTail s len start p colonPos hstop = .ok (some tok) →
      p ≤ tok.nextPos from this (len - p) p colonPos (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro p colonPos hp h; rw [scanWordTail] at h
    have hge : ¬ p < len := by omega
    rw [dite_eq_right (fun hc => False.elim (hge hc))] at h
    rw [classifyWordRange_nextPos h]; exact Nat.le_refl p
  | succ n ih =>
    intro p colonPos hp h; rw [scanWordTail] at h
    by_cases hlt : p < len
    · rw [dite_eq_left hlt] at h
      dsimp only at h
      by_cases h1 : (wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) == 1) = true
      · simp only [h1, ↓reduceIte] at h
        exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) colonPos (by omega) h)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h2 : (wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) == 2) = true
        · simp only [h2, ↓reduceIte] at h
          exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) _ (by omega) h)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h3 : (wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) == 0) = true
          · simp only [h3, ↓reduceIte] at h
            rw [classifyWordRange_nextPos h]; exact Nat.le_refl p
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h4 : isXMLChar (String.Pos.Raw.get s ⟨p⟩) = true
            · simp only [h4, ↓reduceIte] at h
              exact Nat.le_trans (Nat.le_of_lt (rawNext_gt s p))
                (ih _ colonPos (by have := rawNext_gt s p; omega) h)
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              rw [classifyWordRange_nextPos h]; exact Nat.le_refl p
    · rw [dite_eq_right (fun hc => False.elim (hlt hc))] at h
      rw [classifyWordRange_nextPos h]; exact Nat.le_refl p

private theorem scanNextAt_pos_lt {s : String} {len p : Nat} {tok : TokSlice}
    (h : scanNextAt s len p = .ok (some tok)) : p < len ∧ p < tok.nextPos := by
  unfold scanNextAt at h
  by_cases hlt : p < len
  · rw [dite_eq_left hlt] at h
    by_cases hstop : len ≤ s.utf8ByteSize
    · rw [dite_eq_left hstop] at h
      refine ⟨hlt, ?_⟩
      generalize hb : s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) = b at h
      dsimp only at h
      by_cases h1 : (b == 0x3C) = true
      · rw [ite_eq_left h1] at h; unfold scanIRITail at h
        by_cases hs : p + 1 < len
        · rw [dite_eq_left hs] at h
          by_cases ha : isAsciiAlphaByte (s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hs hstop)) = true
          · rw [ite_eq_left ha] at h; have := scanIRIScheme_nextPos h; omega
          · rw [ite_eq_right ha] at h; exact False.elim (scanIRIBadScheme_ne_ok h)
        · rw [dite_eq_right (fun hc => False.elim (hs hc))] at h; cases h
      rw [ite_eq_right h1] at h
      by_cases h2 : (b == 0x28) = true
      · rw [ite_eq_left h2] at h; injection h with h'; injection h' with h'; subst h'; dsimp; omega
      rw [ite_eq_right h2] at h
      by_cases h3 : (b == 0x29) = true
      · rw [ite_eq_left h3] at h; injection h with h'; injection h' with h'; subst h'; dsimp; omega
      rw [ite_eq_right h3] at h
      by_cases h4 : (b == 0x22) = true
      · rw [ite_eq_left h4] at h; have := scanStrTail_nextPos h; omega
      rw [ite_eq_right h4] at h
      by_cases h5 : (b == 0x3D) = true
      · rw [ite_eq_left h5] at h; injection h with h'; injection h' with h'; subst h'; dsimp; omega
      rw [ite_eq_right h5] at h
      by_cases h6 : (b == 0x40) = true
      · rw [ite_eq_left h6] at h; have := scanLangTail_nextPos h; omega
      rw [ite_eq_right h6] at h
      by_cases h7 : (b == 0x5E) = true
      · rw [ite_eq_left h7] at h
        by_cases h7' : (p + 1 < len && byteAt s (p + 1) == 0x5E) = true
        · rw [ite_eq_left h7'] at h; injection h with h'; injection h' with h'; subst h'; dsimp; omega
        · rw [ite_eq_right h7'] at h; cases h
      rw [ite_eq_right h7] at h
      generalize hc : wordByteClass b = cls at h
      by_cases h8 : (cls == 1) = true
      · rw [ite_eq_left h8] at h; have := scanWordTail_nextPos h; omega
      rw [ite_eq_right h8] at h
      by_cases h9 : (cls == 2) = true
      · rw [ite_eq_left h9] at h; have := scanWordTail_nextPos h; omega
      rw [ite_eq_right h9] at h
      by_cases h10 : (cls == 3) = true
      · rw [ite_eq_left h10] at h
        by_cases hx : isXMLChar (String.Pos.Raw.get s ⟨p⟩) = true
        · rw [ite_eq_left hx] at h
          have := scanWordTail_nextPos h; have := rawNext_gt s p; omega
        · rw [ite_eq_right hx] at h; cases h
      · rw [ite_eq_right h10] at h; cases h
    · rw [dite_eq_right (fun hc => False.elim (hstop hc))] at h; cases h
  · rw [dite_eq_right (fun hc => False.elim (hlt hc))] at h
    by_cases hgt : p > len
    · rw [ite_eq_left hgt] at h; cases h
    · rw [ite_eq_right hgt] at h; cases h

theorem scanNext_pos_lt {s : String} {len pos0 : Nat} {tok : TokSlice}
    (h : scanNext s len pos0 = .ok (some tok)) : pos0 < len ∧ pos0 < tok.nextPos := by
  have hge := (skipWSAndCommentsOFN_ge s len pos0).1
  have ⟨h1, h2⟩ := scanNextAt_pos_lt h
  exact ⟨by omega, by omega⟩

/-! ### 3. Parser State and Linear Primitives -/

def defaultPrefixes : PrefixMap := [
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#")
]

def xsdStringIRI : IRI := "http://www.w3.org/2001/XMLSchema#string"
def rdfPlainLiteralIRI : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

/-- Flat open-addressed hash table mapping byte ranges `[start, stop)` of an immutable input
    `String` directly to canonical interned `IRI`s, avoiding `rawExtract` / `utf8_strlen` /
    `hash_str` / `malloc` on cache hits. The input `src` is passed per call so it is never
    stored or refcount-bumped in buckets. Slot `stop == 0` denotes empty (valid token slices
    always satisfy `start < stop`, hence `stop ≥ 1`). -/
structure SlicePool where
  starts : Array UInt32 := Array.replicate 256 0
  stops  : Array UInt32 := Array.replicate 256 0
  /-- Upper 32 bits of FNV-1a hash (unboxed scalar `UInt32` on 64-bit Lean — zero heap alloc). -/
  hashes : Array UInt32 := Array.replicate 256 0
  vals   : Array IRI := Array.replicate 256 ""
  count  : Nat := 0

@[inline] def fnvHashRangeGo (src : String) (i stop : Nat) (hstop : stop ≤ src.utf8ByteSize)
    (h : UInt64) : UInt64 :=
  if hlt : i < stop then
    let b := (src.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le hlt hstop)).toUInt64
    fnvHashRangeGo src (i + 1) stop hstop ((h ^^^ b) * 1099511628211)
  else h
termination_by stop - i

@[inline] def hashRange (src : String) (start stop : Nat) : UInt64 :=
  if hstop : stop ≤ src.utf8ByteSize then
    fnvHashRangeGo src start stop hstop 14695981039346656037
  else 14695981039346656037

/-- Compare byte slices backwards so OWL IRIs with shared namespace prefixes reject on the
    first byte checked. Uses statically bounded `String.getUTF8Byte` (zero per-byte bounds check,
    zero `unsafe`) and decrements `p1`/`p2` directly to avoid per-byte `a + r` / `b + r` adds. -/
@[inline] def sliceEqRevGo (src : String) (s1 p1 p2 : Nat)
    (h1 : p1 ≤ src.utf8ByteSize) (h2 : p2 ≤ src.utf8ByteSize) (hle : p1 - s1 ≤ p2) : Bool :=
  if hlt : s1 < p1 then
    let p1' := p1 - 1
    let p2' := p2 - 1
    if src.getUTF8Byte ⟨p1'⟩ (show p1' < src.utf8ByteSize by omega) !=
       src.getUTF8Byte ⟨p2'⟩ (show p2' < src.utf8ByteSize by omega) then false
    else sliceEqRevGo src s1 p1' p2' (by omega) (by omega) (by omega)
  else true
termination_by p1 - s1

@[inline] def sliceEq (src : String) (s1 e1 s2 e2 : Nat) : Bool :=
  let n := e1 - s1
  if hn : n == (e2 - s2) then
    if h1 : e1 ≤ src.utf8ByteSize then
      if h2 : e2 ≤ src.utf8ByteSize then
        sliceEqRevGo src s1 e1 e2 h1 h2 (by
          have heq : n = e2 - s2 := beq_iff_eq.mp hn
          omega)
      else false
    else false
  else false

@[inline] def slicePoolProbeGet (p : SlicePool) (src : String) (start stop : Nat)
    (hTag : UInt32) (mask slot fuel : Nat) : Option IRI :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let stp := (p.stops[slot]!).toNat
    if stp == 0 then none
    else if p.hashes[slot]! == hTag && sliceEq src (p.starts[slot]!).toNat stp start stop then
      some p.vals[slot]!
    else slicePoolProbeGet p src start stop hTag mask ((slot + 1) &&& mask) fuel'

@[inline] def SlicePool.get? (p : SlicePool) (src : String) (start stop : Nat) :
    Option IRI :=
  let cap := p.stops.size
  if cap == 0 || stop == 0 then none
  else
    let h := hashRange src start stop
    let hTag := (h >>> 32).toUInt32
    let mask := cap - 1
    let slot := h.toNat &&& mask
    slicePoolProbeGet p src start stop hTag mask slot cap

@[inline] def slicePoolProbeInsert (starts stops hashes : Array UInt32)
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

def slicePoolRehashGo (oldStarts oldStops oldHashes : Array UInt32)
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

def SlicePool.insertNew (p : SlicePool) (src : String) (start stop : Nat) (iri : IRI) :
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

structure ParseState where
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

/-- Erased invariant on cached lookahead tokens: any `st.peeked = some t` strictly advances
    `st.pos` within `[0, len)`. Used solely for termination proofs (zero runtime cost). -/
def PeekValid (len : Nat) (st : ParseState) : Prop :=
  ∀ t, st.peeked = some t → st.pos < len ∧ st.pos < t.nextPos

private theorem peekValid_none (len : Nat) (st : ParseState) :
    PeekValid len { st with peeked := none } := fun _ h => by cases h

abbrev Parser (α : Type) := ReaderT String (ReaderT Nat (StateT ParseState (Except String))) α

@[inline] def peek : Parser (Option TokSlice) := fun src len st =>
  match st.peeked with
  | some tok => .ok (some tok, st)
  | none =>
    match scanNext src len st.pos with
    | .ok (some tok) => .ok (some tok, { st with peeked := some tok })
    | .ok none => .ok (none, st)
    | .error e => .error e

@[inline] def nextTok : Parser TokSlice := fun src len st =>
  match st.peeked with
  | some tok => .ok (tok, { st with pos := tok.nextPos, peeked := none })
  | none =>
    match scanNext src len st.pos with
    | .ok (some tok) => .ok (tok, { st with pos := tok.nextPos })
    | .ok none => .error "unexpected end of Functional Syntax input"
    | .error e => .error e

@[inline] def expectLParen : Parser Unit := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == .lparen then .ok ((), st)
    else .error s!"expected '(', got {tokRepr src tok}"

@[inline] def expectRParen : Parser Unit := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == .rparen then .ok ((), st)
    else .error s!"expected ')', got {tokRepr src tok}"

@[inline] def peekIsRParen : Parser Bool := fun src len st =>
  match peek src len st with
  | .error e => .error e
  | .ok (some tok, st) => .ok (tok.kind == .rparen, st)
  | .ok (none, st) => .ok (false, st)

@[inline] def peekIsKwTag (tag : KwTag) : Parser Bool := fun src len st =>
  match peek src len st with
  | .error e => .error e
  | .ok (none, st) => .ok (false, st)
  | .ok (some tok, st) => .ok (tok.kw == tag, st)

@[inline] def internSlice (tok : TokSlice) : Parser IRI := fun src len st =>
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

def splitPrefixFastGo (s : String) (n i : Nat) : Option (String × String) :=
  if hlt : i < n then
    if byteAt s i == 0x3A then
      some (rawExtract s 0 i, rawExtract s (i + 1) n)
    else
      splitPrefixFastGo s n (i + 1)
  else none
termination_by n - i

def splitPrefixFast (s : String) : Option (String × String) :=
  splitPrefixFastGo s s.utf8ByteSize 0

def expandIRITok (tok : TokSlice) : Parser IRI := fun src len st =>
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

@[inline] def parseIRI : Parser IRI := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    match tok.kind with
    | .iri => internSlice tok src len st
    | .abbrevIRI | .prefixName => expandIRITok tok src len st
    | _ => .error s!"expected IRI, got {tokRepr src tok}"

def parseIndividual : Parser Individual := fun src len st =>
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

def parseNatRangeGo (s : String) (stop i acc : Nat) : Nat :=
  if hlt : i < stop then
    parseNatRangeGo s stop (i + 1) (acc * 10 + ((byteAt s i).toNat - 0x30))
  else acc
termination_by stop - i

def parseNatRange (s : String) (start stop : Nat) : Nat :=
  parseNatRangeGo s stop start 0

def parseNat : Parser Nat := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == .nat then
      .ok (parseNatRange src tok.start tok.stop, st)
    else
      .error s!"expected nonnegative integer, got {tokRepr src tok}"

def parseLiteral : Parser Literal := fun src len st => do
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

def parseObjProp : Parser ObjectProperty := fun src len st => do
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

/-! #### Termination Progress Lemmas for Primitive Parsers -/

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem peek_spec {src : String} {len : Nat} {st st' : ParseState} {r : Option TokSlice}
    (hpk : PeekValid len st) (h : peek src len st = .ok (r, st')) :
    st'.pos = st.pos ∧ PeekValid len st' ∧
    (∀ tok, r = some tok → st'.peeked = some tok) := by
  unfold peek at h
  cases hp : st.peeked with
  | some tok =>
    simp only [hp, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hpk, fun _ ht => by injection ht with h'; subst h'; exact hp⟩
  | none =>
    simp only [hp] at h
    cases hs : scanNext src len st.pos with
    | error _ => simp [hs] at h
    | ok opt =>
      cases opt with
      | none =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hpk, fun _ ht => by cases ht⟩
      | some tok =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlt := scanNext_pos_lt hs
        refine ⟨rfl, fun t ht => ?_, fun _ ht => by injection ht with h'; subst h'; rfl⟩
        simp only at ht; injection ht with ht'; subst ht'; exact hlt

private theorem nextTok_spec {src : String} {len : Nat} {st st' : ParseState} {tok : TokSlice}
    (hpk : PeekValid len st) (h : nextTok src len st = .ok (tok, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold nextTok at h
  cases hp : st.peeked with
  | some t =>
    simp only [hp, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have := hpk t hp
    exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩
  | none =>
    simp only [hp] at h
    cases hs : scanNext src len st.pos with
    | error _ => simp [hs] at h
    | ok opt =>
      cases opt with
      | none => simp [hs] at h
      | some t =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have := scanNext_pos_lt hs
        exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩

private theorem expectLParen_spec {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : expectLParen src len st = .ok ((), st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold expectLParen at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    simp only [hn] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2
      exact nextTok_spec hpk hn
    · cases h

private theorem expectRParen_spec {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : expectRParen src len st = .ok ((), st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold expectRParen at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    simp only [hn] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2
      exact nextTok_spec hpk hn
    · cases h

private theorem internSlice_spec {tok : TokSlice} {src : String} {len : Nat}
    {st st' : ParseState} {iri : IRI}
    (hpk : PeekValid len st) (h : internSlice tok src len st = .ok (iri, st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold internSlice at h
  split at h
  · split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · cases st; dsimp only at h
      injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
  · dsimp only at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · cases st; dsimp only at h
      injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩

private theorem expandIRITok_spec {tok : TokSlice} {src : String} {len : Nat}
    {st st' : ParseState} {iri : IRI}
    (hpk : PeekValid len st) (h : expandIRITok tok src len st = .ok (iri, st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold expandIRITok at h
  split at h
  · split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · dsimp only at h; split at h
      · cases st; dsimp only at h
        injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
      · split at h
        · split at h
          · split at h
            · cases h
            · cases st; dsimp only at h
              injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
          · cases h
        · cases h
  · dsimp only at h; split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
    · split at h
      · split at h
        · split at h
          · cases h
          · cases st; dsimp only at h
            injection h with h'; injection h' with _ h2; subst h2; exact ⟨rfl, hpk⟩
        · cases h
      · cases h

private theorem parseIRI_spec {src : String} {len : Nat} {st st' : ParseState} {iri : IRI}
    (hpk : PeekValid len st) (h : parseIRI src len st = .ok (iri, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseIRI at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    obtain ⟨tok, st1⟩ := p
    simp only [hn] at h
    have ⟨hlt1, hpk1⟩ := nextTok_spec hpk hn
    cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
    all_goals try cases h
    · have ⟨heq, hpk2⟩ := internSlice_spec hpk1 h; exact ⟨by omega, hpk2⟩
    · have ⟨heq, hpk2⟩ := expandIRITok_spec hpk1 h; exact ⟨by omega, hpk2⟩
    · have ⟨heq, hpk2⟩ := expandIRITok_spec hpk1 h; exact ⟨by omega, hpk2⟩

private theorem parseIndividual_spec {src : String} {len : Nat} {st st' : ParseState}
    {ind : Individual} (hpk : PeekValid len st)
    (h : parseIndividual src len st = .ok (ind, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseIndividual at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    obtain ⟨tok, st1⟩ := p
    simp only [hn] at h
    have ⟨hlt1, hpk1⟩ := nextTok_spec hpk hn
    cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
    all_goals try cases h
    · cases hi : internSlice tok src len st1 with
      | error _ => simp [hi] at h
      | ok q =>
        simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        have ⟨heq, hpk2⟩ := internSlice_spec hpk1 hi; exact ⟨by omega, hpk2⟩
    · cases hi : expandIRITok tok src len st1 with
      | error _ => simp [hi] at h
      | ok q =>
        simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        have ⟨heq, hpk2⟩ := expandIRITok_spec hpk1 hi; exact ⟨by omega, hpk2⟩
    · cases hi : expandIRITok tok src len st1 with
      | error _ => simp [hi] at h
      | ok q =>
        simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        have ⟨heq, hpk2⟩ := expandIRITok_spec hpk1 hi; exact ⟨by omega, hpk2⟩
    · exact ⟨hlt1, hpk1⟩

private theorem parseNat_spec {src : String} {len : Nat} {st st' : ParseState} {n : Nat}
    (hpk : PeekValid len st) (h : parseNat src len st = .ok (n, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseNat at h
  cases hn : nextTok src len st with
  | error _ => simp [hn] at h
  | ok p =>
    simp only [hn] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact nextTok_spec hpk hn
    · cases h

private theorem parseLiteral_spec {src : String} {len : Nat} {st st' : ParseState} {l : Literal}
    (hpk : PeekValid len st) (h : parseLiteral src len st = .ok (l, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseLiteral at h
  obtain ⟨⟨tok, st1⟩, hn, h⟩ := except_bind_ok h
  have ⟨hlt1, hpk1⟩ := nextTok_spec hpk hn
  dsimp only at h
  cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
  all_goals try cases h
  obtain ⟨⟨ptok?, st2⟩, hp, h⟩ := except_bind_ok h
  have ⟨heq2, hpk2, _⟩ := peek_spec hpk1 hp
  dsimp only at h
  cases ptok? with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  | some ptok =>
    dsimp only at h
    split at h
    · obtain ⟨⟨_, st3⟩, hn2, h⟩ := except_bind_ok h
      have ⟨hlt3, hpk3⟩ := nextTok_spec hpk2 hn2
      dsimp only at h
      obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h
      have ⟨hlt4, hpk4⟩ := parseIRI_spec hpk3 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk4⟩
    · split at h
      · obtain ⟨⟨_, st3⟩, hn2, h⟩ := except_bind_ok h
        have ⟨hlt3, hpk3⟩ := nextTok_spec hpk2 hn2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk3⟩
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

private theorem parseObjProp_spec {src : String} {len : Nat} {st st' : ParseState}
    {r : ObjectProperty} (hpk : PeekValid len st)
    (h : parseObjProp src len st = .ok (r, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseObjProp at h
  obtain ⟨⟨tok?, st1⟩, hp, h⟩ := except_bind_ok h
  have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
  cases tok? with
  | none =>
    obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
    have ⟨hlt2, hpk2⟩ := parseIRI_spec hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  | some tok =>
    simp only at h
    split at h
    · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h
      have ⟨hlt2, hpk2⟩ := nextTok_spec hpk1 hn
      obtain ⟨⟨_, st3⟩, hlp, h⟩ := except_bind_ok h
      have ⟨hlt3, hpk3⟩ := expectLParen_spec hpk2 hlp
      obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h
      have ⟨hlt4, hpk4⟩ := parseIRI_spec hpk3 hi
      obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h
      have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
    · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
      have ⟨hlt2, hpk2⟩ := parseIRI_spec hpk1 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

def skipBalancedGo (src : String) (len : Nat) (depth : Nat) (st : ParseState)
    (hpk : PeekValid len st) : Except String (Unit × ParseState) :=
  if depth == 0 then .ok ((), st)
  else
    match h : nextTok src len st with
    | .error e => .error e
    | .ok (tok, st1) =>
      have hstep := nextTok_spec hpk h
      let d' := if tok.kind == .lparen then depth + 1
                else if tok.kind == .rparen then depth - 1
                else depth
      skipBalancedGo src len d' st1 hstep.2
termination_by len - st.pos
decreasing_by exact hstep.1

private theorem skipBalancedGo_spec {src : String} {len depth : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : skipBalancedGo src len depth st hpk = .ok ((), st')) :
    len - st'.pos ≤ len - st.pos ∧ PeekValid len st' := by
  suffices ∀ n depth st (hpk : PeekValid len st), len - st.pos ≤ n →
      skipBalancedGo src len depth st hpk = .ok ((), st') →
      len - st'.pos ≤ len - st.pos ∧ PeekValid len st' from
    this (len - st.pos) depth st hpk (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro depth st hpk hle h
    rw [skipBalancedGo] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨Nat.le_refl _, hpk⟩
    · split at h
      · cases h
      · rename_i tok st1 hn
        have ⟨hlt, _⟩ := nextTok_spec hpk hn; omega
  | succ n ih =>
    intro depth st hpk hle h
    rw [skipBalancedGo] at h
    split at h
    · injection h with h'; injection h' with _ h2; subst h2; exact ⟨Nat.le_refl _, hpk⟩
    · split at h
      · cases h
      · rename_i tok st1 hn
        have ⟨hlt1, hpk1⟩ := nextTok_spec hpk hn
        have ⟨hle2, hpk2⟩ := ih _ st1 hpk1 (by omega) h
        exact ⟨by omega, hpk2⟩

def skipBalanced (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (Unit × ParseState) :=
  match h : expectLParen src len st with
  | .error e => .error e
  | .ok ((), st1) =>
    have hstep := expectLParen_spec hpk h
    skipBalancedGo src len 1 st1 hstep.2

private theorem skipBalanced_spec {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : skipBalanced src len st hpk = .ok ((), st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold skipBalanced at h
  split at h
  · cases h
  · rename_i st1 hlp
    have ⟨hlt1, hpk1⟩ := expectLParen_spec hpk hlp
    have ⟨hle2, hpk2⟩ := skipBalancedGo_spec hpk1 h
    exact ⟨by omega, hpk2⟩

def skipAnnotationsLoop (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (Unit × ParseState) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    if tok.kw == .kwAnnotation then
      have hpk1 := (peek_spec hpk hp).2.1
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hstep2 := nextTok_spec hpk1 hn
        match hb : skipBalanced src len st2 hstep2.2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hstep3 := skipBalanced_spec hstep2.2 hb
          skipAnnotationsLoop src len st3 hstep3.2
    else .ok ((), st1)
  | .ok (none, st1) => .ok ((), st1)
termination_by len - st.pos
decreasing_by
  have heq := (peek_spec hpk hp).1
  omega

@[inline] def skipAnnotations (src : String) (len : Nat) (st : ParseState)
    (hpk : PeekValid len st) : Except String (Unit × ParseState) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    if tok.kw == .kwAnnotation then
      have hpk1 := (peek_spec hpk hp).2.1
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hstep2 := nextTok_spec hpk1 hn
        match hb : skipBalanced src len st2 hstep2.2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hstep3 := skipBalanced_spec hstep2.2 hb
          skipAnnotationsLoop src len st3 hstep3.2
    else .ok ((), st1)
  | .ok (none, st1) => .ok ((), st1)

theorem skipAnnotations_eq_loop (src : String) (len : Nat) (st : ParseState)
    (hpk : PeekValid len st) :
    skipAnnotations src len st hpk = skipAnnotationsLoop src len st hpk := by
  unfold skipAnnotations
  conv => rhs; rw [skipAnnotationsLoop]

private theorem skipAnnotationsLoop_spec {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : skipAnnotationsLoop src len st hpk = .ok ((), st')) :
    len - st'.pos ≤ len - st.pos ∧ PeekValid len st' := by
  suffices ∀ n st (hpk : PeekValid len st), len - st.pos ≤ n →
      skipAnnotationsLoop src len st hpk = .ok ((), st') →
      len - st'.pos ≤ len - st.pos ∧ PeekValid len st' from
    this (len - st.pos) st hpk (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro st hpk hle h; rw [skipAnnotationsLoop] at h
    split at h
    · cases h
    · rename_i tok st1 hp
      have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
      split at h
      · split at h
        · cases h
        · rename_i _ st2 hn
          have ⟨hlt2, _⟩ := nextTok_spec hpk1 hn; omega
      · injection h with h'; injection h' with _ h2; subst h2; exact ⟨by omega, hpk1⟩
    · rename_i st1 hp
      have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
      injection h with h'; injection h' with _ h2; subst h2; exact ⟨by omega, hpk1⟩
  | succ n ih =>
    intro st hpk hle h; rw [skipAnnotationsLoop] at h
    split at h
    · cases h
    · rename_i tok st1 hp
      have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
      split at h
      · dsimp only at h; split at h
        · cases h
        · rename_i _ st2 hn
          have ⟨hlt2, hpk2⟩ := nextTok_spec hpk1 hn
          split at h
          · cases h
          · rename_i st3 hb
            have ⟨hlt3, hpk3⟩ := skipBalanced_spec hpk2 hb
            have ⟨hle4, hpk4⟩ := ih st3 hpk3 (by omega) h
            exact ⟨by omega, hpk4⟩
      · injection h with h'; injection h' with _ h2; subst h2; exact ⟨by omega, hpk1⟩
    · rename_i st1 hp
      have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
      injection h with h'; injection h' with _ h2; subst h2; exact ⟨by omega, hpk1⟩

private theorem skipAnnotations_spec {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : skipAnnotations src len st hpk = .ok ((), st')) :
    len - st'.pos ≤ len - st.pos ∧ PeekValid len st' := by
  rw [skipAnnotations_eq_loop] at h
  exact skipAnnotationsLoop_spec hpk h

@[specialize p] def parseManyUntilRParenGo {α : Type} (p : Parser α) (src : String) (len : Nat)
    (hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st')
    (st : ParseState) (hpk : PeekValid len st) (acc : Array α) :
    Except String (List α × ParseState) :=
  match hpkp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hspec := peek_spec hpk hpkp
    if tok.kind == .rparen then
      .ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none })
    else
      match hres : p src len st1 with
      | .error e => .error e
      | .ok (x, st2) =>
        have hstep := hp st1 x st2 hspec.2.1 hres
        parseManyUntilRParenGo p src len hp st2 hstep.2 (acc.push x)
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"
termination_by len - st.pos
decreasing_by
  have := hspec.1
  have := hstep.1
  omega

@[inline] def parseManyUntilRParen {α : Type} (p : Parser α) (src : String) (len : Nat)
    (hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st')
    (st : ParseState) (hpk : PeekValid len st) : Except String (List α × ParseState) :=
  parseManyUntilRParenGo p src len hp st hpk #[]

private theorem parseManyUntilRParenGo_spec {α : Type} {p : Parser α} {src : String} {len : Nat}
    {hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {st st' : ParseState} {acc : Array α} {xs : List α}
    (hpk : PeekValid len st)
    (h : parseManyUntilRParenGo p src len hp st hpk acc = .ok (xs, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  suffices ∀ n st (hpk : PeekValid len st) acc, len - st.pos ≤ n →
      parseManyUntilRParenGo p src len hp st hpk acc = .ok (xs, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st' from
    this (len - st.pos) st hpk acc (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro st hpk acc hle h; rw [parseManyUntilRParenGo] at h
    split at h
    · cases h
    · rename_i tok st1 hpkp
      have ⟨heq1, hpk1, htok1⟩ := peek_spec hpk hpkp
      split at h
      · have hlt := hpk1 tok (htok1 tok rfl); omega
      · split at h
        · cases h
        · rename_i x st2 hres
          have ⟨hlt2, _⟩ := hp st1 x st2 hpk1 hres; omega
    · cases h
  | succ n ih =>
    intro st hpk acc hle h; rw [parseManyUntilRParenGo] at h
    split at h
    · cases h
    · rename_i tok st1 hpkp
      have ⟨heq1, hpk1, htok1⟩ := peek_spec hpk hpkp
      split at h
      · injection h with h'; injection h' with _ h2; subst h2
        have hlt := hpk1 tok (htok1 tok rfl)
        exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩
      · split at h
        · cases h
        · rename_i x st2 hres
          have ⟨hlt2, hpk2⟩ := hp st1 x st2 hpk1 hres
          have ⟨hlt3, hpk3⟩ := ih st2 hpk2 (acc.push x) (by omega) h
          exact ⟨by omega, hpk3⟩
    · cases h

@[inline] def parseAtLeastOne {α : Type} (what : String) (p : Parser α) (src : String) (len : Nat)
    (hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st')
    (st : ParseState) (hpk : PeekValid len st) : Except String (List α × ParseState) :=
  match parseManyUntilRParen p src len hp st hpk with
  | .error e => .error e
  | .ok (xs, st') =>
    if xs.isEmpty then .error s!"{what} requires at least 1 argument"
    else .ok (xs, st')

private theorem parseAtLeastOne_spec {α : Type} {what : String} {p : Parser α} {src : String}
    {len : Nat}
    {hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {st st' : ParseState} {xs : List α} (hpk : PeekValid len st)
    (h : parseAtLeastOne what p src len hp st hpk = .ok (xs, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseAtLeastOne at h
  split at h
  · cases h
  · rename_i xs1 st1 hm
    split at h
    · cases h
    · injection h with h'; injection h' with _ h2; subst h2
      exact parseManyUntilRParenGo_spec hpk hm

@[inline] def parseAtLeastTwo {α : Type} (what : String) (p : Parser α) (src : String) (len : Nat)
    (hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st')
    (st : ParseState) (hpk : PeekValid len st) : Except String (List α × ParseState) :=
  match parseManyUntilRParen p src len hp st hpk with
  | .error e => .error e
  | .ok (xs, st') =>
    if xs.length < 2 then .error s!"{what} requires at least 2 arguments"
    else .ok (xs, st')

private theorem parseAtLeastTwo_spec {α : Type} {what : String} {p : Parser α} {src : String}
    {len : Nat}
    {hp : ∀ st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st'}
    {st st' : ParseState} {xs : List α} (hpk : PeekValid len st)
    (h : parseAtLeastTwo what p src len hp st hpk = .ok (xs, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseAtLeastTwo at h
  split at h
  · cases h
  · rename_i xs1 st1 hm
    split at h
    · cases h
    · injection h with h'; injection h' with _ h2; subst h2
      exact parseManyUntilRParenGo_spec hpk hm

/-! ### 4. Expressions, Declarations, Rules, and Axioms -/

def foldDataIntersect : List DataRange → DataRange
  | [] => .datatype literalDatatype
  | [d] => d
  | d :: ds => .intersection d (foldDataIntersect ds)

def foldDataUnite : List DataRange → DataRange
  | [] => .complement (.datatype literalDatatype)
  | [d] => d
  | d :: ds => .union d (foldDataUnite ds)

def foldClassIntersect : List ClassExpr → ClassExpr
  | [] => .named thing
  | [c] => c
  | c :: cs => .intersection c (foldClassIntersect cs)

def foldClassUnite : List ClassExpr → ClassExpr
  | [] => .named nothing
  | [c] => c
  | c :: cs => .union c (foldClassUnite cs)

/-- Zero-overhead subtype bundling a post-parse state with the erased termination proof
    that `len - st'.pos < len - pos` and `PeekValid len st'`. -/
abbrev NextState (len pos : Nat) :=
  { st' : ParseState // len - st'.pos < len - pos ∧ PeekValid len st' }

def parseFacetPair : Parser Facet := fun src len st =>
  match parseIRI src len st with
  | .error e => .error e
  | .ok (f, st1) =>
    match parseLiteral src len st1 with
    | .error e => .error e
    | .ok (b, st2) => .ok (⟨f, b⟩, st2)

private theorem parseFacetPair_spec {src : String} {len : Nat} {st st' : ParseState}
    {fr : Facet} (hpk : PeekValid len st)
    (h : parseFacetPair src len st = .ok (fr, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseFacetPair at h
  cases hi : parseIRI src len st with
  | error _ => simp [hi] at h
  | ok p =>
    obtain ⟨f, st1⟩ := p; simp only [hi] at h
    have ⟨hlt1, hpk1⟩ := parseIRI_spec hpk hi
    cases hl : parseLiteral src len st1 with
    | error _ => simp [hl] at h
    | ok q =>
      obtain ⟨b, st2⟩ := q; simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have ⟨hlt2, hpk2⟩ := parseLiteral_spec hpk1 hl
      exact ⟨by omega, hpk2⟩

mutual
def parseDataRangeCore (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (DataRange × NextState len st.pos) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    match tok.kw with
    | .kwDataIntersectionOf =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match parseDataRangeListCore src len st3 hsp3.2 #[] with
          | .error e => .error e
          | .ok (ds, ⟨st4, hlt4, hpk4⟩) =>
            if ds.length < 2 then .error "DataIntersectionOf requires at least 2 arguments"
            else .ok (foldDataIntersect ds, ⟨st4, by have := hsp1.1; have := hsp2.1; have := hsp3.1; omega, hpk4⟩)
    | .kwDataUnionOf =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match parseDataRangeListCore src len st3 hsp3.2 #[] with
          | .error e => .error e
          | .ok (ds, ⟨st4, hlt4, hpk4⟩) =>
            if ds.length < 2 then .error "DataUnionOf requires at least 2 arguments"
            else .ok (foldDataUnite ds, ⟨st4, by have := hsp1.1; have := hsp2.1; have := hsp3.1; omega, hpk4⟩)
    | .kwDataComplementOf =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match parseDataRangeCore src len st3 hsp3.2 with
          | .error e => .error e
          | .ok (d, ⟨st4, hlt4, hpk4⟩) =>
            match hrp : expectRParen src len st4 with
            | .error e => .error e
            | .ok ((), st5) =>
              have hsp5 := expectRParen_spec hpk4 hrp
              .ok (.complement d, ⟨st5, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp5.1; omega, hsp5.2⟩)
    | .kwDataOneOf =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match hm : parseAtLeastOne "DataOneOf" parseLiteral src len
              (fun _ _ _ hpk' h => parseLiteral_spec hpk' h) st3 hsp3.2 with
          | .error e => .error e
          | .ok (ls, st4) =>
            have hsp4 := parseAtLeastOne_spec hsp3.2 hm
            .ok (.oneOf ls, ⟨st4, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwDatatypeRestriction =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match hdt : parseIRI src len st3 with
          | .error e => .error e
          | .ok (dt, st4) =>
            have hsp4 := parseIRI_spec hsp3.2 hdt
            match hm : parseAtLeastOne "DatatypeRestriction" parseFacetPair src len
                (fun _ _ _ hpk' h => parseFacetPair_spec hpk' h) st4 hsp4.2 with
            | .error e => .error e
            | .ok (fs, st5) =>
              have hsp5 := parseAtLeastOne_spec hsp4.2 hm
              .ok (.restriction dt fs, ⟨st5, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; omega, hsp5.2⟩)
    | _ =>
      match hiri : parseIRI src len st1 with
      | .error e => .error e
      | .ok (iri, st2) =>
        have hsp2 := parseIRI_spec hsp1.2.1 hiri
        .ok (.datatype iri, ⟨st2, by have := hsp1.1; have := hsp2.1; omega, hsp2.2⟩)
  | .ok (none, st1) =>
    have hsp1 := peek_spec hpk hp
    match hiri : parseIRI src len st1 with
    | .error e => .error e
    | .ok (iri, st2) =>
      have hsp2 := parseIRI_spec hsp1.2.1 hiri
      .ok (.datatype iri, ⟨st2, by have := hsp1.1; have := hsp2.1; omega, hsp2.2⟩)
termination_by (len - st.pos, 0)
decreasing_by
  all_goals
    have := hsp1.1; have := hsp2.1; have := hsp3.1
    exact Prod.Lex.left _ _ (by omega)

def parseDataRangeListCore (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st)
    (acc : Array DataRange) : Except String (List DataRange × NextState len st.pos) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    if tok.kind == .rparen then
      have hlt := hsp1.2.1 tok (hsp1.2.2 tok rfl)
      .ok (acc.toList, ⟨{ st1 with pos := tok.nextPos, peeked := none },
        by have := hsp1.1; dsimp; omega, fun _ ht => by cases ht⟩)
    else
      match parseDataRangeCore src len st1 hsp1.2.1 with
      | .error e => .error e
      | .ok (d, ⟨st2, hlt2, hpk2⟩) =>
        match parseDataRangeListCore src len st2 hpk2 (acc.push d) with
        | .error e => .error e
        | .ok (ds, ⟨st3, hlt3, hpk3⟩) =>
          .ok (ds, ⟨st3, by have := hsp1.1; omega, hpk3⟩)
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"
termination_by (len - st.pos, 1)
decreasing_by
  · have := hsp1.1; rw [this]; exact Prod.Lex.right _ (by decide)
  · have := hsp1.1; exact Prod.Lex.left _ _ (by omega)
end

@[inline] def parseDataRange (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (DataRange × ParseState) :=
  match parseDataRangeCore src len st hpk with
  | .error e => .error e
  | .ok (d, ⟨st', _, _⟩) => .ok (d, st')

private theorem parseDataRange_spec {src : String} {len : Nat} {st st' : ParseState} {d : DataRange}
    (hpk : PeekValid len st) (h : parseDataRange src len st hpk = .ok (d, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseDataRange at h
  cases hc : parseDataRangeCore src len st hpk with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨d', ⟨st1, hlt, hpk1⟩⟩ := res
    simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨hlt, hpk1⟩

mutual
def parseClassExprCore (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (ClassExpr × NextState len st.pos) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    match tok.kind with
    | .iri =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hi : internSlice tok src len st2 with
        | .error e => .error e
        | .ok (iri, st3) =>
          have hsp3 := internSlice_spec hsp2.2 hi
          .ok (.named iri, ⟨st3, by have := hsp1.1; have := hsp2.1; have := hsp3.1; omega, hsp3.2⟩)
    | .abbrevIRI | .prefixName =>
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hi : expandIRITok tok src len st2 with
        | .error e => .error e
        | .ok (iri, st3) =>
          have hsp3 := expandIRITok_spec hsp2.2 hi
          .ok (.named iri, ⟨st3, by have := hsp1.1; have := hsp2.1; have := hsp3.1; omega, hsp3.2⟩)
    | .keyword =>
      match tok.kw with
      | .kwObjectSomeValuesFrom =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hr : parseObjProp src len st3 with
            | .error e => .error e
            | .ok (r, st4) =>
              have hsp4 := parseObjProp_spec hsp3.2 hr
              match parseClassExprCore src len st4 hsp4.2 with
              | .error e => .error e
              | .ok (c, ⟨st5, hlt5, hpk5⟩) =>
                match hrp : expectRParen src len st5 with
                | .error e => .error e
                | .ok ((), st6) =>
                  have hsp6 := expectRParen_spec hpk5 hrp
                  .ok (.objectSome r c, ⟨st6, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp6.1; omega, hsp6.2⟩)
      | .kwObjectIntersectionOf =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match parseClassExprListCore src len st3 hsp3.2 #[] with
            | .error e => .error e
            | .ok (cs, ⟨st4, hlt4, hpk4⟩) =>
              if cs.length < 2 then .error "ObjectIntersectionOf requires at least 2 arguments"
              else .ok (foldClassIntersect cs, ⟨st4, by have := hsp1.1; have := hsp2.1; have := hsp3.1; omega, hpk4⟩)
      | .kwObjectAllValuesFrom =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hr : parseObjProp src len st3 with
            | .error e => .error e
            | .ok (r, st4) =>
              have hsp4 := parseObjProp_spec hsp3.2 hr
              match parseClassExprCore src len st4 hsp4.2 with
              | .error e => .error e
              | .ok (c, ⟨st5, hlt5, hpk5⟩) =>
                match hrp : expectRParen src len st5 with
                | .error e => .error e
                | .ok ((), st6) =>
                  have hsp6 := expectRParen_spec hpk5 hrp
                  .ok (.objectAll r c, ⟨st6, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp6.1; omega, hsp6.2⟩)
      | .kwObjectUnionOf =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match parseClassExprListCore src len st3 hsp3.2 #[] with
            | .error e => .error e
            | .ok (cs, ⟨st4, hlt4, hpk4⟩) =>
              if cs.length < 2 then .error "ObjectUnionOf requires at least 2 arguments"
              else .ok (foldClassUnite cs, ⟨st4, by have := hsp1.1; have := hsp2.1; have := hsp3.1; omega, hpk4⟩)
      | .kwObjectComplementOf =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match parseClassExprCore src len st3 hsp3.2 with
            | .error e => .error e
            | .ok (c, ⟨st4, hlt4, hpk4⟩) =>
              match hrp : expectRParen src len st4 with
              | .error e => .error e
              | .ok ((), st5) =>
                have hsp5 := expectRParen_spec hpk4 hrp
                .ok (.complement c, ⟨st5, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp5.1; omega, hsp5.2⟩)
      | .kwObjectOneOf =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hm : parseAtLeastOne "ObjectOneOf" parseIndividual src len
                (fun _ _ _ hpk' h => parseIndividual_spec hpk' h) st3 hsp3.2 with
            | .error e => .error e
            | .ok (inds, st4) =>
              have hsp4 := parseAtLeastOne_spec hsp3.2 hm
              .ok (.oneOf inds, ⟨st4, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; omega, hsp4.2⟩)
      | .kwObjectHasValue =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hr : parseObjProp src len st3 with
            | .error e => .error e
            | .ok (r, st4) =>
              have hsp4 := parseObjProp_spec hsp3.2 hr
              match ha : parseIndividual src len st4 with
              | .error e => .error e
              | .ok (a, st5) =>
                have hsp5 := parseIndividual_spec hsp4.2 ha
                match hrp : expectRParen src len st5 with
                | .error e => .error e
                | .ok ((), st6) =>
                  have hsp6 := expectRParen_spec hsp5.2 hrp
                  .ok (.objectValue r a, ⟨st6, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; omega, hsp6.2⟩)
      | .kwObjectHasSelf =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hr : parseObjProp src len st3 with
            | .error e => .error e
            | .ok (r, st4) =>
              have hsp4 := parseObjProp_spec hsp3.2 hr
              match hrp : expectRParen src len st4 with
              | .error e => .error e
              | .ok ((), st5) =>
                have hsp5 := expectRParen_spec hsp4.2 hrp
                .ok (.objectSelf r, ⟨st5, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; omega, hsp5.2⟩)
      | .kwObjectMinCardinality =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hnat : parseNat src len st3 with
            | .error e => .error e
            | .ok (n, st4) =>
              have hsp4 := parseNat_spec hsp3.2 hnat
              match hr : parseObjProp src len st4 with
              | .error e => .error e
              | .ok (r, st5) =>
                have hsp5 := parseObjProp_spec hsp4.2 hr
                match hpk2 : peek src len st5 with
                | .error e => .error e
                | .ok (some ptok, st6) =>
                  have hsp6 := peek_spec hsp5.2 hpk2
                  if ptok.kind == .rparen then
                    have hlt := hsp6.2.1 ptok (hsp6.2.2 ptok rfl)
                    .ok (.objectMin n r (.named thing),
                      ⟨{ st6 with pos := ptok.nextPos, peeked := none },
                        by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; dsimp; omega,
                        fun _ ht => by cases ht⟩)
                  else
                    match parseClassExprCore src len st6 hsp6.2.1 with
                    | .error e => .error e
                    | .ok (c, ⟨st7, hlt7, hpk7⟩) =>
                      match hrp : expectRParen src len st7 with
                      | .error e => .error e
                      | .ok ((), st8) =>
                        have hsp8 := expectRParen_spec hpk7 hrp
                        .ok (.objectMin n r c, ⟨st8, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; have := hsp8.1; omega, hsp8.2⟩)
                | .ok (none, _) => .error "unexpected end of Functional Syntax input"
      | .kwObjectMaxCardinality =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hnat : parseNat src len st3 with
            | .error e => .error e
            | .ok (n, st4) =>
              have hsp4 := parseNat_spec hsp3.2 hnat
              match hr : parseObjProp src len st4 with
              | .error e => .error e
              | .ok (r, st5) =>
                have hsp5 := parseObjProp_spec hsp4.2 hr
                match hpk2 : peek src len st5 with
                | .error e => .error e
                | .ok (some ptok, st6) =>
                  have hsp6 := peek_spec hsp5.2 hpk2
                  if ptok.kind == .rparen then
                    have hlt := hsp6.2.1 ptok (hsp6.2.2 ptok rfl)
                    .ok (.objectMax n r (.named thing),
                      ⟨{ st6 with pos := ptok.nextPos, peeked := none },
                        by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; dsimp; omega,
                        fun _ ht => by cases ht⟩)
                  else
                    match parseClassExprCore src len st6 hsp6.2.1 with
                    | .error e => .error e
                    | .ok (c, ⟨st7, hlt7, hpk7⟩) =>
                      match hrp : expectRParen src len st7 with
                      | .error e => .error e
                      | .ok ((), st8) =>
                        have hsp8 := expectRParen_spec hpk7 hrp
                        .ok (.objectMax n r c, ⟨st8, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; have := hsp8.1; omega, hsp8.2⟩)
                | .ok (none, _) => .error "unexpected end of Functional Syntax input"
      | .kwObjectExactCardinality =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hnat : parseNat src len st3 with
            | .error e => .error e
            | .ok (n, st4) =>
              have hsp4 := parseNat_spec hsp3.2 hnat
              match hr : parseObjProp src len st4 with
              | .error e => .error e
              | .ok (r, st5) =>
                have hsp5 := parseObjProp_spec hsp4.2 hr
                match hpk2 : peek src len st5 with
                | .error e => .error e
                | .ok (some ptok, st6) =>
                  have hsp6 := peek_spec hsp5.2 hpk2
                  if ptok.kind == .rparen then
                    have hlt := hsp6.2.1 ptok (hsp6.2.2 ptok rfl)
                    .ok (.objectExact n r (.named thing),
                      ⟨{ st6 with pos := ptok.nextPos, peeked := none },
                        by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; dsimp; omega,
                        fun _ ht => by cases ht⟩)
                  else
                    match parseClassExprCore src len st6 hsp6.2.1 with
                    | .error e => .error e
                    | .ok (c, ⟨st7, hlt7, hpk7⟩) =>
                      match hrp : expectRParen src len st7 with
                      | .error e => .error e
                      | .ok ((), st8) =>
                        have hsp8 := expectRParen_spec hpk7 hrp
                        .ok (.objectExact n r c, ⟨st8, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; have := hsp8.1; omega, hsp8.2⟩)
                | .ok (none, _) => .error "unexpected end of Functional Syntax input"
      | .kwDataSomeValuesFrom =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hdp : parseIRI src len st3 with
            | .error e => .error e
            | .ok (dp, st4) =>
              have hsp4 := parseIRI_spec hsp3.2 hdp
              match hd : parseDataRange src len st4 hsp4.2 with
              | .error e => .error e
              | .ok (d, st5) =>
                have hsp5 := parseDataRange_spec hsp4.2 hd
                match hrp : expectRParen src len st5 with
                | .error e => .error e
                | .ok ((), st6) =>
                  have hsp6 := expectRParen_spec hsp5.2 hrp
                  .ok (.dataSome dp d, ⟨st6, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; omega, hsp6.2⟩)
      | .kwDataAllValuesFrom =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hdp : parseIRI src len st3 with
            | .error e => .error e
            | .ok (dp, st4) =>
              have hsp4 := parseIRI_spec hsp3.2 hdp
              match hd : parseDataRange src len st4 hsp4.2 with
              | .error e => .error e
              | .ok (d, st5) =>
                have hsp5 := parseDataRange_spec hsp4.2 hd
                match hrp : expectRParen src len st5 with
                | .error e => .error e
                | .ok ((), st6) =>
                  have hsp6 := expectRParen_spec hsp5.2 hrp
                  .ok (.dataAll dp d, ⟨st6, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; omega, hsp6.2⟩)
      | .kwDataHasValue =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hdp : parseIRI src len st3 with
            | .error e => .error e
            | .ok (dp, st4) =>
              have hsp4 := parseIRI_spec hsp3.2 hdp
              match hl : parseLiteral src len st4 with
              | .error e => .error e
              | .ok (l, st5) =>
                have hsp5 := parseLiteral_spec hsp4.2 hl
                match hrp : expectRParen src len st5 with
                | .error e => .error e
                | .ok ((), st6) =>
                  have hsp6 := expectRParen_spec hsp5.2 hrp
                  .ok (.dataValue dp l, ⟨st6, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; omega, hsp6.2⟩)
      | .kwDataMinCardinality =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hnat : parseNat src len st3 with
            | .error e => .error e
            | .ok (n, st4) =>
              have hsp4 := parseNat_spec hsp3.2 hnat
              match hdp : parseIRI src len st4 with
              | .error e => .error e
              | .ok (dp, st5) =>
                have hsp5 := parseIRI_spec hsp4.2 hdp
                match hpk2 : peek src len st5 with
                | .error e => .error e
                | .ok (some ptok, st6) =>
                  have hsp6 := peek_spec hsp5.2 hpk2
                  if ptok.kind == .rparen then
                    have hlt := hsp6.2.1 ptok (hsp6.2.2 ptok rfl)
                    .ok (.dataMin n dp (.datatype literalDatatype),
                      ⟨{ st6 with pos := ptok.nextPos, peeked := none },
                        by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; dsimp; omega,
                        fun _ ht => by cases ht⟩)
                  else
                    match hd : parseDataRange src len st6 hsp6.2.1 with
                    | .error e => .error e
                    | .ok (d, st7) =>
                      have hsp7 := parseDataRange_spec hsp6.2.1 hd
                      match hrp : expectRParen src len st7 with
                      | .error e => .error e
                      | .ok ((), st8) =>
                        have hsp8 := expectRParen_spec hsp7.2 hrp
                        .ok (.dataMin n dp d, ⟨st8, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; have := hsp7.1; have := hsp8.1; omega, hsp8.2⟩)
                | .ok (none, _) => .error "unexpected end of Functional Syntax input"
      | .kwDataMaxCardinality =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hnat : parseNat src len st3 with
            | .error e => .error e
            | .ok (n, st4) =>
              have hsp4 := parseNat_spec hsp3.2 hnat
              match hdp : parseIRI src len st4 with
              | .error e => .error e
              | .ok (dp, st5) =>
                have hsp5 := parseIRI_spec hsp4.2 hdp
                match hpk2 : peek src len st5 with
                | .error e => .error e
                | .ok (some ptok, st6) =>
                  have hsp6 := peek_spec hsp5.2 hpk2
                  if ptok.kind == .rparen then
                    have hlt := hsp6.2.1 ptok (hsp6.2.2 ptok rfl)
                    .ok (.dataMax n dp (.datatype literalDatatype),
                      ⟨{ st6 with pos := ptok.nextPos, peeked := none },
                        by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; dsimp; omega,
                        fun _ ht => by cases ht⟩)
                  else
                    match hd : parseDataRange src len st6 hsp6.2.1 with
                    | .error e => .error e
                    | .ok (d, st7) =>
                      have hsp7 := parseDataRange_spec hsp6.2.1 hd
                      match hrp : expectRParen src len st7 with
                      | .error e => .error e
                      | .ok ((), st8) =>
                        have hsp8 := expectRParen_spec hsp7.2 hrp
                        .ok (.dataMax n dp d, ⟨st8, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; have := hsp7.1; have := hsp8.1; omega, hsp8.2⟩)
                | .ok (none, _) => .error "unexpected end of Functional Syntax input"
      | .kwDataExactCardinality =>
        match hn : nextTok src len st1 with
        | .error e => .error e
        | .ok (_, st2) =>
          have hsp2 := nextTok_spec hsp1.2.1 hn
          match hlp : expectLParen src len st2 with
          | .error e => .error e
          | .ok ((), st3) =>
            have hsp3 := expectLParen_spec hsp2.2 hlp
            match hnat : parseNat src len st3 with
            | .error e => .error e
            | .ok (n, st4) =>
              have hsp4 := parseNat_spec hsp3.2 hnat
              match hdp : parseIRI src len st4 with
              | .error e => .error e
              | .ok (dp, st5) =>
                have hsp5 := parseIRI_spec hsp4.2 hdp
                match hpk2 : peek src len st5 with
                | .error e => .error e
                | .ok (some ptok, st6) =>
                  have hsp6 := peek_spec hsp5.2 hpk2
                  if ptok.kind == .rparen then
                    have hlt := hsp6.2.1 ptok (hsp6.2.2 ptok rfl)
                    .ok (.dataExact n dp (.datatype literalDatatype),
                      ⟨{ st6 with pos := ptok.nextPos, peeked := none },
                        by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; dsimp; omega,
                        fun _ ht => by cases ht⟩)
                  else
                    match hd : parseDataRange src len st6 hsp6.2.1 with
                    | .error e => .error e
                    | .ok (d, st7) =>
                      have hsp7 := parseDataRange_spec hsp6.2.1 hd
                      match hrp : expectRParen src len st7 with
                      | .error e => .error e
                      | .ok ((), st8) =>
                        have hsp8 := expectRParen_spec hsp7.2 hrp
                        .ok (.dataExact n dp d, ⟨st8, by have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1; have := hsp5.1; have := hsp6.1; have := hsp7.1; have := hsp8.1; omega, hsp8.2⟩)
                | .ok (none, _) => .error "unexpected end of Functional Syntax input"
      | _ => .error s!"expected class expression, got {tokRepr src tok}"
    | _ => .error s!"expected class expression, got {tokRepr src tok}"
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"
termination_by (len - st.pos, 0)
decreasing_by
  all_goals
    (try have := hsp1.1); (try have := hsp2.1); (try have := hsp3.1)
    (try have := hsp4.1); (try have := hsp5.1); (try have := hsp6.1)
    exact Prod.Lex.left _ _ (by omega)

def parseClassExprListCore (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st)
    (acc : Array ClassExpr) : Except String (List ClassExpr × NextState len st.pos) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    if tok.kind == .rparen then
      have hlt := hsp1.2.1 tok (hsp1.2.2 tok rfl)
      .ok (acc.toList, ⟨{ st1 with pos := tok.nextPos, peeked := none },
        by have := hsp1.1; dsimp; omega, fun _ ht => by cases ht⟩)
    else
      match parseClassExprCore src len st1 hsp1.2.1 with
      | .error e => .error e
      | .ok (c, ⟨st2, hlt2, hpk2⟩) =>
        match parseClassExprListCore src len st2 hpk2 (acc.push c) with
        | .error e => .error e
        | .ok (cs, ⟨st3, hlt3, hpk3⟩) =>
          .ok (cs, ⟨st3, by have := hsp1.1; omega, hpk3⟩)
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"
termination_by (len - st.pos, 1)
decreasing_by
  · have := hsp1.1; rw [this]; exact Prod.Lex.right _ (by decide)
  · have := hsp1.1; exact Prod.Lex.left _ _ (by omega)
end

@[inline] def parseClassExpr (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (ClassExpr × ParseState) :=
  match parseClassExprCore src len st hpk with
  | .error e => .error e
  | .ok (c, ⟨st', _, _⟩) => .ok (c, st')

private theorem parseClassExpr_spec {src : String} {len : Nat} {st st' : ParseState}
    {c : ClassExpr} (hpk : PeekValid len st)
    (h : parseClassExpr src len st hpk = .ok (c, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseClassExpr at h
  cases hc : parseClassExprCore src len st hpk with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨c', ⟨st1, hlt, hpk1⟩⟩ := res
    simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨hlt, hpk1⟩

def parseAnnotationSubject : Parser AnnotationSubject := fun src len st => do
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

private theorem parseAnnotationSubject_spec {src : String} {len : Nat} {st st' : ParseState}
    {subj : AnnotationSubject} (hpk : PeekValid len st)
    (h : parseAnnotationSubject src len st = .ok (subj, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseAnnotationSubject at h
  obtain ⟨⟨tok, st1⟩, hn, h⟩ := except_bind_ok h
  have ⟨hlt1, hpk1⟩ := nextTok_spec hpk hn
  dsimp only at h
  cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
  all_goals try cases h
  · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
    have ⟨heq2, hpk2⟩ := internSlice_spec hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
    have ⟨heq2, hpk2⟩ := expandIRITok_spec hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
    have ⟨heq2, hpk2⟩ := expandIRITok_spec hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
  · exact ⟨hlt1, hpk1⟩

def parseAnnotationValue : Parser AnnotationValue := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kind == .str then
      let (l, st) ← parseLiteral src len st
      return (.literal l, st)
    else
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
  | none =>
    throw "unexpected end of Functional Syntax input"

private theorem parseAnnotationValue_spec {src : String} {len : Nat} {st st' : ParseState}
    {val : AnnotationValue} (hpk : PeekValid len st)
    (h : parseAnnotationValue src len st = .ok (val, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseAnnotationValue at h
  obtain ⟨⟨tok?, st1⟩, hp, h⟩ := except_bind_ok h
  have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
  cases tok? with
  | none => cases h
  | some tok =>
    simp only at h
    split at h
    · obtain ⟨⟨_, st2⟩, hl, h⟩ := except_bind_ok h
      have ⟨hlt2, hpk2⟩ := parseLiteral_spec hpk1 hl
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩
    · obtain ⟨⟨tok2, st2⟩, hn, h⟩ := except_bind_ok h
      have ⟨hlt2, hpk2⟩ := nextTok_spec hpk1 hn
      dsimp only at h
      cases hk : tok2.kind <;> rw [hk] at h <;> dsimp only at h
      all_goals try cases h
      · obtain ⟨⟨_, st3⟩, hi, h⟩ := except_bind_ok h
        have ⟨heq3, hpk3⟩ := internSlice_spec hpk2 hi
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk3⟩
      · obtain ⟨⟨_, st3⟩, hi, h⟩ := except_bind_ok h
        have ⟨heq3, hpk3⟩ := expandIRITok_spec hpk2 hi
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk3⟩
      · obtain ⟨⟨_, st3⟩, hi, h⟩ := except_bind_ok h
        have ⟨heq3, hpk3⟩ := expandIRITok_spec hpk2 hi
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk3⟩
      · exact ⟨by omega, hpk2⟩

def parseEntityDecl (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (EntityDecl × ParseState) :=
  match hlp : expectLParen src len st with
  | .error e => .error e
  | .ok ((), st1) =>
    have hsp1 := expectLParen_spec hpk hlp
    match skipAnnotations src len st1 hsp1.2 with
    | .error e => .error e
    | .ok ((), st2) =>
      match nextTok src len st2 with
      | .error e => .error e
      | .ok (tok, st3) =>
        let kind? : Option EntityKind := match tok.kw with
          | .kwClass => some .cls
          | .kwObjectProperty => some .objectProperty
          | .kwNamedIndividual => some .namedIndividual
          | .kwAnnotationProperty => some .annotationProperty
          | .kwDataProperty => some .dataProperty
          | .kwDatatype => some .datatype
          | _ => none
        match kind? with
        | none =>
          .error s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr src tok}"
        | some kind => do
          let (_, st4) ← expectLParen src len st3
          let (iri, st5) ← parseIRI src len st4
          let (_, st6) ← expectRParen src len st5
          let (_, st7) ← expectRParen src len st6
          return (⟨kind, iri⟩, st7)

private theorem parseEntityDecl_spec {src : String} {len : Nat} {st st' : ParseState}
    {d : EntityDecl} (hpk : PeekValid len st)
    (h : parseEntityDecl src len st hpk = .ok (d, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseEntityDecl at h
  split at h
  · cases h
  · rename_i st1 hlp
    have ⟨hlt1, hpk1⟩ := expectLParen_spec hpk hlp
    dsimp only at h; split at h
    · cases h
    · rename_i st2 ha
      have ⟨hle2, hpk2⟩ := skipAnnotations_spec hpk1 ha
      split at h
      · cases h
      · rename_i tok st3 hn
        have ⟨hlt3, hpk3⟩ := nextTok_spec hpk2 hn
        split at h
        · cases h
        · obtain ⟨⟨_, st4⟩, hlp2, h⟩ := except_bind_ok h
          have ⟨hlt4, hpk4⟩ := expectLParen_spec hpk3 hlp2
          obtain ⟨⟨_, st5⟩, hi, h⟩ := except_bind_ok h
          have ⟨hlt5, hpk5⟩ := parseIRI_spec hpk4 hi
          obtain ⟨⟨_, st6⟩, hrp1, h⟩ := except_bind_ok h
          have ⟨hlt6, hpk6⟩ := expectRParen_spec hpk5 hrp1
          obtain ⟨⟨_, st7⟩, hrp2, h⟩ := except_bind_ok h
          have ⟨hlt7, hpk7⟩ := expectRParen_spec hpk6 hrp2
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk7⟩

def parseSWRLIArg : Parser SWRL.IArg := fun src len st => do
  let (isVar, st) ← peekIsKwTag .kwVariable src len st
  if isVar then
    let (_, st) ← nextTok src len st
    let (_, st) ← expectLParen src len st
    let (v, st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.var v, st)
  else
    let (ind, st) ← parseIndividual src len st
    return (.ind ind, st)

private theorem parseSWRLIArg_spec {src : String} {len : Nat} {st st' : ParseState}
    {a : SWRL.IArg} (hpk : PeekValid len st)
    (h : parseSWRLIArg src len st = .ok (a, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseSWRLIArg at h
  obtain ⟨⟨isVar, st1⟩, hpk1', h⟩ := except_bind_ok h
  have ⟨heq1, hpk1⟩ : st1.pos = st.pos ∧ PeekValid len st1 := by
    unfold peekIsKwTag at hpk1'
    cases hp : peek src len st with
    | error _ => simp [hp] at hpk1'
    | ok p =>
      obtain ⟨opt, stp⟩ := p; simp only [hp] at hpk1'
      have ⟨heq, hpk', _⟩ := peek_spec hpk hp
      cases opt <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hpk1'; rcases hpk1' with ⟨_, rfl⟩; exact ⟨heq, hpk'⟩)
  dsimp only at h
  split at h
  · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h
    have ⟨hlt2, hpk2⟩ := nextTok_spec hpk1 hn
    obtain ⟨⟨_, st3⟩, hlp, h⟩ := except_bind_ok h
    have ⟨hlt3, hpk3⟩ := expectLParen_spec hpk2 hlp
    obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h
    have ⟨hlt4, hpk4⟩ := parseIRI_spec hpk3 hi
    obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h
    have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  · obtain ⟨⟨_, st2⟩, hi, h⟩ := except_bind_ok h
    have ⟨hlt2, hpk2⟩ := parseIndividual_spec hpk1 hi
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

def parseSWRLDArg : Parser SWRL.DArg := fun src len st => do
  let (isVar, st) ← peekIsKwTag .kwVariable src len st
  if isVar then
    let (_, st) ← nextTok src len st
    let (_, st) ← expectLParen src len st
    let (v, st) ← parseIRI src len st
    let (_, st) ← expectRParen src len st
    return (.var v, st)
  else
    let (l, st) ← parseLiteral src len st
    return (.lit l, st)

private theorem parseSWRLDArg_spec {src : String} {len : Nat} {st st' : ParseState}
    {a : SWRL.DArg} (hpk : PeekValid len st)
    (h : parseSWRLDArg src len st = .ok (a, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseSWRLDArg at h
  obtain ⟨⟨isVar, st1⟩, hpk1', h⟩ := except_bind_ok h
  have ⟨heq1, hpk1⟩ : st1.pos = st.pos ∧ PeekValid len st1 := by
    unfold peekIsKwTag at hpk1'
    cases hp : peek src len st with
    | error _ => simp [hp] at hpk1'
    | ok p =>
      obtain ⟨opt, stp⟩ := p; simp only [hp] at hpk1'
      have ⟨heq, hpk', _⟩ := peek_spec hpk hp
      cases opt <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at hpk1'; rcases hpk1' with ⟨_, rfl⟩; exact ⟨heq, hpk'⟩)
  dsimp only at h
  split at h
  · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h
    have ⟨hlt2, hpk2⟩ := nextTok_spec hpk1 hn
    obtain ⟨⟨_, st3⟩, hlp, h⟩ := except_bind_ok h
    have ⟨hlt3, hpk3⟩ := expectLParen_spec hpk2 hlp
    obtain ⟨⟨_, st4⟩, hi, h⟩ := except_bind_ok h
    have ⟨hlt4, hpk4⟩ := parseIRI_spec hpk3 hi
    obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h
    have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
  · obtain ⟨⟨_, st2⟩, hl, h⟩ := except_bind_ok h
    have ⟨hlt2, hpk2⟩ := parseLiteral_spec hpk1 hl
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk2⟩

def parseSWRLAtom (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (SWRL.SWRLAtom × ParseState) :=
  match hn : nextTok src len st with
  | .error e => .error e
  | .ok (tok, st1) =>
    have hsp1 := nextTok_spec hpk hn
    match tok.kw with
    | .kwClassAtom =>
      match hlp : expectLParen src len st1 with
      | .error e => .error e
      | .ok ((), st2) =>
        have hsp2 := expectLParen_spec hsp1.2 hlp
        match parseClassExpr src len st2 hsp2.2 with
        | .error e => .error e
        | .ok (c, st3) => do
          let (a, st4) ← parseSWRLIArg src len st3
          let (_, st5) ← expectRParen src len st4
          return (.classAtom c a, st5)
    | .kwDataRangeAtom =>
      match hlp : expectLParen src len st1 with
      | .error e => .error e
      | .ok ((), st2) =>
        have hsp2 := expectLParen_spec hsp1.2 hlp
        match parseDataRange src len st2 hsp2.2 with
        | .error e => .error e
        | .ok (dr, st3) => do
          let (a, st4) ← parseSWRLDArg src len st3
          let (_, st5) ← expectRParen src len st4
          return (.dataRangeAtom dr a, st5)
    | .kwObjectPropertyAtom => do
      let (_, st2) ← expectLParen src len st1
      let (r, st3) ← parseObjProp src len st2
      let (a1, st4) ← parseSWRLIArg src len st3
      let (a2, st5) ← parseSWRLIArg src len st4
      let (_, st6) ← expectRParen src len st5
      return (.objectPropertyAtom r a1 a2, st6)
    | .kwDataPropertyAtom => do
      let (_, st2) ← expectLParen src len st1
      let (p, st3) ← parseIRI src len st2
      let (a1, st4) ← parseSWRLIArg src len st3
      let (a2, st5) ← parseSWRLDArg src len st4
      let (_, st6) ← expectRParen src len st5
      return (.dataPropertyAtom p a1 a2, st6)
    | .kwSameIndividualAtom => do
      let (_, st2) ← expectLParen src len st1
      let (a1, st3) ← parseSWRLIArg src len st2
      let (a2, st4) ← parseSWRLIArg src len st3
      let (_, st5) ← expectRParen src len st4
      return (.sameIndividualAtom a1 a2, st5)
    | .kwDifferentIndividualsAtom => do
      let (_, st2) ← expectLParen src len st1
      let (a1, st3) ← parseSWRLIArg src len st2
      let (a2, st4) ← parseSWRLIArg src len st3
      let (_, st5) ← expectRParen src len st4
      return (.differentIndividualsAtom a1 a2, st5)
    | .kwBuiltInAtom =>
      match hlp : expectLParen src len st1 with
      | .error e => .error e
      | .ok ((), st2) =>
        have hsp2 := expectLParen_spec hsp1.2 hlp
        match hb : parseIRI src len st2 with
        | .error e => .error e
        | .ok (b, st3) =>
          have hsp3 := parseIRI_spec hsp2.2 hb
          match parseManyUntilRParen parseSWRLDArg src len
              (fun _ _ _ hpk' h => parseSWRLDArg_spec hpk' h) st3 hsp3.2 with
          | .error e => .error e
          | .ok (args, st4) => .ok (.builtinAtom b args, st4)
    | _ => .error s!"expected SWRL atom keyword, got {tokRepr src tok}"

private theorem parseSWRLAtom_spec {src : String} {len : Nat} {st st' : ParseState}
    {a : SWRL.SWRLAtom} (hpk : PeekValid len st)
    (h : parseSWRLAtom src len st hpk = .ok (a, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseSWRLAtom at h
  split at h
  · cases h
  · rename_i tok st1 hn
    have ⟨hlt1, hpk1⟩ := nextTok_spec hpk hn
    dsimp only at h
    cases hkw : tok.kw <;> rw [hkw] at h <;> dsimp only at h
    all_goals try cases h
    · split at h
      · cases h
      · rename_i st2 hlp; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
        split at h
        · cases h
        · rename_i c st3 hc; have ⟨hlt3, hpk3⟩ := parseClassExpr_spec hpk2 hc
          obtain ⟨⟨_, st4⟩, ha, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_spec hpk3 ha
          obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
    · split at h
      · cases h
      · rename_i st2 hlp; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
        split at h
        · cases h
        · rename_i dr st3 hdr; have ⟨hlt3, hpk3⟩ := parseDataRange_spec hpk2 hdr
          obtain ⟨⟨_, st4⟩, ha, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLDArg_spec hpk3 ha
          obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
    · obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
      obtain ⟨⟨_, st3⟩, hr, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseObjProp_spec hpk2 hr
      obtain ⟨⟨_, st4⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_spec hpk3 ha1
      obtain ⟨⟨_, st5⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := parseSWRLIArg_spec hpk4 ha2
      obtain ⟨⟨_, st6⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt6, hpk6⟩ := expectRParen_spec hpk5 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk6⟩
    · obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
      obtain ⟨⟨_, st3⟩, hp, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseIRI_spec hpk2 hp
      obtain ⟨⟨_, st4⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_spec hpk3 ha1
      obtain ⟨⟨_, st5⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := parseSWRLDArg_spec hpk4 ha2
      obtain ⟨⟨_, st6⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt6, hpk6⟩ := expectRParen_spec hpk5 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk6⟩
    · obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
      obtain ⟨⟨_, st3⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseSWRLIArg_spec hpk2 ha1
      obtain ⟨⟨_, st4⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_spec hpk3 ha2
      obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
    · obtain ⟨⟨_, st2⟩, hlp, h⟩ := except_bind_ok h; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
      obtain ⟨⟨_, st3⟩, ha1, h⟩ := except_bind_ok h; have ⟨hlt3, hpk3⟩ := parseSWRLIArg_spec hpk2 ha1
      obtain ⟨⟨_, st4⟩, ha2, h⟩ := except_bind_ok h; have ⟨hlt4, hpk4⟩ := parseSWRLIArg_spec hpk3 ha2
      obtain ⟨⟨_, st5⟩, hrp, h⟩ := except_bind_ok h; have ⟨hlt5, hpk5⟩ := expectRParen_spec hpk4 hrp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ⟨by omega, hpk5⟩
    · split at h
      · cases h
      · rename_i st2 hlp; have ⟨hlt2, hpk2⟩ := expectLParen_spec hpk1 hlp
        split at h
        · cases h
        · rename_i b st3 hb; have ⟨hlt3, hpk3⟩ := parseIRI_spec hpk2 hb
          split at h
          · cases h
          · rename_i args st4 hm
            have ⟨hlt4, hpk4⟩ := parseManyUntilRParenGo_spec hpk3 hm
            injection h with h'; injection h' with _ h2; subst h2
            exact ⟨by omega, hpk4⟩

def parseSWRLAtomsGo (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st)
    (acc : Array SWRL.SWRLAtom) : Except String (List SWRL.SWRLAtom × ParseState) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    if tok.kind == .rparen then
      .ok (acc.toList, { st1 with pos := tok.nextPos, peeked := none })
    else
      match ha : parseSWRLAtom src len st1 hsp1.2.1 with
      | .error e => .error e
      | .ok (a, st2) =>
        have hsp2 := parseSWRLAtom_spec hsp1.2.1 ha
        parseSWRLAtomsGo src len st2 hsp2.2 (acc.push a)
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"
termination_by len - st.pos
decreasing_by
  have := hsp1.1; have := hsp2.1; omega

private theorem parseSWRLAtomsGo_spec {src : String} {len : Nat} {st st' : ParseState}
    {acc : Array SWRL.SWRLAtom} {xs : List SWRL.SWRLAtom} (hpk : PeekValid len st)
    (h : parseSWRLAtomsGo src len st hpk acc = .ok (xs, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  suffices ∀ n st (hpk : PeekValid len st) acc, len - st.pos ≤ n →
      parseSWRLAtomsGo src len st hpk acc = .ok (xs, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st' from
    this (len - st.pos) st hpk acc (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro st hpk acc hle h; rw [parseSWRLAtomsGo] at h
    split at h
    · cases h
    · rename_i tok st1 hp
      have ⟨heq1, hpk1, htok1⟩ := peek_spec hpk hp
      dsimp only at h; split at h
      · have hlt := hpk1 tok (htok1 tok rfl); omega
      · split at h
        · cases h
        · rename_i a st2 ha; have ⟨hlt2, _⟩ := parseSWRLAtom_spec hpk1 ha; omega
    · cases h
  | succ n ih =>
    intro st hpk acc hle h; rw [parseSWRLAtomsGo] at h
    split at h
    · cases h
    · rename_i tok st1 hp
      have ⟨heq1, hpk1, htok1⟩ := peek_spec hpk hp
      dsimp only at h; split at h
      · injection h with h'; injection h' with _ h2; subst h2
        have hlt := hpk1 tok (htok1 tok rfl)
        exact ⟨by dsimp; omega, fun _ ht => by cases ht⟩
      · split at h
        · cases h
        · rename_i a st2 ha
          have ⟨hlt2, hpk2⟩ := parseSWRLAtom_spec hpk1 ha
          have ⟨hlt3, hpk3⟩ := ih st2 hpk2 (acc.push a) (by omega) h
          exact ⟨by omega, hpk3⟩
    · cases h

def parseSWRLRule (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (SWRL.SWRLRule × ParseState) :=
  match hlp1 : expectLParen src len st with
  | .error e => .error e
  | .ok ((), st1) =>
    have hsp1 := expectLParen_spec hpk hlp1
    match ha : skipAnnotations src len st1 hsp1.2 with
    | .error e => .error e
    | .ok ((), st2) =>
      have hsp2 := skipAnnotations_spec hsp1.2 ha
      match hbn : nextTok src len st2 with
      | .error e => .error e
      | .ok (btok, st3) =>
        if btok.kw != .kwBody then
          .error s!"expected 'Body' in DLSafeRule, got {tokRepr src btok}"
        else
          have hsp3 := nextTok_spec hsp2.2 hbn
          match hlp2 : expectLParen src len st3 with
          | .error e => .error e
          | .ok ((), st4) =>
            have hsp4 := expectLParen_spec hsp3.2 hlp2
            match hb : parseSWRLAtomsGo src len st4 hsp4.2 #[] with
            | .error e => .error e
            | .ok (body, st5) =>
              have hsp5 := parseSWRLAtomsGo_spec hsp4.2 hb
              match hhn : nextTok src len st5 with
              | .error e => .error e
              | .ok (htok, st6) =>
                if htok.kw != .kwHead then
                  .error s!"expected 'Head' in DLSafeRule, got {tokRepr src htok}"
                else
                  have hsp6 := nextTok_spec hsp5.2 hhn
                  match hlp3 : expectLParen src len st6 with
                  | .error e => .error e
                  | .ok ((), st7) =>
                    have hsp7 := expectLParen_spec hsp6.2 hlp3
                    match parseSWRLAtomsGo src len st7 hsp7.2 #[] with
                    | .error e => .error e
                    | .ok (head, st8) =>
                      match expectRParen src len st8 with
                      | .error e => .error e
                      | .ok ((), st9) => .ok ({ body, head }, st9)

private theorem parseSWRLRule_spec {src : String} {len : Nat} {st st' : ParseState}
    {r : SWRL.SWRLRule} (hpk : PeekValid len st)
    (h : parseSWRLRule src len st hpk = .ok (r, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseSWRLRule at h
  split at h; · cases h
  rename_i st1 hlp1; have ⟨hlt1, hpk1⟩ := expectLParen_spec hpk hlp1
  dsimp only at h; split at h; · cases h
  rename_i st2 ha; have ⟨hle2, hpk2⟩ := skipAnnotations_spec hpk1 ha
  split at h; · cases h
  rename_i btok st3 hbn
  split at h; · cases h
  have ⟨hlt3, hpk3⟩ := nextTok_spec hpk2 hbn
  split at h; · cases h
  rename_i st4 hlp2; have ⟨hlt4, hpk4⟩ := expectLParen_spec hpk3 hlp2
  (try dsimp only at h); split at h; · cases h
  rename_i body st5 hb; have ⟨hlt5, hpk5⟩ := parseSWRLAtomsGo_spec hpk4 hb
  (try dsimp only at h); split at h; · cases h
  rename_i htok st6 hhn
  split at h; · cases h
  have ⟨hlt6, hpk6⟩ := nextTok_spec hpk5 hhn
  (try dsimp only at h); split at h; · cases h
  rename_i st7 hlp3; have ⟨hlt7, hpk7⟩ := expectLParen_spec hpk6 hlp3
  (try dsimp only at h); split at h; · cases h
  rename_i head st8 hh; have ⟨hlt8, hpk8⟩ := parseSWRLAtomsGo_spec hpk7 hh
  split at h; · cases h
  rename_i st9 hrp; have ⟨hlt9, hpk9⟩ := expectRParen_spec hpk8 hrp
  injection h with h'; injection h' with _ h2; subst h2
  exact ⟨by omega, hpk9⟩

inductive ParsedItem where
  | logical (ax : Axiom)
  | decl (d : EntityDecl)
  | annot (a : AnnotationAxiom)
  | rule (r : SWRL.SWRLRule)
  | ontAnnot

@[inline] def parseAxiomOpen (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (NextState len st.pos) :=
  match hlp : expectLParen src len st with
  | .error e => .error e
  | .ok ((), st1) =>
    have hsp1 := expectLParen_spec hpk hlp
    match ha : skipAnnotations src len st1 hsp1.2 with
    | .error e => .error e
    | .ok ((), st2) =>
      have hsp2 := skipAnnotations_spec hsp1.2 ha
      .ok ⟨st2, by omega, hsp2.2⟩

@[inline] def stepNext {α : Type} (p : Parser α)
    (hp : ∀ src len st x st', PeekValid len st → p src len st = .ok (x, st') →
      len - st'.pos < len - st.pos ∧ PeekValid len st')
    (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (α × NextState len st.pos) :=
  match h : p src len st with
  | .error e => .error e
  | .ok (x, st') =>
    have hsp := hp src len st x st' hpk h
    .ok (x, ⟨st', hsp.1, hsp.2⟩)

def parseItemCore (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (ParsedItem × NextState len st.pos) :=
  match hn : nextTok src len st with
  | .error e => .error e
  | .ok (tok, st1) =>
    have hsp1 := nextTok_spec hpk hn
    match tok.kw with
    | .kwSubClassOf => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (a, ⟨st4, h4, hpk4⟩) ← parseClassExprCore src len st3 hpk3
      let (b, ⟨st5, h5, hpk5⟩) ← parseClassExprCore src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.subClassOf a b), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwDeclaration =>
      match hd : parseEntityDecl src len st1 hsp1.2 with
      | .error e => .error e
      | .ok (d, st2) =>
        have hsp2 := parseEntityDecl_spec hsp1.2 hd
        .ok (.decl d, ⟨st2, by have := hsp1.1; have := hsp2.1; omega, hsp2.2⟩)
    | .kwAnnotationAssertion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (prop, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (subj, ⟨st5, h5, hpk5⟩) ← stepNext parseAnnotationSubject (fun _ _ _ _ _ => parseAnnotationSubject_spec) src len st4 hpk4
      let (val, ⟨st6, h6, hpk6⟩) ← stepNext parseAnnotationValue (fun _ _ _ _ _ => parseAnnotationValue_spec) src len st5 hpk5
      let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st6 hpk6
      return (.annot (.assertion prop subj val), ⟨st7, by have := hsp1.1; omega, hpk7⟩)
    | .kwEquivalentClasses => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (cs, ⟨st4, h4, hpk4⟩) ← parseClassExprListCore src len st3 hpk3 #[]
      if cs.length < 2 then throw "EquivalentClasses requires at least 2 arguments"
      else return (.logical (.equivalentClasses cs), ⟨st4, by have := hsp1.1; omega, hpk4⟩)
    | .kwDisjointClasses => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (cs, ⟨st4, h4, hpk4⟩) ← parseClassExprListCore src len st3 hpk3 #[]
      if cs.length < 2 then throw "DisjointClasses requires at least 2 arguments"
      else return (.logical (.disjointClasses cs), ⟨st4, by have := hsp1.1; omega, hpk4⟩)
    | .kwClassAssertion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (c, ⟨st4, h4, hpk4⟩) ← parseClassExprCore src len st3 hpk3
      let (a, ⟨st5, h5, hpk5⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.classAssertion c a), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwObjectPropertyAssertion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let (a, ⟨st5, h5, hpk5⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st4 hpk4
      let (b, ⟨st6, h6, hpk6⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st5 hpk5
      let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st6 hpk6
      return (.logical (.objectAssertion r a b), ⟨st7, by have := hsp1.1; omega, hpk7⟩)
    | .kwDataPropertyAssertion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (dp, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (a, ⟨st5, h5, hpk5⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st4 hpk4
      let (l, ⟨st6, h6, hpk6⟩) ← stepNext parseLiteral (fun _ _ _ _ _ => parseLiteral_spec) src len st5 hpk5
      let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st6 hpk6
      return (.logical (.dataAssertion dp a l), ⟨st7, by have := hsp1.1; omega, hpk7⟩)
    | .kwAnnotation =>
      match hb : skipBalanced src len st1 hsp1.2 with
      | .error e => .error e
      | .ok ((), st2) =>
        have hsp2 := skipBalanced_spec hsp1.2 hb
        .ok (.ontAnnot, ⟨st2, by have := hsp1.1; have := hsp2.1; omega, hsp2.2⟩)
    | .kwSubObjectPropertyOf => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hpkc : peek src len st3 with
      | .error e => .error e
      | .ok (tok?, st4) =>
        have hsp4 := peek_spec hpk3 hpkc
        if tok?.map (·.kw) == some .kwObjectPropertyChain then do
          let (_, ⟨st5, h5, hpk5⟩) ← stepNext nextTok (fun _ _ _ _ _ => nextTok_spec) src len st4 hsp4.2.1
          let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectLParen (fun _ _ _ _ _ => expectLParen_spec) src len st5 hpk5
          match hm : parseAtLeastTwo "ObjectPropertyChain" parseObjProp src len
              (fun _ _ _ hpk' h => parseObjProp_spec hpk' h) st6 hpk6 with
          | .error e => .error e
          | .ok (rs, st7) => do
            have hsp7 := parseAtLeastTwo_spec hpk6 hm
            let (sup, ⟨st8, h8, hpk8⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st7 hsp7.2
            let ((), ⟨st9, h9, hpk9⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st8 hpk8
            return (.logical (.subObjectPropertyChain rs sup), ⟨st9, by have := hsp1.1; have := hsp4.1; have := hsp7.1; omega, hpk9⟩)
        else do
          let (r, ⟨st5, h5, hpk5⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st4 hsp4.2.1
          let (s', ⟨st6, h6, hpk6⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st5 hpk5
          let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st6 hpk6
          return (.logical (.subObjectProperty r s'), ⟨st7, by have := hsp1.1; have := hsp4.1; omega, hpk7⟩)
    | .kwObjectPropertyDomain => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let (c, ⟨st5, h5, hpk5⟩) ← parseClassExprCore src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.objectPropertyDomain r c), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwObjectPropertyRange => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let (c, ⟨st5, h5, hpk5⟩) ← parseClassExprCore src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.objectPropertyRange r c), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwSubAnnotationPropertyOf => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (sub, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (sup, ⟨st5, h5, hpk5⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.annot (.subProperty sub sup), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwAnnotationPropertyDomain => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (prop, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (dom, ⟨st5, h5, hpk5⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.annot (.domain prop dom), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwAnnotationPropertyRange => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (prop, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (rng, ⟨st5, h5, hpk5⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.annot (.range prop rng), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwDisjointUnion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (h, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (cs, ⟨st5, h5, hpk5⟩) ← parseClassExprListCore src len st4 hpk4 #[]
      if cs.length < 2 then throw "DisjointUnion requires at least 2 arguments"
      else return (.logical (.disjointUnion h cs), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwEquivalentObjectProperties => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hm : parseAtLeastTwo "EquivalentObjectProperties" parseObjProp src len
          (fun _ _ _ hpk' h => parseObjProp_spec hpk' h) st3 hpk3 with
      | .error e => .error e
      | .ok (rs, st4) =>
        have hsp4 := parseAtLeastTwo_spec hpk3 hm
        .ok (.logical (.equivalentObjectProperties rs), ⟨st4, by have := hsp1.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwDisjointObjectProperties => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hm : parseAtLeastTwo "DisjointObjectProperties" parseObjProp src len
          (fun _ _ _ hpk' h => parseObjProp_spec hpk' h) st3 hpk3 with
      | .error e => .error e
      | .ok (rs, st4) =>
        have hsp4 := parseAtLeastTwo_spec hpk3 hm
        .ok (.logical (.disjointObjectProperties rs), ⟨st4, by have := hsp1.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwInverseObjectProperties => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let (s', ⟨st5, h5, hpk5⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.inverseObjectProperties r s'), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwFunctionalObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.functionalObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwInverseFunctionalObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.inverseFunctionalObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwReflexiveObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.reflexiveObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwIrreflexiveObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.irreflexiveObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwSymmetricObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.symmetricObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwAsymmetricObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.asymmetricObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwTransitiveObjectProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.transitiveObjectProperty r), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwSubDataPropertyOf => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (s', ⟨st5, h5, hpk5⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.subDataProperty r s'), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwEquivalentDataProperties => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hm : parseAtLeastTwo "EquivalentDataProperties" parseIRI src len
          (fun _ _ _ hpk' h => parseIRI_spec hpk' h) st3 hpk3 with
      | .error e => .error e
      | .ok (ds, st4) =>
        have hsp4 := parseAtLeastTwo_spec hpk3 hm
        .ok (.logical (.equivalentDataProperties ds), ⟨st4, by have := hsp1.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwDisjointDataProperties => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hm : parseAtLeastTwo "DisjointDataProperties" parseIRI src len
          (fun _ _ _ hpk' h => parseIRI_spec hpk' h) st3 hpk3 with
      | .error e => .error e
      | .ok (ds, st4) =>
        have hsp4 := parseAtLeastTwo_spec hpk3 hm
        .ok (.logical (.disjointDataProperties ds), ⟨st4, by have := hsp1.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwDataPropertyDomain => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (dp, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (c, ⟨st5, h5, hpk5⟩) ← parseClassExprCore src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.dataPropertyDomain dp c), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwDataPropertyRange => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (dp, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (d, ⟨st5, h5, hpk5⟩) ← parseDataRangeCore src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.dataPropertyRange dp d), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwFunctionalDataProperty => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (dp, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st4 hpk4
      return (.logical (.functionalDataProperty dp), ⟨st5, by have := hsp1.1; omega, hpk5⟩)
    | .kwDatatypeDefinition => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (dt, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (d, ⟨st5, h5, hpk5⟩) ← parseDataRangeCore src len st4 hpk4
      let ((), ⟨st6, h6, hpk6⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st5 hpk5
      return (.logical (.datatypeDefinition dt d), ⟨st6, by have := hsp1.1; omega, hpk6⟩)
    | .kwHasKey => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (c, ⟨st4, h4, hpk4⟩) ← parseClassExprCore src len st3 hpk3
      let ((), ⟨st5, h5, hpk5⟩) ← stepNext expectLParen (fun _ _ _ _ _ => expectLParen_spec) src len st4 hpk4
      match hos : parseManyUntilRParen parseObjProp src len
          (fun _ _ _ hpk' h => parseObjProp_spec hpk' h) st5 hpk5 with
      | .error e => .error e
      | .ok (os, st6) => do
        have hsp6 := parseManyUntilRParenGo_spec hpk5 hos
        let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectLParen (fun _ _ _ _ _ => expectLParen_spec) src len st6 hsp6.2
        match hds : parseManyUntilRParen parseIRI src len
            (fun _ _ _ hpk' h => parseIRI_spec hpk' h) st7 hpk7 with
        | .error e => .error e
        | .ok (ds, st8) => do
          have hsp8 := parseManyUntilRParenGo_spec hpk7 hds
          let ((), ⟨st9, h9, hpk9⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st8 hsp8.2
          return (.logical (.hasKey c os ds), ⟨st9, by have := hsp1.1; have := hsp6.1; have := hsp8.1; omega, hpk9⟩)
    | .kwSameIndividual => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hm : parseAtLeastTwo "SameIndividual" parseIndividual src len
          (fun _ _ _ hpk' h => parseIndividual_spec hpk' h) st3 hpk3 with
      | .error e => .error e
      | .ok (inds, st4) =>
        have hsp4 := parseAtLeastTwo_spec hpk3 hm
        .ok (.logical (.sameIndividuals inds), ⟨st4, by have := hsp1.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwDifferentIndividuals => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      match hm : parseAtLeastTwo "DifferentIndividuals" parseIndividual src len
          (fun _ _ _ hpk' h => parseIndividual_spec hpk' h) st3 hpk3 with
      | .error e => .error e
      | .ok (inds, st4) =>
        have hsp4 := parseAtLeastTwo_spec hpk3 hm
        .ok (.logical (.differentIndividuals inds), ⟨st4, by have := hsp1.1; have := hsp4.1; omega, hsp4.2⟩)
    | .kwNegativeObjectPropertyAssertion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (r, ⟨st4, h4, hpk4⟩) ← stepNext parseObjProp (fun _ _ _ _ _ => parseObjProp_spec) src len st3 hpk3
      let (a, ⟨st5, h5, hpk5⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st4 hpk4
      let (b, ⟨st6, h6, hpk6⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st5 hpk5
      let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st6 hpk6
      return (.logical (.negativeObjectAssertion r a b), ⟨st7, by have := hsp1.1; omega, hpk7⟩)
    | .kwNegativeDataPropertyAssertion => do
      let ⟨st3, h3, hpk3⟩ ← parseAxiomOpen src len st1 hsp1.2
      let (dp, ⟨st4, h4, hpk4⟩) ← stepNext parseIRI (fun _ _ _ _ _ => parseIRI_spec) src len st3 hpk3
      let (a, ⟨st5, h5, hpk5⟩) ← stepNext parseIndividual (fun _ _ _ _ _ => parseIndividual_spec) src len st4 hpk4
      let (l, ⟨st6, h6, hpk6⟩) ← stepNext parseLiteral (fun _ _ _ _ _ => parseLiteral_spec) src len st5 hpk5
      let ((), ⟨st7, h7, hpk7⟩) ← stepNext expectRParen (fun _ _ _ _ _ => expectRParen_spec) src len st6 hpk6
      return (.logical (.negativeDataAssertion dp a l), ⟨st7, by have := hsp1.1; omega, hpk7⟩)
    | .kwDLSafeRule =>
      match hr : parseSWRLRule src len st1 hsp1.2 with
      | .error e => .error e
      | .ok (r, st2) =>
        have hsp2 := parseSWRLRule_spec hsp1.2 hr
        .ok (.rule r, ⟨st2, by have := hsp1.1; have := hsp2.1; omega, hsp2.2⟩)
    | _ => .error s!"expected axiom keyword, got {tokRepr src tok}"

@[inline] def parseItem (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (ParsedItem × ParseState) :=
  match parseItemCore src len st hpk with
  | .error e => .error e
  | .ok (it, ⟨st', _, _⟩) => .ok (it, st')

private theorem parseItem_spec {src : String} {len : Nat} {st st' : ParseState}
    {it : ParsedItem} (hpk : PeekValid len st)
    (h : parseItem src len st hpk = .ok (it, st')) :
    len - st'.pos < len - st.pos ∧ PeekValid len st' := by
  unfold parseItem at h
  cases hc : parseItemCore src len st hpk with
  | error _ => simp [hc] at h
  | ok res =>
    obtain ⟨it', ⟨st1, hlt, hpk1⟩⟩ := res
    simp only [hc, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨hlt, hpk1⟩

/-- Extension E1: add `pfx := iri`, shadowing any previous binding (including standard
    prefixes); clears expansion caches so subsequent lookups see the new IRI. -/
def addPrefix (pfx : String) (iri : IRI) : Parser Unit := fun _ _ st =>
  let { pos, peeked, prefixes, prefixIndex, expanded := _, iriPool, iriSlicePool,
        expandedSlice := _, iriBudget, docId } := st
  let prefixIndex := prefixIndex.insert pfx iri
  .ok ((), { pos, peeked, prefixes := (pfx, iri) :: prefixes, prefixIndex, expanded := {},
             iriPool, iriSlicePool, expandedSlice := {}, iriBudget, docId })

private theorem addPrefix_spec {pfx : String} {iri : IRI} {src : String} {len : Nat}
    {st st' : ParseState} (hpk : PeekValid len st)
    (h : addPrefix pfx iri src len st = .ok ((), st')) :
    st'.pos = st.pos ∧ PeekValid len st' := by
  unfold addPrefix at h
  cases st; simp only [Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩; exact ⟨rfl, hpk⟩

def parsePrefixDecls (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String (Unit × ParseState) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    if tok.kw != .kwPrefix then .ok ((), st1)
    else
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match hpfx : nextTok src len st3 with
          | .error e => .error e
          | .ok (pfxTok, st4) =>
            if pfxTok.kind != .prefixName then
              .error s!"expected prefix name ending with ':', got {tokRepr src pfxTok}"
            else
              have hsp4 := nextTok_spec hsp3.2 hpfx
              let pfx := rawExtract src pfxTok.start (pfxTok.stop - 1)
              match heq : nextTok src len st4 with
              | .error e => .error e
              | .ok (eqTok, st5) =>
                if eqTok.kind != .eq then
                  .error s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}"
                else
                  have hsp5 := nextTok_spec hsp4.2 heq
                  match hiri : nextTok src len st5 with
                  | .error e => .error e
                  | .ok (iriTok, st6) =>
                    if iriTok.kind != .iri then
                      .error s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
                    else
                      have hsp6 := nextTok_spec hsp5.2 hiri
                      match hint : internSlice iriTok src len st6 with
                      | .error e => .error e
                      | .ok (iri, st7) =>
                        have hsp7 := internSlice_spec hsp6.2 hint
                        match hrp : expectRParen src len st7 with
                        | .error e => .error e
                        | .ok ((), st8) =>
                          have hsp8 := expectRParen_spec hsp7.2 hrp
                          match hadd : addPrefix pfx iri src len st8 with
                          | .error e => .error e
                          | .ok ((), st9) =>
                            have hsp9 := addPrefix_spec hsp8.2 hadd
                            parsePrefixDecls src len st9 hsp9.2
  | .ok (none, st1) => .ok ((), st1)
termination_by len - st.pos
decreasing_by
  have := hsp1.1; have := hsp2.1; have := hsp3.1; have := hsp4.1
  have := hsp5.1; have := hsp6.1; have := hsp7.1; have := hsp8.1; have := hsp9.1
  omega

private theorem parsePrefixDecls_spec {src : String} {len : Nat} {st st' : ParseState}
    (hpk : PeekValid len st) (h : parsePrefixDecls src len st hpk = .ok ((), st')) :
    PeekValid len st' := by
  suffices ∀ n st (hpk : PeekValid len st), len - st.pos ≤ n →
      parsePrefixDecls src len st hpk = .ok ((), st') → PeekValid len st' from
    this (len - st.pos) st hpk (Nat.le_refl _) h
  intro n; induction n with
  | zero =>
    intro st hpk hle h; rw [parsePrefixDecls] at h
    split at h; · cases h
    · rename_i tok st1 hp; have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
      dsimp only at h; split at h
      · injection h with h'; injection h' with _ h2; subst h2; exact hpk1
      · split at h; · cases h
        rename_i _ st2 hn; have ⟨hlt2, _⟩ := nextTok_spec hpk1 hn; omega
    · rename_i st1 hp; have ⟨_, hpk1, _⟩ := peek_spec hpk hp
      injection h with h'; injection h' with _ h2; subst h2; exact hpk1
  | succ n ih =>
    intro st hpk hle h; rw [parsePrefixDecls] at h
    split at h; · cases h
    · rename_i tok st1 hp; have ⟨heq1, hpk1, _⟩ := peek_spec hpk hp
      dsimp only at h; split at h
      · injection h with h'; injection h' with _ h2; subst h2; exact hpk1
      · split at h; · cases h
        rename_i _ st2 hn; have ⟨hlt2, hpk2⟩ := nextTok_spec hpk1 hn
        split at h; · cases h
        rename_i st3 hlp; have ⟨hlt3, hpk3⟩ := expectLParen_spec hpk2 hlp
        (try dsimp only at h); split at h; · cases h
        rename_i pfxTok st4 hpfx
        split at h; · cases h
        have ⟨hlt4, hpk4⟩ := nextTok_spec hpk3 hpfx
        (try dsimp only at h); split at h; · cases h
        rename_i eqTok st5 heq
        split at h; · cases h
        have ⟨hlt5, hpk5⟩ := nextTok_spec hpk4 heq
        (try dsimp only at h); split at h; · cases h
        rename_i iriTok st6 hiri
        split at h; · cases h
        have ⟨hlt6, hpk6⟩ := nextTok_spec hpk5 hiri
        (try dsimp only at h); split at h; · cases h
        rename_i iri st7 hint; have ⟨heq7, hpk7⟩ := internSlice_spec hpk6 hint
        (try dsimp only at h); split at h; · cases h
        rename_i st8 hrp; have ⟨hlt8, hpk8⟩ := expectRParen_spec hpk7 hrp
        (try dsimp only at h); split at h; · cases h
        rename_i st9 hadd; have ⟨heq9, hpk9⟩ := addPrefix_spec hpk8 hadd
        exact ih st9 hpk9 (by omega) h
    · rename_i st1 hp; have ⟨_, hpk1, _⟩ := peek_spec hpk hp
      injection h with h'; injection h' with _ h2; subst h2; exact hpk1

def parseOptionalHeaderIRI : Parser (Option IRI) := fun src len st => do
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

private theorem parseOptionalHeaderIRI_spec {src : String} {len : Nat} {st st' : ParseState}
    {opt : Option IRI} (hpk : PeekValid len st)
    (h : parseOptionalHeaderIRI src len st = .ok (opt, st')) : PeekValid len st' := by
  unfold parseOptionalHeaderIRI at h
  obtain ⟨⟨tok?, st1⟩, hp, h⟩ := except_bind_ok h
  have ⟨_, hpk1, _⟩ := peek_spec hpk hp
  dsimp only at h
  cases tok? with
  | none =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact hpk1
  | some tok =>
    dsimp only at h
    cases hk : tok.kind <;> rw [hk] at h <;> dsimp only at h
    all_goals try (
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact hpk1)
    · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h; have ⟨_, hpk2⟩ := nextTok_spec hpk1 hn
      obtain ⟨⟨_, st3⟩, hi, h⟩ := except_bind_ok h; have ⟨_, hpk3⟩ := internSlice_spec hpk2 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact hpk3
    · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h; have ⟨_, hpk2⟩ := nextTok_spec hpk1 hn
      obtain ⟨⟨_, st3⟩, hi, h⟩ := except_bind_ok h; have ⟨_, hpk3⟩ := expandIRITok_spec hpk2 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact hpk3
    · obtain ⟨⟨_, st2⟩, hn, h⟩ := except_bind_ok h; have ⟨_, hpk2⟩ := nextTok_spec hpk1 hn
      obtain ⟨⟨_, st3⟩, hi, h⟩ := except_bind_ok h; have ⟨_, hpk3⟩ := expandIRITok_spec hpk2 hi
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact hpk3

/-! ### 5. Parallel Top-Level Body Parsing (Stage 2) -/

def parallelMinBytes : Nat := 1024 * 1024 -- 1 MiB
def maxParallelChunks : Nat := 16

structure ChunkResult where
  imps : Array IRI
  decls : Array EntityDecl
  annots : Array AnnotationAxiom
  axioms : Array Axiom
  rules : Array SWRL.SWRLRule
  /-- `iriBudget` at the end of the chunk. -/
  iriLeft : Nat

def scanChunkSkipIRI (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) : Nat :=
  if hlt : p < len then
    if s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop) == 0x3E then p + 1
    else scanChunkSkipIRI s len (p + 1) hstop
  else p
termination_by len - p

private theorem scanChunkSkipIRI_ge (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) :
    p ≤ scanChunkSkipIRI s len p hstop := by
  suffices ∀ n p, len - p ≤ n → p ≤ scanChunkSkipIRI s len p hstop from
    this (len - p) p (Nat.le_refl _)
  intro n; induction n with
  | zero => intro p hp; rw [scanChunkSkipIRI]; simp [show ¬ p < len by omega]
  | succ n ih =>
    intro p hp; rw [scanChunkSkipIRI]; split
    · split; · omega
      · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega))
    · exact Nat.le_refl p

def scanChunkSkipStr (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) : Option Nat :=
  if hlt : p < len then
    let bi := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if bi == 0x22 then some (p + 1)
    else if bi == 0x5C then
      if hlt2 : p + 1 < len then
        let b2 := s.getUTF8Byte ⟨p + 1⟩ (Nat.lt_of_lt_of_le hlt2 hstop)
        if b2 == 0x22 || b2 == 0x5C then scanChunkSkipStr s len (p + 2) hstop
        else none
      else none
    else scanChunkSkipStr s len (p + 1) hstop
  else none
termination_by len - p

private theorem scanChunkSkipStr_gt {s : String} {len p p' : Nat} {hstop : len ≤ s.utf8ByteSize}
    (h : scanChunkSkipStr s len p hstop = some p') : p < p' := by
  suffices ∀ n p, len - p ≤ n → scanChunkSkipStr s len p hstop = some p' → p < p' from
    this (len - p) p (Nat.le_refl _) h
  intro n; induction n with
  | zero => intro p hp h; rw [scanChunkSkipStr] at h; simp [show ¬ p < len by omega] at h
  | succ n ih =>
    intro p hp h; rw [scanChunkSkipStr] at h; split at h
    · dsimp only at h
      split at h
      · injection h with h'; subst h'; exact Nat.lt_succ_self p
      · split at h
        · split at h
          · split at h
            · exact Nat.lt_trans (by omega) (ih (p + 2) (by omega) h)
            · cases h
          · cases h
        · exact Nat.lt_trans (Nat.lt_succ_self p) (ih (p + 1) (by omega) h)
    · cases h

def scanChunkSkipComment (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) : Nat :=
  if hlt : p < len then
    let b := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if b == 0x0A || b == 0x0D then p + 1
    else scanChunkSkipComment s len (p + 1) hstop
  else p
termination_by len - p

private theorem scanChunkSkipComment_ge (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) :
    p ≤ scanChunkSkipComment s len p hstop := by
  suffices ∀ n p, len - p ≤ n → p ≤ scanChunkSkipComment s len p hstop from
    this (len - p) p (Nat.le_refl _)
  intro n; induction n with
  | zero => intro p hp; rw [scanChunkSkipComment]; simp [show ¬ p < len by omega]
  | succ n ih =>
    intro p hp; rw [scanChunkSkipComment]; split
    · dsimp only; split; · omega
      · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega))
    · exact Nat.le_refl p

def scanChunkSkipWord (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) : Nat :=
  if hlt : p < len then
    if wordByteClass (s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)) != 0 then
      scanChunkSkipWord s len (p + 1) hstop
    else p
  else p
termination_by len - p

private theorem scanChunkSkipWord_ge (s : String) (len p : Nat) (hstop : len ≤ s.utf8ByteSize) :
    p ≤ scanChunkSkipWord s len p hstop := by
  suffices ∀ n p, len - p ≤ n → p ≤ scanChunkSkipWord s len p hstop from
    this (len - p) p (Nat.le_refl _)
  intro n; induction n with
  | zero => intro p hp; rw [scanChunkSkipWord]; simp [show ¬ p < len by omega]
  | succ n ih =>
    intro p hp; rw [scanChunkSkipWord]; split
    · split
      · exact Nat.le_trans (Nat.le_succ p) (ih (p + 1) (by omega))
      · exact Nat.le_refl p
    · exact Nat.le_refl p

def scanChunkBoundariesGo (s : String) (len chunkBytes p depth nextTarget : Nat)
    (hstop : len ≤ s.utf8ByteSize) (splits : Array Nat) : Option (Array Nat × Nat) :=
  if hlt : p < len then
    let b := s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hlt hstop)
    if b == 0x3C then -- '<'
      let p' := scanChunkSkipIRI s len (p + 1) hstop
      if p' >= len && (p' == 0 || byteAt s (p' - 1) != 0x3E) then none
      else scanChunkBoundariesGo s len chunkBytes p' depth nextTarget hstop splits
    else if b == 0x28 then -- '('
      scanChunkBoundariesGo s len chunkBytes (p + 1) (depth + 1) nextTarget hstop splits
    else if b == 0x29 then -- ')'
      if depth == 0 then some (splits, p)
      else
        let d' := depth - 1
        let p' := p + 1
        if d' == 0 && p' >= nextTarget then
          scanChunkBoundariesGo s len chunkBytes p' d' (p' + chunkBytes) hstop (splits.push p')
        else
          scanChunkBoundariesGo s len chunkBytes p' d' nextTarget hstop splits
    else if isAsciiWS b then
      scanChunkBoundariesGo s len chunkBytes (p + 1) depth nextTarget hstop splits
    else if b == 0x22 then -- '"'
      match hs : scanChunkSkipStr s len (p + 1) hstop with
      | some p' =>
        have _ : p + 1 < p' := scanChunkSkipStr_gt hs
        scanChunkBoundariesGo s len chunkBytes p' depth nextTarget hstop splits
      | none => none
    else if b == 0x23 then -- '#'
      scanChunkBoundariesGo s len chunkBytes (scanChunkSkipComment s len (p + 1) hstop) depth
        nextTarget hstop splits
    else if wordByteClass b != 0 then
      scanChunkBoundariesGo s len chunkBytes (scanChunkSkipWord s len (p + 1) hstop) depth
        nextTarget hstop splits
    else
      scanChunkBoundariesGo s len chunkBytes (p + 1) depth nextTarget hstop splits
  else none
termination_by len - p
decreasing_by
  all_goals
    (try have := scanChunkSkipIRI_ge s len (p + 1) hstop)
    (try have := scanChunkSkipComment_ge s len (p + 1) hstop)
    (try have := scanChunkSkipWord_ge s len (p + 1) hstop)
    omega

/-- Allocation-free tail-recursive scan from `bodyStart` to the matching closing `)` of
    `Ontology(...)` (depth 0), skipping `<IRI>`s, string literals (with `\"`/`\\` escapes),
    `# ... (\n|\r)` comments, and E2 word tokens. Records split offsets right after top-level
    `)` tokens (depth returning from 1 to 0) approximately every `chunkBytes`. Returns
    `some (splits, bodyEnd)` or `none` if EOF or a malformed string/IRI is reached before `)`. -/
def scanChunkBoundaries (s : String) (len bodyStart chunkBytes : Nat) :
    Option (Array Nat × Nat) :=
  if hstop : len ≤ s.utf8ByteSize then
    scanChunkBoundariesGo s len chunkBytes bodyStart 0 (bodyStart + chunkBytes) hstop #[]
  else none

def parseBodyChunkLoop (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st)
    (imps : Array IRI) (decls : Array EntityDecl) (annots : Array AnnotationAxiom)
    (axioms : Array Axiom) (rules : Array SWRL.SWRLRule) : Except String ChunkResult :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (none, st1) =>
    .ok { imps, decls, annots, axioms, rules, iriLeft := st1.iriBudget }
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    if tok.kw == .kwImport then
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match hi : parseIRI src len st3 with
          | .error e => .error e
          | .ok (target, st4) =>
            have hsp4 := parseIRI_spec hsp3.2 hi
            match hrp : expectRParen src len st4 with
            | .error e => .error e
            | .ok ((), st5) =>
              have hsp5 := expectRParen_spec hsp4.2 hrp
              parseBodyChunkLoop src len st5 hsp5.2 (imps.push target) decls annots axioms rules
    else
      match hit : parseItem src len st1 hsp1.2.1 with
      | .error e => .error e
      | .ok (item, st2) =>
        have hsp2 := parseItem_spec hsp1.2.1 hit
        match item with
        | .logical ax =>
          parseBodyChunkLoop src len st2 hsp2.2 imps decls annots (axioms.push ax) rules
        | .decl d =>
          parseBodyChunkLoop src len st2 hsp2.2 imps (decls.push d) annots axioms rules
        | .annot a =>
          parseBodyChunkLoop src len st2 hsp2.2 imps decls (annots.push a) axioms rules
        | .rule r =>
          parseBodyChunkLoop src len st2 hsp2.2 imps decls annots axioms (rules.push r)
        | .ontAnnot =>
          parseBodyChunkLoop src len st2 hsp2.2 imps decls annots axioms rules
termination_by len - st.pos
decreasing_by
  all_goals
    (try have := hsp1.1); (try have := hsp2.1); (try have := hsp3.1)
    (try have := hsp4.1); (try have := hsp5.1)
    omega

/-- Parse all top-level items (`Import` or `parseItem`) within byte slice `[lo, hi)`. -/
def parseBodyChunk (input : String) (docId : String) (prefixes : PrefixMap)
    (prefixIndex : Std.HashMap String IRI) (iriBudget : Nat) (lo hi : Nat) :
    Except String ChunkResult :=
  let initState : ParseState := {
    pos := lo
    prefixes := prefixes
    prefixIndex := prefixIndex
    iriBudget := iriBudget
    docId := docId
  }
  parseBodyChunkLoop input hi initState (fun _ h => by cases h) #[] #[] #[] #[] #[]

def concatChunksToList {α : Type} (chunks : Array ChunkResult)
    (proj : ChunkResult → Array α) : List α :=
  chunks.foldr (fun c acc => (proj c).foldr List.cons acc) []

def buildChunkRangesGo (splits : Array Nat) (i cur : Nat) (acc : Array (Nat × Nat)) :
    Nat × Array (Nat × Nat) :=
  if h : i < splits.size then
    let sp := splits[i]
    if sp > cur then
      buildChunkRangesGo splits (i + 1) sp (acc.push (cur, sp))
    else
      buildChunkRangesGo splits (i + 1) cur acc
  else (cur, acc)
termination_by splits.size - i

def buildChunkRanges (splits : Array Nat) (bodyStart bodyEnd : Nat) : Array (Nat × Nat) :=
  let (cur, ranges) := buildChunkRangesGo splits 0 bodyStart (Array.mkEmpty (splits.size + 1))
  if bodyEnd > cur then ranges.push (cur, bodyEnd) else ranges

def collectChunkResultsGo (tasks : Array (Task (Except String ChunkResult)))
    (i budget iriUsed : Nat) (acc : Array ChunkResult) : Option (Array ChunkResult) :=
  if h : i < tasks.size then
    match (tasks[i]).get with
    | .ok r =>
      let iriUsed' := iriUsed + (budget - r.iriLeft)
      if iriUsed' > budget then none
      else collectChunkResultsGo tasks (i + 1) budget iriUsed' (acc.push r)
    | .error _ => none
  else some acc
termination_by tasks.size - i

def parseBodySeqLoop (src : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st)
    (imps : Array IRI) (decls : Array EntityDecl) (annots : Array AnnotationAxiom)
    (axioms : Array Axiom) (rules : Array SWRL.SWRLRule) :
    Except String ((List IRI × List EntityDecl × List AnnotationAxiom × List Axiom × List SWRL.SWRLRule) × ParseState) :=
  match hp : peek src len st with
  | .error e => .error e
  | .ok (none, _) => .error "unexpected end of Functional Syntax input"
  | .ok (some tok, st1) =>
    have hsp1 := peek_spec hpk hp
    if tok.kind == .rparen then
      .ok ((imps.toList, decls.toList, annots.toList, axioms.toList, rules.toList),
           { st1 with pos := tok.nextPos, peeked := none })
    else if tok.kw == .kwImport then
      match hn : nextTok src len st1 with
      | .error e => .error e
      | .ok (_, st2) =>
        have hsp2 := nextTok_spec hsp1.2.1 hn
        match hlp : expectLParen src len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          have hsp3 := expectLParen_spec hsp2.2 hlp
          match hi : parseIRI src len st3 with
          | .error e => .error e
          | .ok (target, st4) =>
            have hsp4 := parseIRI_spec hsp3.2 hi
            match hrp : expectRParen src len st4 with
            | .error e => .error e
            | .ok ((), st5) =>
              have hsp5 := expectRParen_spec hsp4.2 hrp
              parseBodySeqLoop src len st5 hsp5.2 (imps.push target) decls annots axioms rules
    else
      match hit : parseItem src len st1 hsp1.2.1 with
      | .error e => .error e
      | .ok (item, st2) =>
        have hsp2 := parseItem_spec hsp1.2.1 hit
        match item with
        | .logical ax =>
          parseBodySeqLoop src len st2 hsp2.2 imps decls annots (axioms.push ax) rules
        | .decl d =>
          parseBodySeqLoop src len st2 hsp2.2 imps (decls.push d) annots axioms rules
        | .annot a =>
          parseBodySeqLoop src len st2 hsp2.2 imps decls (annots.push a) axioms rules
        | .rule r =>
          parseBodySeqLoop src len st2 hsp2.2 imps decls annots axioms (rules.push r)
        | .ontAnnot =>
          parseBodySeqLoop src len st2 hsp2.2 imps decls annots axioms rules
termination_by len - st.pos
decreasing_by
  all_goals
    (try have := hsp1.1); (try have := hsp2.1); (try have := hsp3.1)
    (try have := hsp4.1); (try have := hsp5.1)
    omega

/-! ### 6. Public Entry Point -/

def parseHeader (input : String) (len : Nat) (st : ParseState) (hpk : PeekValid len st) :
    Except String ((Option IRI × Option IRI) × ParseState) :=
  match parsePrefixDecls input len st hpk with
  | .error e => .error e
  | .ok ((), st1) =>
    match nextTok input len st1 with
    | .error e => .error e
    | .ok (hdr, st2) =>
      if hdr.kw != KwTag.kwOntology then
        .error s!"expected 'Ontology', got {tokRepr input hdr}"
      else
        match expectLParen input len st2 with
        | .error e => .error e
        | .ok ((), st3) =>
          match parseOptionalHeaderIRI input len st3 with
          | .error e => .error e
          | .ok (ontIRI, st4) =>
            if ontIRI.isSome then
              match parseOptionalHeaderIRI input len st4 with
              | .error e => .error e
              | .ok (verIRI, st5) => .ok ((ontIRI, verIRI), st5)
            else .ok ((ontIRI, none), st4)

private theorem parseHeader_spec {input : String} {len : Nat} {st st' : ParseState}
    {hdr : Option IRI × Option IRI} (hpk : PeekValid len st)
    (h : parseHeader input len st hpk = .ok (hdr, st')) : PeekValid len st' := by
  unfold parseHeader at h
  split at h; · cases h
  rename_i st1 hpd; have hpk1 := parsePrefixDecls_spec hpk hpd
  split at h; · cases h
  rename_i tok st2 hn
  split at h; · cases h
  have ⟨_, hpk2⟩ := nextTok_spec hpk1 hn
  split at h; · cases h
  rename_i st3 hlp; have ⟨_, hpk3⟩ := expectLParen_spec hpk2 hlp
  split at h; · cases h
  rename_i ontIRI st4 ho; have hpk4 := parseOptionalHeaderIRI_spec hpk3 ho
  split at h
  · split at h; · cases h
    rename_i verIRI st5 hv; have hpk5 := parseOptionalHeaderIRI_spec hpk4 hv
    injection h with h'; injection h' with _ h2; subst h2; exact hpk5
  · injection h with h'; injection h' with _ h2; subst h2; exact hpk4

/-- Internal entry point with configurable parallel-splitting thresholds (`minBytes` and
    `minChunkBytes`), used by `parseDocumentWithId` and by small-document split tests. -/
def parseDocumentWithIdWith (docId : String) (input : String) (numWorkers : Nat := 4)
    (minBytes : Nat := parallelMinBytes) (minChunkBytes : Nat := 512 * 1024) :
    Except String ParsedDocument :=
  let len := input.utf8ByteSize
  let initState : ParseState := {
    docId := docId
    prefixIndex := Std.HashMap.ofList defaultPrefixes.reverse
    iriBudget := iriExpansionBudget len
  }
  match hhdr : parseHeader input len initState (fun _ h => by cases h) with
  | .error e => .error e
  | .ok ((ontIRI, verIRI), stHdr) =>
    have hpkHdr := parseHeader_spec (fun _ h => by cases h) hhdr
    let bodyStart := stHdr.pos
    let remaining := len - bodyStart
    let maxChunks := min numWorkers maxParallelChunks
    let parResult? : Option (Except String ParsedDocument) :=
      if maxChunks >= 2 && remaining >= minBytes then
        let targetChunks := max 1 (min maxChunks (remaining / max 1 minChunkBytes))
        let chunkBytes := max 1 (remaining / targetChunks)
        match scanChunkBoundaries input len bodyStart chunkBytes with
        | some (splits, bodyEnd) =>
          if !splits.isEmpty then
            let ranges := buildChunkRanges splits bodyStart bodyEnd
            if ranges.size >= 2 then
              let prefixes := stHdr.prefixes
              let prefixIndex := stHdr.prefixIndex
              let tasks := ranges.map fun (lo, hi) =>
                Task.spawn fun () =>
                  parseBodyChunk input docId prefixes prefixIndex stHdr.iriBudget lo hi
              match collectChunkResultsGo tasks 0 stHdr.iriBudget 0 (Array.mkEmpty tasks.size) with
              | some chunkResults =>
                some <| match scanNext input len (bodyEnd + 1) with
                  | .error e => .error e
                  | .ok (some _) => .error "trailing tokens after Ontology(...)"
                  | .ok none =>
                    .ok {
                      prefixes := prefixes
                      ontologyIRI := ontIRI
                      versionIRI := verIRI
                      imports := concatChunksToList chunkResults (·.imps)
                      declarations := concatChunksToList chunkResults (·.decls)
                      annotationAxioms := concatChunksToList chunkResults (·.annots)
                      ontology := concatChunksToList chunkResults (·.axioms)
                      rules := concatChunksToList chunkResults (·.rules)
                    }
              | none => none
            else none
          else none
        | none => none
      else none
    match parResult? with
    | some res => res
    | none =>
      match parseBodySeqLoop input len stHdr hpkHdr #[] #[] #[] #[] #[] with
      | .error e => .error e
      | .ok ((imps, decls, annots, ont, rules), st) =>
        match scanNext input len st.pos with
        | .error e => .error e
        | .ok (some _) => .error "trailing tokens after Ontology(...)"
        | .ok none =>
          .ok {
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
