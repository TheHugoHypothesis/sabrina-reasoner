import Sabrina.Frontend.IO.FunctionalSyntax
import Std.Data.HashMap

/-! Byte-level, on-demand recursive-descent parser for W3C OWL 2 Functional-Style Syntax
    (`.ofn`), producing the same `FunctionalSyntax.ParsedDocument` as the reference reader
    in `FunctionalSyntax.lean` while avoiding whole-document character arrays, token lists,
    and per-occurrence IRI string copies.

    Design (P-PARSE stage 1):
    - **On-demand byte scanning (`scanNext`)**: tokens are scanned directly from UTF-8 byte
      offsets in the input `String` via `byteAt` / `rawExtract`. ASCII bytes take a fast
      byte-only path; non-ASCII bytes (`>= 0x80`) decode via `String.Pos.Raw.get` / `next`
      so whitespace, `<IRI>`, string-escape, and identifier rules match `FunctionalSyntax.lean`
      even on non-ASCII or malformed UTF-8 inputs.
    - **Zero-copy slice tokens (`TokSlice`)**: a token is a `(kind, start, stop, hasEsc, nextPos)`
      slice into `src` with 1-token lookahead (`peek` / `nextTok`). Keywords are matched
      against input byte ranges (`rangeEqLit`) without allocating strings.
    - **IRI sharing (`iriPool` and `expanded`)**: every `<IRI>` and every expanded prefixed
      name is interned through `iriPool : Std.HashMap String IRI`, so each distinct IRI string
      is stored once. `ParseState` is threaded linearly (`fun st => ...` with field
      destructuring) so `iriPool` and `expanded` stay uniquely referenced and update in place.
    - **Trust boundary**: this reader is part of the trusted base; `FunctionalSyntax.lean`
      remains unchanged as the `--reader reference` oracle checked against this reader by the
      parser conformance, round-trip, fuzzing, and ORE cross-check suites. -/

namespace Sabrina.OWL2.FunctionalSyntaxFast

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax

/-! ### 1. Byte-Level Primitives -/

@[inline] private def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

@[inline] private def rawExtract (s : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract s ⟨start⟩ ⟨stop⟩

@[inline] private def rangeEqLit (s : String) (start stop : Nat) (lit : String) : Bool :=
  let n := stop - start
  if n != lit.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < n do
      if byteAt s (start + k) != byteAt lit k then return false
      k := k + 1
    return true

@[inline] private def isAsciiWS (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

@[inline] private def isAsciiIdentByte (b : UInt8) : Bool :=
  (b >= 0x61 && b <= 0x7A) ||
  (b >= 0x41 && b <= 0x5A) ||
  (b >= 0x30 && b <= 0x39) ||
  b == 0x5F || b == 0x2D || b == 0x3A || b == 0x2E ||
  b == 0x23 || b == 0x2F || b == 0x7E || b == 0x25

/-- W3C SPARQL/OWL 2 `PN_LOCAL_ESC` characters permitted after `\` inside prefixed names. -/
@[inline] private def isPnLocalEscByte (b : UInt8) : Bool :=
  b == 0x5F || b == 0x7E || b == 0x2E || b == 0x2D || b == 0x21 || b == 0x24 || b == 0x26 ||
  b == 0x27 || b == 0x28 || b == 0x29 || b == 0x2A || b == 0x2B || b == 0x2C || b == 0x3B ||
  b == 0x3D || b == 0x2F || b == 0x3F || b == 0x23 || b == 0x40 || b == 0x25

@[inline] private def isNonAsciiIdentChar (c : Char) : Bool :=
  c.toNat >= 0x80 && !c.isWhitespace

@[inline] private def nextCharPos (s : String) (p : Nat) : Nat :=
  if byteAt s p < 0x80 then p + 1
  else (String.Pos.Raw.next s ⟨p⟩).byteIdx

/-! ### 2. On-Demand Slice Tokenizer -/

private inductive TokKind where
  | lparen
  | rparen
  | eq
  | caret2
  | atSign
  | iri
  | str
  | ident
  deriving BEq, Repr

private structure TokSlice where
  kind : TokKind
  start : Nat
  stop : Nat
  hasEsc : Bool
  nextPos : Nat

/-- Decode a string literal slice `[tok.start, tok.stop)`, dropping `\` before each escaped
    character to match `FunctionalSyntax.tokenize`. -/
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
        let nextP := nextCharPos s (p + 1)
        out := out ++ rawExtract s (p + 1) nextP
        p := nextP
        segStart := p
      else
        p := p + 1
    if segStart < stop then out := out ++ rawExtract s segStart stop
    return out

/-- Decode an identifier slice `[tok.start, tok.stop)`, unescaping `PN_LOCAL_ESC` pairs. -/
private def decodeIdent (s : String) (tok : TokSlice) : String :=
  if !tok.hasEsc then rawExtract s tok.start tok.stop
  else Id.run do
    let stop := tok.stop
    let mut out := ""
    let mut segStart := tok.start
    let mut p := tok.start
    while p < stop do
      if byteAt s p == 0x5C && p + 1 < stop && isPnLocalEscByte (byteAt s (p + 1)) then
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
  | .atSign => "atSign"
  | .iri => s!"iri \"{rawExtract s tok.start tok.stop}\""
  | .str => s!"str \"{decodeStr s tok}\""
  | .ident => s!"ident \"{decodeIdent s tok}\""

/-- Scan the next token starting at or after byte offset `pos0`. -/
private def scanNext (s : String) (len : Nat) (pos0 : Nat) : Except String (Option TokSlice) := Id.run do
  let mut p := pos0
  -- Skip whitespace and `# ... \n` comments
  while p < len do
    let b := byteAt s p
    if b < 0x80 then
      if isAsciiWS b then
        p := p + 1
      else if b == 0x23 then -- '#'
        p := p + 1
        while p < len && byteAt s p != 0x0A do
          p := p + 1
      else
        break
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if ch.isWhitespace then
        p := (String.Pos.Raw.next s ⟨p⟩).byteIdx
      else
        break
  if p >= len then
    return .ok none
  let b := byteAt s p
  if b == 0x28 then -- '('
    return .ok (some ⟨.lparen, p, p + 1, false, p + 1⟩)
  if b == 0x29 then -- ')'
    return .ok (some ⟨.rparen, p, p + 1, false, p + 1⟩)
  if b == 0x3D then -- '='
    return .ok (some ⟨.eq, p, p + 1, false, p + 1⟩)
  if b == 0x40 then -- '@'
    return .ok (some ⟨.atSign, p, p + 1, false, p + 1⟩)
  if b == 0x5E then -- '^'
    if p + 1 < len && byteAt s (p + 1) == 0x5E then
      return .ok (some ⟨.caret2, p, p + 2, false, p + 2⟩)
    else
      return .error "unexpected single '^' in Functional Syntax"
  if b == 0x3C then -- '<'
    p := p + 1
    let start := p
    while p < len do
      let bi := byteAt s p
      if bi == 0x3E then -- '>'
        return .ok (some ⟨.iri, start, p, false, p + 1⟩)
      if bi < 0x80 then
        if isAsciiWS bi || bi == 0x3C then
          return .error s!"invalid character '{Char.ofNat bi.toNat}' inside <IRI>"
        p := p + 1
      else
        let ch := String.Pos.Raw.get s ⟨p⟩
        if ch.isWhitespace then
          return .error s!"invalid character '{ch}' inside <IRI>"
        p := (String.Pos.Raw.next s ⟨p⟩).byteIdx
    return .error "unterminated <IRI>"
  if b == 0x22 then -- '"'
    p := p + 1
    let start := p
    let mut hasEsc := false
    while p < len do
      let bi := byteAt s p
      if bi == 0x5C then -- '\'
        if p + 1 < len then
          hasEsc := true
          p := nextCharPos s (p + 1)
        else
          p := p + 1
      else if bi == 0x22 then -- '"'
        return .ok (some ⟨.str, start, p, hasEsc, p + 1⟩)
      else
        p := p + 1
    return .error "unterminated string literal"
  -- Identifier / keyword / prefixed name
  let startIdent :=
    if b < 0x80 then isAsciiIdentByte b
    else isNonAsciiIdentChar (String.Pos.Raw.get s ⟨p⟩)
  if startIdent then
    let start := p
    p := if b < 0x80 then p + 1 else (String.Pos.Raw.next s ⟨p⟩).byteIdx
    let mut hasEsc := false
    while p < len do
      let bi := byteAt s p
      if bi == 0x5C && p + 1 < len && isPnLocalEscByte (byteAt s (p + 1)) then
        hasEsc := true
        p := p + 2
      else if bi < 0x80 then
        if isAsciiIdentByte bi then p := p + 1
        else break
      else
        let ch := String.Pos.Raw.get s ⟨p⟩
        if isNonAsciiIdentChar ch then
          p := (String.Pos.Raw.next s ⟨p⟩).byteIdx
        else
          break
    return .ok (some ⟨.ident, start, p, hasEsc, p⟩)
  let ch := if b < 0x80 then Char.ofNat b.toNat else String.Pos.Raw.get s ⟨p⟩
  return .error s!"unexpected character '{ch}' in Functional Syntax"

/-! ### 3. Parser State and Linear Primitives -/

private def defaultPrefixes : PrefixMap := [
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#")
]

private def xsdStringIRI : IRI := "http://www.w3.org/2001/XMLSchema#string"
private def rdfPlainLiteralIRI : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

private structure ParseState where
  src : String
  len : Nat
  pos : Nat := 0
  peeked : Option TokSlice := none
  prefixes : PrefixMap := defaultPrefixes
  prefixIndex : Std.HashMap String IRI := {}
  expanded : Std.HashMap String IRI := {}
  iriPool : Std.HashMap String IRI := {}
  docId : String := "doc:0"

private abbrev Parser (α : Type) := StateT ParseState (Except String) α

@[inline] private def getSrc : Parser String := fun st => .ok (st.src, st)

@[inline] private def getDocId : Parser String := fun st => .ok (st.docId, st)

@[inline] private def peek : Parser (Option TokSlice) := fun st =>
  match st.peeked with
  | some tok => .ok (some tok, st)
  | none =>
    match scanNext st.src st.len st.pos with
    | .ok (some tok) => .ok (some tok, { st with peeked := some tok })
    | .ok none => .ok (none, st)
    | .error e => .error e

@[inline] private def nextTok : Parser TokSlice := fun st =>
  match st.peeked with
  | some tok => .ok (tok, { st with pos := tok.nextPos, peeked := none })
  | none =>
    match scanNext st.src st.len st.pos with
    | .ok (some tok) => .ok (tok, { st with pos := tok.nextPos })
    | .ok none => .error "unexpected end of Functional Syntax input"
    | .error e => .error e

@[inline] private def expectLParen : Parser Unit := do
  let tok ← nextTok
  if tok.kind == .lparen then return ()
  else throw s!"expected '(', got {tokRepr (← getSrc) tok}"

@[inline] private def expectRParen : Parser Unit := do
  let tok ← nextTok
  if tok.kind == .rparen then return ()
  else throw s!"expected ')', got {tokRepr (← getSrc) tok}"

@[inline] private def peekIsRParen : Parser Bool := do
  match ← peek with
  | some tok => return tok.kind == .rparen
  | none => return false

@[inline] private def peekIsKw (kw : String) : Parser Bool := fun st =>
  match peek st with
  | .error e => .error e
  | .ok (none, st) => .ok (false, st)
  | .ok (some tok, st) =>
    .ok (tok.kind == .ident && !tok.hasEsc && rangeEqLit st.src tok.start tok.stop kw, st)

@[inline] private def internSlice (tok : TokSlice) : Parser IRI := fun st =>
  let raw := rawExtract st.src tok.start tok.stop
  match st.iriPool.get? raw with
  | some interned => .ok (interned, st)
  | none =>
    let { src, len, pos, peeked, prefixes, prefixIndex, expanded, iriPool, docId } := st
    let iriPool := iriPool.insert raw raw
    .ok (raw, { src, len, pos, peeked, prefixes, prefixIndex, expanded, iriPool, docId })

private def splitPrefixFast (s : String) : Option (String × String) := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n do
    if byteAt s i == 0x3A then -- ':'
      return some (rawExtract s 0 i, rawExtract s (i + 1) n)
    i := i + 1
  return none

private def expandIRITok (tok : TokSlice) : Parser IRI := fun st =>
  let s := decodeIdent st.src tok
  match st.expanded.get? s with
  | some iri => .ok (iri, st)
  | none =>
    match splitPrefixFast s with
    | some (pfx, loc) =>
      match st.prefixIndex.get? pfx <|> st.prefixes.lookup pfx with
      | some base =>
        let raw := base ++ loc
        let { src, len, pos, peeked, prefixes, prefixIndex, expanded, iriPool, docId } := st
        let (iri, iriPool) :=
          match iriPool.get? raw with
          | some interned => (interned, iriPool)
          | none => (raw, iriPool.insert raw raw)
        let expanded := expanded.insert s iri
        .ok (iri, { src, len, pos, peeked, prefixes, prefixIndex, expanded, iriPool, docId })
      | none => .error s!"undeclared prefix '{pfx}:' in '{s}'"
    | none => .error s!"expected <IRI> or prefixed name, got '{s}'"

@[inline] private def parseIRI : Parser IRI := do
  let tok ← nextTok
  match tok.kind with
  | .iri => internSlice tok
  | .ident => expandIRITok tok
  | _ => throw s!"expected IRI, got {tokRepr (← getSrc) tok}"

@[inline] private def isBNodeIdent (s : String) (tok : TokSlice) : Bool :=
  tok.stop - tok.start >= 2 && byteAt s tok.start == 0x5F && byteAt s (tok.start + 1) == 0x3A

private def parseIndividual : Parser Individual := do
  let tok ← nextTok
  match tok.kind with
  | .iri => return .named (← internSlice tok)
  | .ident =>
    let s ← getSrc
    if isBNodeIdent s tok then
      let doc ← getDocId
      let full := decodeIdent s tok
      return .anonymous doc (rawExtract full 2 full.utf8ByteSize)
    else
      return .named (← expandIRITok tok)
  | _ => throw s!"expected individual, got {tokRepr (← getSrc) tok}"

private def parseNatRange (s : String) (start stop : Nat) : Option Nat := Id.run do
  if start >= stop then return none
  let mut acc : Nat := 0
  let mut i := start
  while i < stop do
    let b := byteAt s i
    if b >= 0x30 && b <= 0x39 then
      acc := acc * 10 + (b.toNat - 0x30)
      i := i + 1
    else
      return none
  return some acc

private def parseNat : Parser Nat := do
  let tok ← nextTok
  match tok.kind with
  | .ident =>
    let s ← getSrc
    if !tok.hasEsc then
      match parseNatRange s tok.start tok.stop with
      | some n => return n
      | none => throw s!"expected nonnegative integer, got '{rawExtract s tok.start tok.stop}'"
    else
      let str := decodeIdent s tok
      match str.toNat? with
      | some n => return n
      | none => throw s!"expected nonnegative integer, got '{str}'"
  | _ => throw s!"expected nonnegative integer, got {tokRepr (← getSrc) tok}"

private def parseLiteral : Parser Literal := do
  let tok ← nextTok
  match tok.kind with
  | .str =>
    let raw := decodeStr (← getSrc) tok
    match ← peek with
    | some ptok =>
      if ptok.kind == .caret2 then
        let _ ← nextTok
        let dt ← parseIRI
        return ⟨raw, dt⟩
      else if ptok.kind == .atSign then
        let _ ← nextTok
        let ltok ← nextTok
        match ltok.kind with
        | .ident =>
          let lang := decodeIdent (← getSrc) ltok
          return ⟨s!"{raw}@{lang}", rdfPlainLiteralIRI⟩
        | _ => throw s!"expected language tag after '@', got {tokRepr (← getSrc) ltok}"
      else
        return ⟨raw, xsdStringIRI⟩
    | none => return ⟨raw, xsdStringIRI⟩
  | _ => throw s!"expected string literal, got {tokRepr (← getSrc) tok}"

private def parseObjProp : Parser ObjectProperty := do
  match ← peek with
  | some tok =>
    if tok.kind == .ident && !tok.hasEsc &&
       rangeEqLit (← getSrc) tok.start tok.stop "ObjectInverseOf" then
      let _ ← nextTok
      expectLParen
      let r ← parseIRI
      expectRParen
      return .inverse r
    else
      return .named (← parseIRI)
  | none => return .named (← parseIRI)

private partial def skipBalanced : Parser Unit := do
  expectLParen
  let mut depth := 1
  while depth > 0 do
    let tok ← nextTok
    if tok.kind == .lparen then depth := depth + 1
    else if tok.kind == .rparen then depth := depth - 1

private partial def skipAnnotations : Parser Unit := do
  while ← peekIsKw "Annotation" do
    let _ ← nextTok
    skipBalanced

private partial def parseManyUntilRParen {α : Type} (p : Parser α) : Parser (List α) := do
  let mut acc : Array α := #[]
  while !(← peekIsRParen) do
    acc := acc.push (← p)
  expectRParen
  return acc.toList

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

private partial def parseDataRange : Parser DataRange := do
  match ← peek with
  | some tok =>
    if tok.kind == .ident && !tok.hasEsc then
      let s ← getSrc
      let st := tok.start
      let en := tok.stop
      if byteAt s st == 0x44 then -- 'D'
        if rangeEqLit s st en "DataIntersectionOf" then
          let _ ← nextTok; expectLParen
          let ds ← parseManyUntilRParen parseDataRange
          return foldDataIntersect ds
        if rangeEqLit s st en "DataUnionOf" then
          let _ ← nextTok; expectLParen
          let ds ← parseManyUntilRParen parseDataRange
          return foldDataUnite ds
        if rangeEqLit s st en "DataComplementOf" then
          let _ ← nextTok; expectLParen
          let d ← parseDataRange; expectRParen
          return .complement d
        if rangeEqLit s st en "DataOneOf" then
          let _ ← nextTok; expectLParen
          let ls ← parseManyUntilRParen parseLiteral
          return .oneOf ls
        if rangeEqLit s st en "DatatypeRestriction" then
          let _ ← nextTok; expectLParen
          let dt ← parseIRI
          let fs ← parseManyUntilRParen do
            let f ← parseIRI
            let b ← parseLiteral
            return ⟨f, b⟩
          return .restriction dt fs
    return .datatype (← parseIRI)
  | none => return .datatype (← parseIRI)

private partial def parseClassExpr : Parser ClassExpr := do
  match ← peek with
  | some tok =>
    if tok.kind == .iri then
      let _ ← nextTok
      return .named (← internSlice tok)
    if tok.kind == .ident && !tok.hasEsc then
      let s ← getSrc
      let st := tok.start
      let en := tok.stop
      let b0 := byteAt s st
      if b0 == 0x4F then -- 'O'
        if rangeEqLit s st en "ObjectSomeValuesFrom" then
          let _ ← nextTok; expectLParen
          let r ← parseObjProp; let c ← parseClassExpr; expectRParen
          return .objectSome r c
        if rangeEqLit s st en "ObjectIntersectionOf" then
          let _ ← nextTok; expectLParen
          let cs ← parseManyUntilRParen parseClassExpr
          return foldClassIntersect cs
        if rangeEqLit s st en "ObjectAllValuesFrom" then
          let _ ← nextTok; expectLParen
          let r ← parseObjProp; let c ← parseClassExpr; expectRParen
          return .objectAll r c
        if rangeEqLit s st en "ObjectUnionOf" then
          let _ ← nextTok; expectLParen
          let cs ← parseManyUntilRParen parseClassExpr
          return foldClassUnite cs
        if rangeEqLit s st en "ObjectComplementOf" then
          let _ ← nextTok; expectLParen
          let c ← parseClassExpr; expectRParen
          return .complement c
        if rangeEqLit s st en "ObjectOneOf" then
          let _ ← nextTok; expectLParen
          let inds ← parseManyUntilRParen parseIndividual
          return .oneOf inds
        if rangeEqLit s st en "ObjectHasValue" then
          let _ ← nextTok; expectLParen
          let r ← parseObjProp; let a ← parseIndividual; expectRParen
          return .objectValue r a
        if rangeEqLit s st en "ObjectHasSelf" then
          let _ ← nextTok; expectLParen
          let r ← parseObjProp; expectRParen
          return .objectSelf r
        if rangeEqLit s st en "ObjectMinCardinality" then
          let _ ← nextTok; expectLParen
          let n ← parseNat; let r ← parseObjProp
          let c ← if ← peekIsRParen then pure (.named thing) else parseClassExpr
          expectRParen
          return .objectMin n r c
        if rangeEqLit s st en "ObjectMaxCardinality" then
          let _ ← nextTok; expectLParen
          let n ← parseNat; let r ← parseObjProp
          let c ← if ← peekIsRParen then pure (.named thing) else parseClassExpr
          expectRParen
          return .objectMax n r c
        if rangeEqLit s st en "ObjectExactCardinality" then
          let _ ← nextTok; expectLParen
          let n ← parseNat; let r ← parseObjProp
          let c ← if ← peekIsRParen then pure (.named thing) else parseClassExpr
          expectRParen
          return .objectExact n r c
      else if b0 == 0x44 then -- 'D'
        if rangeEqLit s st en "DataSomeValuesFrom" then
          let _ ← nextTok; expectLParen
          let dp ← parseIRI; let d ← parseDataRange; expectRParen
          return .dataSome dp d
        if rangeEqLit s st en "DataAllValuesFrom" then
          let _ ← nextTok; expectLParen
          let dp ← parseIRI; let d ← parseDataRange; expectRParen
          return .dataAll dp d
        if rangeEqLit s st en "DataHasValue" then
          let _ ← nextTok; expectLParen
          let dp ← parseIRI; let l ← parseLiteral; expectRParen
          return .dataValue dp l
        if rangeEqLit s st en "DataMinCardinality" then
          let _ ← nextTok; expectLParen
          let n ← parseNat; let dp ← parseIRI
          let d ← if ← peekIsRParen then pure (.datatype literalDatatype) else parseDataRange
          expectRParen
          return .dataMin n dp d
        if rangeEqLit s st en "DataMaxCardinality" then
          let _ ← nextTok; expectLParen
          let n ← parseNat; let dp ← parseIRI
          let d ← if ← peekIsRParen then pure (.datatype literalDatatype) else parseDataRange
          expectRParen
          return .dataMax n dp d
        if rangeEqLit s st en "DataExactCardinality" then
          let _ ← nextTok; expectLParen
          let n ← parseNat; let dp ← parseIRI
          let d ← if ← peekIsRParen then pure (.datatype literalDatatype) else parseDataRange
          expectRParen
          return .dataExact n dp d
    return .named (← parseIRI)
  | none => return .named (← parseIRI)

private def parseAnnotationSubject : Parser AnnotationSubject := do
  let tok ← nextTok
  match tok.kind with
  | .iri => return .iri (← internSlice tok)
  | .ident =>
    let s ← getSrc
    if isBNodeIdent s tok then
      let doc ← getDocId
      let full := decodeIdent s tok
      return .anonymous doc (rawExtract full 2 full.utf8ByteSize)
    else
      return .iri (← expandIRITok tok)
  | _ => throw s!"expected annotation subject (IRI or anonymous individual), got {tokRepr (← getSrc) tok}"

private def parseAnnotationValue : Parser AnnotationValue := do
  match ← peek with
  | some tok =>
    if tok.kind == .str then return .literal (← parseLiteral)
  | none => pure ()
  let tok ← nextTok
  match tok.kind with
  | .iri => return .iri (← internSlice tok)
  | .ident =>
    let s ← getSrc
    if isBNodeIdent s tok then
      let doc ← getDocId
      let full := decodeIdent s tok
      return .anonymous doc (rawExtract full 2 full.utf8ByteSize)
    else
      return .iri (← expandIRITok tok)
  | _ => throw s!"expected annotation value (IRI, anonymous individual, or literal), got {tokRepr (← getSrc) tok}"

private def parseEntityDecl : Parser EntityDecl := do
  expectLParen; skipAnnotations
  let tok ← nextTok
  let s ← getSrc
  let kind ←
    if tok.kind == .ident && !tok.hasEsc then
      let st := tok.start; let en := tok.stop
      if rangeEqLit s st en "Class" then pure EntityKind.cls
      else if rangeEqLit s st en "ObjectProperty" then pure EntityKind.objectProperty
      else if rangeEqLit s st en "NamedIndividual" then pure EntityKind.namedIndividual
      else if rangeEqLit s st en "AnnotationProperty" then pure EntityKind.annotationProperty
      else if rangeEqLit s st en "DataProperty" then pure EntityKind.dataProperty
      else if rangeEqLit s st en "Datatype" then pure EntityKind.datatype
      else throw s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr s tok}"
    else
      throw s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr s tok}"
  expectLParen
  let iri ← parseIRI
  expectRParen
  expectRParen
  return ⟨kind, iri⟩

private def parseSWRLIArg : Parser SWRL.IArg := do
  if ← peekIsKw "Variable" then
    let _ ← nextTok; expectLParen
    let v ← parseIRI
    expectRParen
    return .var v
  else
    return .ind (← parseIndividual)

private def parseSWRLDArg : Parser SWRL.DArg := do
  if ← peekIsKw "Variable" then
    let _ ← nextTok; expectLParen
    let v ← parseIRI
    expectRParen
    return .var v
  else
    return .lit (← parseLiteral)

private def parseSWRLAtom : Parser SWRL.SWRLAtom := do
  let tok ← nextTok
  let s ← getSrc
  if tok.kind == .ident && !tok.hasEsc then
    let st := tok.start; let en := tok.stop
    if rangeEqLit s st en "ClassAtom" then
      expectLParen
      let c ← parseClassExpr
      let a ← parseSWRLIArg
      expectRParen
      return .classAtom c a
    if rangeEqLit s st en "DataRangeAtom" then
      expectLParen
      let dr ← parseDataRange
      let a ← parseSWRLDArg
      expectRParen
      return .dataRangeAtom dr a
    if rangeEqLit s st en "ObjectPropertyAtom" then
      expectLParen
      let r ← parseObjProp
      let a1 ← parseSWRLIArg
      let a2 ← parseSWRLIArg
      expectRParen
      return .objectPropertyAtom r a1 a2
    if rangeEqLit s st en "DataPropertyAtom" then
      expectLParen
      let p ← parseIRI
      let a1 ← parseSWRLIArg
      let a2 ← parseSWRLDArg
      expectRParen
      return .dataPropertyAtom p a1 a2
    if rangeEqLit s st en "SameIndividualAtom" then
      expectLParen
      let a1 ← parseSWRLIArg
      let a2 ← parseSWRLIArg
      expectRParen
      return .sameIndividualAtom a1 a2
    if rangeEqLit s st en "DifferentIndividualsAtom" then
      expectLParen
      let a1 ← parseSWRLIArg
      let a2 ← parseSWRLIArg
      expectRParen
      return .differentIndividualsAtom a1 a2
    if rangeEqLit s st en "BuiltInAtom" then
      expectLParen
      let b ← parseIRI
      let args ← parseManyUntilRParen parseSWRLDArg
      return .builtinAtom b args
  if tok.kind == .ident then
    throw s!"unsupported SWRL atom keyword: {decodeIdent s tok}"
  else
    throw s!"expected SWRL atom keyword, got {tokRepr s tok}"

private def parseSWRLRule : Parser SWRL.SWRLRule := do
  expectLParen; skipAnnotations
  let btok ← nextTok
  let s ← getSrc
  if !(btok.kind == .ident && !btok.hasEsc && rangeEqLit s btok.start btok.stop "Body") then
    throw s!"expected 'Body' in DLSafeRule, got {tokRepr s btok}"
  expectLParen
  let body ← parseManyUntilRParen parseSWRLAtom
  let htok ← nextTok
  if !(htok.kind == .ident && !htok.hasEsc && rangeEqLit s htok.start htok.stop "Head") then
    throw s!"expected 'Head' in DLSafeRule, got {tokRepr s htok}"
  expectLParen
  let head ← parseManyUntilRParen parseSWRLAtom
  expectRParen
  return { body, head }

private inductive ParsedItem where
  | logical (ax : Axiom)
  | decl (d : EntityDecl)
  | annot (a : AnnotationAxiom)
  | rule (r : SWRL.SWRLRule)
  | ontAnnot

private partial def parseItem : Parser ParsedItem := do
  let tok ← nextTok
  let s ← getSrc
  if tok.kind == .ident && !tok.hasEsc then
    let st := tok.start; let en := tok.stop
    -- Hot path first: SubClassOf, Declaration, AnnotationAssertion, EquivalentClasses
    if rangeEqLit s st en "SubClassOf" then
      expectLParen; skipAnnotations
      let a ← parseClassExpr; let b ← parseClassExpr; expectRParen
      return .logical (.subClassOf a b)
    if rangeEqLit s st en "Declaration" then
      return .decl (← parseEntityDecl)
    if rangeEqLit s st en "AnnotationAssertion" then
      expectLParen; skipAnnotations
      let prop ← parseIRI
      let subj ← parseAnnotationSubject
      let val ← parseAnnotationValue
      expectRParen
      return .annot (.assertion prop subj val)
    if rangeEqLit s st en "EquivalentClasses" then
      expectLParen; skipAnnotations
      let cs ← parseManyUntilRParen parseClassExpr
      return .logical (.equivalentClasses cs)
    if rangeEqLit s st en "DisjointClasses" then
      expectLParen; skipAnnotations
      let cs ← parseManyUntilRParen parseClassExpr
      return .logical (.disjointClasses cs)
    if rangeEqLit s st en "ClassAssertion" then
      expectLParen; skipAnnotations
      let c ← parseClassExpr; let a ← parseIndividual; expectRParen
      return .logical (.classAssertion c a)
    if rangeEqLit s st en "ObjectPropertyAssertion" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; let a ← parseIndividual; let b ← parseIndividual; expectRParen
      return .logical (.objectAssertion r a b)
    if rangeEqLit s st en "DataPropertyAssertion" then
      expectLParen; skipAnnotations
      let dp ← parseIRI; let a ← parseIndividual; let l ← parseLiteral; expectRParen
      return .logical (.dataAssertion dp a l)
    if rangeEqLit s st en "Annotation" then
      skipBalanced; return .ontAnnot
    if rangeEqLit s st en "SubObjectPropertyOf" then
      expectLParen; skipAnnotations
      if ← peekIsKw "ObjectPropertyChain" then
        let _ ← nextTok; expectLParen
        let rs ← parseManyUntilRParen parseObjProp
        let sup ← parseObjProp; expectRParen
        return .logical (.subObjectPropertyChain rs sup)
      else
        let r ← parseObjProp; let s' ← parseObjProp; expectRParen
        return .logical (.subObjectProperty r s')
    if rangeEqLit s st en "ObjectPropertyDomain" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; let c ← parseClassExpr; expectRParen
      return .logical (.objectPropertyDomain r c)
    if rangeEqLit s st en "ObjectPropertyRange" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; let c ← parseClassExpr; expectRParen
      return .logical (.objectPropertyRange r c)
    if rangeEqLit s st en "SubAnnotationPropertyOf" then
      expectLParen; skipAnnotations
      let sub ← parseIRI; let sup ← parseIRI; expectRParen
      return .annot (.subProperty sub sup)
    if rangeEqLit s st en "AnnotationPropertyDomain" then
      expectLParen; skipAnnotations
      let prop ← parseIRI; let dom ← parseIRI; expectRParen
      return .annot (.domain prop dom)
    if rangeEqLit s st en "AnnotationPropertyRange" then
      expectLParen; skipAnnotations
      let prop ← parseIRI; let rng ← parseIRI; expectRParen
      return .annot (.range prop rng)
    if rangeEqLit s st en "DisjointUnion" then
      expectLParen; skipAnnotations
      let h ← parseIRI
      let cs ← parseManyUntilRParen parseClassExpr
      return .logical (.disjointUnion h cs)
    if rangeEqLit s st en "EquivalentObjectProperties" then
      expectLParen; skipAnnotations
      let rs ← parseManyUntilRParen parseObjProp
      return .logical (.equivalentObjectProperties rs)
    if rangeEqLit s st en "DisjointObjectProperties" then
      expectLParen; skipAnnotations
      let rs ← parseManyUntilRParen parseObjProp
      return .logical (.disjointObjectProperties rs)
    if rangeEqLit s st en "InverseObjectProperties" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; let s' ← parseObjProp; expectRParen
      return .logical (.inverseObjectProperties r s')
    if rangeEqLit s st en "FunctionalObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.functionalObjectProperty r)
    if rangeEqLit s st en "InverseFunctionalObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.inverseFunctionalObjectProperty r)
    if rangeEqLit s st en "ReflexiveObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.reflexiveObjectProperty r)
    if rangeEqLit s st en "IrreflexiveObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.irreflexiveObjectProperty r)
    if rangeEqLit s st en "SymmetricObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.symmetricObjectProperty r)
    if rangeEqLit s st en "AsymmetricObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.asymmetricObjectProperty r)
    if rangeEqLit s st en "TransitiveObjectProperty" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; expectRParen
      return .logical (.transitiveObjectProperty r)
    if rangeEqLit s st en "SubDataPropertyOf" then
      expectLParen; skipAnnotations
      let r ← parseIRI; let s' ← parseIRI; expectRParen
      return .logical (.subDataProperty r s')
    if rangeEqLit s st en "EquivalentDataProperties" then
      expectLParen; skipAnnotations
      let ds ← parseManyUntilRParen parseIRI
      return .logical (.equivalentDataProperties ds)
    if rangeEqLit s st en "DisjointDataProperties" then
      expectLParen; skipAnnotations
      let ds ← parseManyUntilRParen parseIRI
      return .logical (.disjointDataProperties ds)
    if rangeEqLit s st en "DataPropertyDomain" then
      expectLParen; skipAnnotations
      let dp ← parseIRI; let c ← parseClassExpr; expectRParen
      return .logical (.dataPropertyDomain dp c)
    if rangeEqLit s st en "DataPropertyRange" then
      expectLParen; skipAnnotations
      let dp ← parseIRI; let d ← parseDataRange; expectRParen
      return .logical (.dataPropertyRange dp d)
    if rangeEqLit s st en "FunctionalDataProperty" then
      expectLParen; skipAnnotations
      let dp ← parseIRI; expectRParen
      return .logical (.functionalDataProperty dp)
    if rangeEqLit s st en "DatatypeDefinition" then
      expectLParen; skipAnnotations
      let dt ← parseIRI; let d ← parseDataRange; expectRParen
      return .logical (.datatypeDefinition dt d)
    if rangeEqLit s st en "HasKey" then
      expectLParen; skipAnnotations
      let c ← parseClassExpr
      expectLParen
      let os ← parseManyUntilRParen parseObjProp
      expectLParen
      let ds ← parseManyUntilRParen parseIRI
      expectRParen
      return .logical (.hasKey c os ds)
    if rangeEqLit s st en "SameIndividual" then
      expectLParen; skipAnnotations
      let inds ← parseManyUntilRParen parseIndividual
      return .logical (.sameIndividuals inds)
    if rangeEqLit s st en "DifferentIndividuals" then
      expectLParen; skipAnnotations
      let inds ← parseManyUntilRParen parseIndividual
      return .logical (.differentIndividuals inds)
    if rangeEqLit s st en "NegativeObjectPropertyAssertion" then
      expectLParen; skipAnnotations
      let r ← parseObjProp; let a ← parseIndividual; let b ← parseIndividual; expectRParen
      return .logical (.negativeObjectAssertion r a b)
    if rangeEqLit s st en "NegativeDataPropertyAssertion" then
      expectLParen; skipAnnotations
      let dp ← parseIRI; let a ← parseIndividual; let l ← parseLiteral; expectRParen
      return .logical (.negativeDataAssertion dp a l)
    if rangeEqLit s st en "DLSafeRule" then
      return .rule (← parseSWRLRule)
  if tok.kind == .ident then
    throw s!"unsupported Functional Syntax axiom: {decodeIdent s tok}"
  else
    throw s!"expected axiom keyword, got {tokRepr s tok}"

private def addPrefix (pfx : String) (iri : IRI) : Parser Unit := fun st =>
  let { src, len, pos, peeked, prefixes, prefixIndex, expanded := _, iriPool, docId } := st
  let prefixIndex := prefixIndex.insert pfx iri
  .ok ((), { src, len, pos, peeked, prefixes := (pfx, iri) :: prefixes, prefixIndex, expanded := {}, iriPool, docId })

private def parsePrefixDecls : Parser Unit := do
  while ← peekIsKw "Prefix" do
    let _ ← nextTok
    expectLParen
    let pfxTok ← nextTok
    let s ← getSrc
    let pfx ← match pfxTok.kind with
      | .ident =>
        let str := decodeIdent s pfxTok
        let n := str.utf8ByteSize
        if n > 0 && byteAt str (n - 1) == 0x3A then
          pure (rawExtract str 0 (n - 1))
        else
          throw s!"expected prefix name ending with ':', got '{str}'"
      | _ => throw s!"expected prefix name, got {tokRepr s pfxTok}"
    let eqTok ← nextTok
    if eqTok.kind != .eq then
      throw s!"expected '=' in Prefix declaration, got {tokRepr s eqTok}"
    let iriTok ← nextTok
    let iri ← match iriTok.kind with
      | .iri =>
        if iriTok.start == iriTok.stop then
          throw "empty <IRI> in Prefix declaration"
        else
          internSlice iriTok
      | _ => throw s!"expected <IRI> in Prefix declaration, got {tokRepr s iriTok}"
    expectRParen
    addPrefix pfx iri

private def rangeHasColon (s : String) (start stop : Nat) : Bool := Id.run do
  let mut i := start
  while i < stop do
    if byteAt s i == 0x3A then return true
    i := i + 1
  return false

private def parseOptionalHeaderIRI : Parser (Option IRI) := do
  match ← peek with
  | some tok =>
    if tok.kind == .iri then
      let _ ← nextTok
      return some (← internSlice tok)
    else if tok.kind == .ident then
      if rangeHasColon (← getSrc) tok.start tok.stop then
        let _ ← nextTok
        return some (← expandIRITok tok)
      else
        return none
    else
      return none
  | none => return none

/-! ### 5. Public Entry Point -/

/-- Byte-level drop-in replacement for `FunctionalSyntax.parseDocumentWithId`. -/
def parseDocumentWithId (docId : String) (input : String) : Except String ParsedDocument := do
  let initState : ParseState := {
    src := input
    len := input.utf8ByteSize
    docId := docId
    prefixIndex := Std.HashMap.ofList defaultPrefixes
  }
  let ((ontIRI, verIRI, imps, decls, annots, ont, rules), st) ← (do
    parsePrefixDecls
    let hdr ← nextTok
    if !(hdr.kind == TokKind.ident && !hdr.hasEsc && rangeEqLit input hdr.start hdr.stop "Ontology") then
      throw s!"expected 'Ontology', got {tokRepr input hdr}"
    expectLParen
    let ontIRI ← parseOptionalHeaderIRI
    let verIRI ← if ontIRI.isSome then parseOptionalHeaderIRI else pure none
    let mut imps : Array IRI := #[]
    let mut decls : Array EntityDecl := #[]
    let mut annots : Array AnnotationAxiom := #[]
    let mut axioms : Array Axiom := #[]
    let mut rules : Array SWRL.SWRLRule := #[]
    while !(← peekIsRParen) do
      if ← peekIsKw "Import" then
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
    return (ontIRI, verIRI, imps.toList, decls.toList, annots.toList, axioms.toList, rules.toList)
  ).run initState
  match scanNext st.src st.len st.pos with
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

/-- Byte-level drop-in replacement for `FunctionalSyntax.parseDocument`. -/
def parseDocument (input : String) : Except String ParsedDocument :=
  parseDocumentWithId "doc:0" input

end Sabrina.OWL2.FunctionalSyntaxFast
