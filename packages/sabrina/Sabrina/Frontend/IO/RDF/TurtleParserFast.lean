import Sabrina.Frontend.IO.RDF.Graph
import Std.Data.HashMap

/-! Byte-level, on-demand W3C Turtle 1.1 parser (`parseTurtle`), producing the same
    `RDFGraph` as the reference reader in `TurtleParser.lean` while avoiding whole-document
    character arrays, token lists, and per-occurrence IRI string copies.

    Design (P-PARSE stage 3):
    - **On-demand byte scanning (`scanNext`)**: tokens are scanned directly from UTF-8 byte
      offsets in the input `String`, skipping an optional UTF-8 BOM without copying the input.
      ASCII bytes take a fast byte-only path; non-ASCII bytes (`>= 0x80`) decode via
      `String.Pos.Raw.get` / `next`.
    - **Zero-copy slice tokens (`TTokSlice`)**: punctuation, keywords (`a`, `true`, `false`,
      case-insensitive `PREFIX`/`BASE`), numbers, blank nodes, strings, and IRIs are returned
      as byte slices with 1-token lookahead (`peek` / `nextTok`). Unescaped strings, IRIs,
      numbers, and identifiers are extracted in one slice with no intermediate `List Char`.
    - **Borrowed input and linear state (`TtlP`)**: `src` and `len` are passed via `ReaderT`,
      and `TurtleState` is updated linearly so `triples : Array RDFTriple`, `prefixIndex`,
      `expanded`, and `iriPool` stay uniquely referenced and update in place.
    - **IRI sharing (`iriPool` and `expanded`)**: every resolved `<IRI>` and every expanded
      prefixed name is interned through `iriPool`, so each distinct IRI string is stored once.
    - **Trust boundary**: this reader is part of the trusted base; `TurtleParser.lean` remains
      unchanged as `--reader reference` so `fixtures.py`, `roundtrip.py`, `fuzz.py`, and W3C
      Turtle cross-checks compare two independent Turtle readers. -/

namespace Sabrina.OWL2.RDF.TurtleFast

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF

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

@[inline] private def rangeCiEqUpper (s : String) (start stop : Nat) (upperLit : String) : Bool :=
  let n := stop - start
  if n != upperLit.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < n do
      let b := byteAt s (start + k)
      let up := if b >= 0x61 && b <= 0x7A then b - 32 else b
      if up != byteAt upperLit k then return false
      k := k + 1
    return true

@[inline] private def isAsciiWS (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

@[inline] private def isAsciiDigit (b : UInt8) : Bool :=
  b >= 0x30 && b <= 0x39

@[inline] private def isAsciiAlpha (b : UInt8) : Bool :=
  (b >= 0x61 && b <= 0x7A) || (b >= 0x41 && b <= 0x5A)

@[inline] private def isAsciiAlnum (b : UInt8) : Bool :=
  isAsciiAlpha b || isAsciiDigit b

@[inline] private def isAsciiNameByte (b : UInt8) : Bool :=
  isAsciiAlnum b || b == 0x5F || b == 0x2D || b == 0x3A || b == 0x2E

@[inline] private def isPnLocalEscByte (b : UInt8) : Bool :=
  b == 0x5F || b == 0x7E || b == 0x2E || b == 0x2D || b == 0x21 || b == 0x24 || b == 0x26 ||
  b == 0x27 || b == 0x28 || b == 0x29 || b == 0x2A || b == 0x2B || b == 0x2C || b == 0x3B ||
  b == 0x3D || b == 0x2F || b == 0x3F || b == 0x23 || b == 0x40 || b == 0x25

@[inline] private def hexDigitVal (b : UInt8) : Option Nat :=
  if b >= 0x30 && b <= 0x39 then some (b.toNat - 0x30)
  else if b >= 0x61 && b <= 0x66 then some (b.toNat - 0x61 + 10)
  else if b >= 0x41 && b <= 0x46 then some (b.toNat - 0x41 + 10)
  else none

private def parseHexN (s : String) (pos count : Nat) : Option Nat := Id.run do
  let mut acc : Nat := 0
  let mut k := 0
  while k < count do
    match hexDigitVal (byteAt s (pos + k)) with
    | some d => acc := acc * 16 + d; k := k + 1
    | none => return none
  return some acc

@[inline] private def isScalarValue (cp : Nat) : Bool :=
  cp <= 0x10FFFF && !(0xD800 <= cp && cp <= 0xDFFF)

@[inline] private def isIRIForbiddenCp (cp : Nat) : Bool :=
  cp <= 0x20 || cp == 0x3C || cp == 0x3E || cp == 0x22 || cp == 0x7B || cp == 0x7D ||
  cp == 0x7C || cp == 0x5E || cp == 0x60 || cp == 0x5C

@[inline] private def isAsciiIRIForbidden (b : UInt8) : Bool :=
  b <= 0x20 || b == 0x3C || b == 0x3E || b == 0x22 || b == 0x7B || b == 0x7D ||
  b == 0x7C || b == 0x5E || b == 0x60 || b == 0x5C

/-- LANGTAG: `[a-zA-Z]+ ('-' [a-zA-Z0-9]+)*` (Turtle 1.1 rule 144s). -/
private def isLangTagRange (s : String) (start stop : Nat) : Bool := Id.run do
  if start >= stop then return false
  let mut i := start
  -- First segment: non-empty ASCII alpha
  let seg0Start := i
  while i < stop && isAsciiAlpha (byteAt s i) do
    i := i + 1
  if i == seg0Start then return false
  while i < stop do
    if byteAt s i != 0x2D then return false -- '-'
    i := i + 1
    let segStart := i
    while i < stop && isAsciiAlnum (byteAt s i) do
      i := i + 1
    if i == segStart then return false
  return true

/-! ### 2. On-Demand Slice Tokenizer -/

private inductive TTokKind where
  | dot
  | semi
  | comma
  | lbrack
  | rbrack
  | lparen
  | rparen
  | caret2
  | atPrefix
  | atBase
  | langTag
  | iri
  | str
  | bnode
  | numInt
  | numDecimal
  | numDouble
  | ident
  deriving BEq, Repr, Inhabited

private structure TTokSlice where
  kind : TTokKind
  start : Nat
  stop : Nat
  hasEsc : Bool
  nextPos : Nat
  deriving Inhabited

/-- Decode an `<IRI>` slice `[tok.start, tok.stop)`, expanding `\uXXXX` and `\UXXXXXXXX`. -/
private def decodeIRI (s : String) (tok : TTokSlice) : String :=
  if !tok.hasEsc then rawExtract s tok.start tok.stop
  else Id.run do
    let stop := tok.stop
    let mut out := ""
    let mut segStart := tok.start
    let mut p := tok.start
    while p < stop do
      if byteAt s p == 0x5C && p + 1 < stop then
        if p > segStart then out := out ++ rawExtract s segStart p
        let esc := byteAt s (p + 1)
        if esc == 0x75 && p + 5 < stop then -- 'u'
          let cp := (parseHexN s (p + 2) 4).getD 0
          out := out.push (Char.ofNat cp)
          p := p + 6
          segStart := p
        else if esc == 0x55 && p + 9 < stop then -- 'U'
          let cp := (parseHexN s (p + 2) 8).getD 0
          out := out.push (Char.ofNat cp)
          p := p + 10
          segStart := p
        else
          p := p + 1
      else
        p := p + 1
    if segStart < stop then out := out ++ rawExtract s segStart stop
    return out

/-- Decode a Turtle string literal slice `[tok.start, tok.stop)`. -/
private def decodeStr (s : String) (tok : TTokSlice) : String :=
  if !tok.hasEsc then rawExtract s tok.start tok.stop
  else Id.run do
    let stop := tok.stop
    let mut out := ""
    let mut segStart := tok.start
    let mut p := tok.start
    while p < stop do
      if byteAt s p == 0x5C && p + 1 < stop then
        if p > segStart then out := out ++ rawExtract s segStart p
        let esc := byteAt s (p + 1)
        if esc == 0x74 then out := out.push '\t'; p := p + 2
        else if esc == 0x62 then out := out.push (Char.ofNat 8); p := p + 2
        else if esc == 0x6E then out := out.push '\n'; p := p + 2
        else if esc == 0x72 then out := out.push '\r'; p := p + 2
        else if esc == 0x66 then out := out.push (Char.ofNat 12); p := p + 2
        else if esc == 0x22 then out := out.push '"'; p := p + 2
        else if esc == 0x27 then out := out.push '\''; p := p + 2
        else if esc == 0x5C then out := out.push '\\'; p := p + 2
        else if esc == 0x75 && p + 5 < stop then
          let cp := (parseHexN s (p + 2) 4).getD 0
          out := out.push (Char.ofNat cp); p := p + 6
        else if esc == 0x55 && p + 9 < stop then
          let cp := (parseHexN s (p + 2) 8).getD 0
          out := out.push (Char.ofNat cp); p := p + 10
        else
          p := p + 2
        segStart := p
      else
        p := p + 1
    if segStart < stop then out := out ++ rawExtract s segStart stop
    return out

/-- Decode a Turtle identifier / prefixed-name slice `[tok.start, tok.stop)`, unescaping
    `PN_LOCAL_ESC` pairs while keeping `%hh` verbatim. -/
private def decodeIdent (s : String) (tok : TTokSlice) : String :=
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

private def tokRepr (s : String) (tok : TTokSlice) : String :=
  match tok.kind with
  | .dot => "dot"
  | .semi => "semi"
  | .comma => "comma"
  | .lbrack => "lbrack"
  | .rbrack => "rbrack"
  | .lparen => "lparen"
  | .rparen => "rparen"
  | .caret2 => "caret2"
  | .atPrefix => "atPrefix"
  | .atBase => "atBase"
  | .langTag => s!"langTag \"{rawExtract s tok.start tok.stop}\""
  | .iri => s!"iri \"{decodeIRI s tok}\""
  | .str => s!"str \"{decodeStr s tok}\""
  | .bnode => s!"bnode \"{rawExtract s tok.start tok.stop}\""
  | .numInt | .numDecimal | .numDouble => s!"numLit \"{rawExtract s tok.start tok.stop}\""
  | .ident => s!"ident \"{decodeIdent s tok}\""

/-- Skip whitespace and `# ... \n` comments starting at `p`. -/
private partial def skipWSAndComments (s : String) (len p : Nat) : Nat :=
  if p >= len then p
  else
    let b := byteAt s p
    if b < 0x80 then
      if isAsciiWS b then skipWSAndComments s len (p + 1)
      else if b == 0x23 then skipCommentLine s len (p + 1)
      else p
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if ch.isWhitespace then skipWSAndComments s len (String.Pos.Raw.next s ⟨p⟩).byteIdx
      else p
where
  skipCommentLine (s : String) (len p : Nat) : Nat :=
    if p >= len then p
    else if byteAt s p == 0x0A then skipWSAndComments s len (p + 1)
    else skipCommentLine s len (p + 1)

private partial def scanIRITail (s : String) (len start p : Nat) (hasEsc : Bool) :
    Except String (Option TTokSlice) :=
  if p >= len then .error "unterminated <IRI> in Turtle"
  else
    let bi := byteAt s p
    if bi == 0x3E then .ok (some ⟨.iri, start, p, hasEsc, p + 1⟩)
    else if bi == 0x5C && p + 1 < len then
      let esc := byteAt s (p + 1)
      if esc == 0x75 && p + 5 < len then -- 'u'
        match parseHexN s (p + 2) 4 with
        | some cp =>
          if !isScalarValue cp || isIRIForbiddenCp cp then
            .error s!"\\u escape to a character not allowed in a Turtle IRI (U+{cp})"
          else scanIRITail s len start (p + 6) true
        | none => .error "invalid \\u escape in Turtle IRI"
      else if esc == 0x55 && p + 9 < len then -- 'U'
        match parseHexN s (p + 2) 8 with
        | some cp =>
          if !isScalarValue cp || isIRIForbiddenCp cp then
            .error s!"\\U escape to a character not allowed in a Turtle IRI (U+{cp})"
          else scanIRITail s len start (p + 10) true
        | none => .error "invalid \\U escape in Turtle IRI"
      else
        let ch := if esc < 0x80 then Char.ofNat esc.toNat else String.Pos.Raw.get s ⟨p + 1⟩
        .error s!"invalid escape '\\{ch}' in Turtle IRI"
    else if bi < 0x80 then
      if isAsciiIRIForbidden bi then
        .error s!"invalid character '{Char.ofNat bi.toNat}' (U+{bi.toNat}) in Turtle <IRI>"
      else scanIRITail s len start (p + 1) hasEsc
    else
      scanIRITail s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx hasEsc

private partial def scanStrTail (s : String) (len start p : Nat) (q : UInt8)
    (isLong hasEsc : Bool) : Except String (Option TTokSlice) :=
  if p >= len then .error "unterminated string literal in Turtle"
  else if isLong && p + 2 < len && byteAt s p == q && byteAt s (p + 1) == q && byteAt s (p + 2) == q then
    .ok (some ⟨.str, start, p, hasEsc, p + 3⟩)
  else if !isLong && byteAt s p == q then
    .ok (some ⟨.str, start, p, hasEsc, p + 1⟩)
  else if byteAt s p == 0x5C && p + 1 < len then
    let esc := byteAt s (p + 1)
    if esc == 0x74 || esc == 0x62 || esc == 0x6E || esc == 0x72 || esc == 0x66 ||
       esc == 0x22 || esc == 0x27 || esc == 0x5C then
      scanStrTail s len start (p + 2) q isLong true
    else if esc == 0x75 then -- 'u'
      if p + 5 < len then
        match parseHexN s (p + 2) 4 with
        | some cp =>
          if !isScalarValue cp then
            .error s!"\\u escape to a surrogate code point (U+{cp}) in Turtle string"
          else scanStrTail s len start (p + 6) q isLong true
        | none => .error "invalid \\u escape in Turtle string"
      else .error "truncated \\u escape in Turtle string"
    else if esc == 0x55 then -- 'U'
      if p + 9 < len then
        match parseHexN s (p + 2) 8 with
        | some cp =>
          if !isScalarValue cp then
            .error s!"\\U escape to a code point that is not a Unicode scalar value (U+{cp}) in Turtle string"
          else scanStrTail s len start (p + 10) q isLong true
        | none => .error "invalid \\U escape in Turtle string"
      else .error "truncated \\U escape in Turtle string"
    else
      let ch := if esc < 0x80 then Char.ofNat esc.toNat else String.Pos.Raw.get s ⟨p + 1⟩
      .error s!"unknown escape '\\{ch}' in Turtle string"
  else
    scanStrTail s len start (p + 1) q isLong hasEsc

private partial def scanDigits (s : String) (len p : Nat) : Nat :=
  if p < len && isAsciiDigit (byteAt s p) then scanDigits s len (p + 1) else p

private def scanExpTail (s : String) (len start p : Nat) : Except String (Option TTokSlice) :=
  -- `p` is at 'e' or 'E'
  let p1 := p + 1
  let p2 := if p1 < len && (byteAt s p1 == 0x2B || byteAt s p1 == 0x2D) then p1 + 1 else p1
  if !(p2 < len && isAsciiDigit (byteAt s p2)) then
    .error "exponent without digits in Turtle number"
  else
    let pEnd := scanDigits s len (p2 + 1)
    .ok (some ⟨.numDouble, start, pEnd, false, pEnd⟩)

private def expAt (s : String) (len j : Nat) : Bool :=
  j < len && (byteAt s j == 0x65 || byteAt s j == 0x45) &&
  ((j + 1 < len && isAsciiDigit (byteAt s (j + 1))) ||
   (j + 2 < len && (byteAt s (j + 1) == 0x2B || byteAt s (j + 1) == 0x2D) && isAsciiDigit (byteAt s (j + 2))))

private def scanNumber (s : String) (len start : Nat) : Except String (Option TTokSlice) :=
  let p1 := scanDigits s len (start + 1)
  let (hasDot, p2) :=
    if p1 < len && byteAt s p1 == 0x2E && p1 + 1 < len &&
       (isAsciiDigit (byteAt s (p1 + 1)) || expAt s len (p1 + 1)) then
      (true, scanDigits s len (p1 + 1))
    else (false, p1)
  if p2 < len && (byteAt s p2 == 0x65 || byteAt s p2 == 0x45) then
    scanExpTail s len start p2
  else
    let kind := if hasDot then TTokKind.numDecimal else TTokKind.numInt
    .ok (some ⟨kind, start, p2, false, p2⟩)

private def scanAtWord (s : String) (len p0 : Nat) : Except String (Option TTokSlice) := Id.run do
  let start := p0 + 1
  let mut p := start
  while p < len do
    let bi := byteAt s p
    if bi < 0x80 then
      if isAsciiAlnum bi || bi == 0x2D then p := p + 1 else break
    else
      if (String.Pos.Raw.get s ⟨p⟩).isAlphanum then
        p := (String.Pos.Raw.next s ⟨p⟩).byteIdx
      else break
  if rangeEqLit s start p "prefix" then return .ok (some ⟨.atPrefix, start, p, false, p⟩)
  if rangeEqLit s start p "base" then return .ok (some ⟨.atBase, start, p, false, p⟩)
  if isLangTagRange s start p then return .ok (some ⟨.langTag, start, p, false, p⟩)
  return .error s!"malformed language tag '@{rawExtract s start p}' in Turtle"

private def scanBNode (s : String) (len p0 : Nat) : Except String (Option TTokSlice) := Id.run do
  let start := p0 + 2
  let mut p := start
  while p < len do
    let bi := byteAt s p
    if bi < 0x80 then
      if isAsciiAlnum bi || bi == 0x5F || bi == 0x2D || bi == 0x2E then p := p + 1 else break
    else
      p := (String.Pos.Raw.next s ⟨p⟩).byteIdx
  while p > start && byteAt s (p - 1) == 0x2E do
    p := p - 1
  if p == start then return .error "empty blank node label '_:' in Turtle"
  return .ok (some ⟨.bnode, start, p, false, p⟩)

private def scanIdent (s : String) (len start : Nat) : Except String (Option TTokSlice) := Id.run do
  let mut p := start
  let mut seenColon := false
  let mut localLen : Nat := 0
  let mut hasEsc := false
  let mut hasAny := false
  let mut firstIsPrefixStart := false
  let mut lastWasDot := false
  while p < len do
    let bi := byteAt s p
    if bi == 0x5C && p + 1 < len && isPnLocalEscByte (byteAt s (p + 1)) then
      let escB := byteAt s (p + 1)
      if !hasAny then
        firstIsPrefixStart := isAsciiAlpha escB
        hasAny := true
      lastWasDot := escB == 0x2E
      hasEsc := true
      p := p + 2
      localLen := localLen + 1
    else if bi == 0x25 && seenColon && p + 2 < len &&
        (hexDigitVal (byteAt s (p + 1))).isSome && (hexDigitVal (byteAt s (p + 2))).isSome then
      lastWasDot := false
      p := p + 3
      localLen := localLen + 1
    else if bi < 0x80 then
      if isAsciiNameByte bi then
        if bi == 0x3A && !seenColon then
          if hasAny && (!firstIsPrefixStart || lastWasDot) then
            return .error s!"invalid prefix name '{rawExtract s start p}:' in Turtle"
          seenColon := true
        else if seenColon then
          if localLen == 0 && bi == 0x2D then
            return .error s!"local name cannot start with '-' in Turtle: '{rawExtract s start p}-…'"
          localLen := localLen + 1
        if !hasAny then
          firstIsPrefixStart := isAsciiAlpha bi
          hasAny := true
        lastWasDot := bi == 0x2E
        p := p + 1
      else break
    else
      if seenColon then
        localLen := localLen + 1
      if !hasAny then
        firstIsPrefixStart := true
        hasAny := true
      lastWasDot := false
      p := (String.Pos.Raw.next s ⟨p⟩).byteIdx
  -- Strip trailing unescaped '.' (statement terminator per Turtle 1.1)
  while p > start && byteAt s (p - 1) == 0x2E do
    -- If preceded by '\', check whether that '\' is itself escaped (even count of backslashes)
    let mut bs := 0
    let mut q := p - 1
    while q > start && byteAt s (q - 1) == 0x5C do
      bs := bs + 1
      q := q - 1
    if bs % 2 == 1 then break
    p := p - 1
  if p == start then return .error "unexpected token in Turtle"
  return .ok (some ⟨.ident, start, p, hasEsc, p⟩)

/-- Scan the next Turtle token starting at or after byte offset `pos0`. -/
private def scanNext (s : String) (len pos0 : Nat) : Except String (Option TTokSlice) :=
  let p := skipWSAndComments s len pos0
  if p >= len then .ok none
  else
    let b := byteAt s p
    if b == 0x3C then scanIRITail s len (p + 1) (p + 1) false
    else if b == 0x3B then .ok (some ⟨.semi, p, p + 1, false, p + 1⟩)
    else if b == 0x2C then .ok (some ⟨.comma, p, p + 1, false, p + 1⟩)
    else if b == 0x5B then .ok (some ⟨.lbrack, p, p + 1, false, p + 1⟩)
    else if b == 0x5D then .ok (some ⟨.rbrack, p, p + 1, false, p + 1⟩)
    else if b == 0x28 then .ok (some ⟨.lparen, p, p + 1, false, p + 1⟩)
    else if b == 0x29 then .ok (some ⟨.rparen, p, p + 1, false, p + 1⟩)
    else if b == 0x22 || b == 0x27 then
      let isLong := p + 2 < len && byteAt s (p + 1) == b && byteAt s (p + 2) == b
      let start := if isLong then p + 3 else p + 1
      scanStrTail s len start start b isLong false
    else if b == 0x2E then -- '.'
      if p + 1 < len && isAsciiDigit (byteAt s (p + 1)) then
        let pEnd := scanDigits s len (p + 2)
        if pEnd < len && (byteAt s pEnd == 0x65 || byteAt s pEnd == 0x45) then
          scanExpTail s len p pEnd
        else
          .ok (some ⟨.numDecimal, p, pEnd, false, pEnd⟩)
      else
        .ok (some ⟨.dot, p, p + 1, false, p + 1⟩)
    else if b == 0x5E then -- '^'
      if p + 1 < len && byteAt s (p + 1) == 0x5E then
        .ok (some ⟨.caret2, p, p + 2, false, p + 2⟩)
      else .error "unexpected single '^' in Turtle"
    else if b == 0x40 then -- '@'
      scanAtWord s len p
    else if isAsciiDigit b || ((b == 0x2B || b == 0x2D) && p + 1 < len &&
        (isAsciiDigit (byteAt s (p + 1)) || byteAt s (p + 1) == 0x2E)) then
      scanNumber s len p
    else if b == 0x5F && p + 1 < len && byteAt s (p + 1) == 0x3A then -- '_:'
      scanBNode s len p
    else if (b < 0x80 && (isAsciiNameByte b || b == 0x5C)) || b >= 0x80 then
      scanIdent s len p
    else
      let ch := if b < 0x80 then Char.ofNat b.toNat else String.Pos.Raw.get s ⟨p⟩
      .error s!"unexpected character '{ch}' in Turtle"

/-! ### 3. Parser State and Linear Primitives -/

private structure TurtleState where
  pos : Nat := 0
  peeked : Option TTokSlice := none
  prefixes : PrefixMap := []
  prefixIndex : Std.HashMap String IRI := {}
  expanded : Std.HashMap String IRI := {}
  iriPool : Std.HashMap String IRI := {}
  /-- Bytes of expanded names still allowed (`iriExpansionBudget`). -/
  iriBudget : Nat := iriExpansionBudget 0
  baseIRI : Option IRI := none
  triples : Array RDFTriple := #[]
  nextBNode : Nat := 0

private abbrev TtlP (α : Type) := ReaderT String (ReaderT Nat (StateT TurtleState (Except String))) α

@[inline] private def peek : TtlP (Option TTokSlice) := fun src len st =>
  match st.peeked with
  | some tok => .ok (some tok, st)
  | none =>
    match scanNext src len st.pos with
    | .ok (some tok) => .ok (some tok, { st with peeked := some tok })
    | .ok none => .ok (none, st)
    | .error e => .error e

@[inline] private def nextTok : TtlP TTokSlice := fun src len st =>
  match st.peeked with
  | some tok => .ok (tok, { st with pos := tok.nextPos, peeked := none })
  | none =>
    match scanNext src len st.pos with
    | .ok (some tok) => .ok (tok, { st with pos := tok.nextPos })
    | .ok none => .error "unexpected end of Turtle input"
    | .error e => .error e

@[inline] private def expectKind (expected : TTokKind) : TtlP Unit := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    if tok.kind == expected then .ok ((), st)
    else .error s!"expected {repr expected} in Turtle, got {tokRepr src tok}"

@[inline] private def freshBNode : TtlP RDFTerm := fun _ _ st =>
  let n := st.nextBNode
  .ok (.bnode s!"ttl_b{n}", { st with nextBNode := n + 1 })

@[inline] private def emit (s : RDFTerm) (p : IRI) (o : RDFTerm) : TtlP Unit := fun _ _ st =>
  let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode } := st
  let triples := triples.push ⟨s, p, o⟩
  .ok ((), { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode })

private def splitFirstColon (s : String) : Option (String × String) := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n do
    if byteAt s i == 0x3A then
      return some (rawExtract s 0 i, rawExtract s (i + 1) n)
    i := i + 1
  return none

private def expandPNameTok (tok : TTokSlice) : TtlP IRI := fun src _ st =>
  let s := decodeIdent src tok
  match st.expanded.get? s with
  | some iri => .ok (iri, st)
  | none =>
    match splitFirstColon s with
    | some (pfx, loc) =>
      match st.prefixIndex.get? pfx with
      | some ns =>
        let raw := ns ++ loc
        let k := raw.utf8ByteSize
        if k > st.iriBudget then .error iriExpansionError else
        let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode } := st
        let iriBudget := iriBudget - k
        let (iri, iriPool) :=
          match iriPool.get? raw with
          | some interned => (interned, iriPool)
          | none => (raw, iriPool.insert raw raw)
        let expanded := expanded.insert s iri
        .ok (iri, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode })
      | none => .error s!"undeclared Turtle prefix '{pfx}:' in '{s}'"
    | none => .error s!"expected prefixed name containing ':', got '{s}'"

private def resolveIRITok (tok : TTokSlice) : TtlP IRI := fun src _ st =>
  let rawRef := decodeIRI src tok
  match st.baseIRI with
  | none =>
    match st.iriPool.get? rawRef with
    | some interned => .ok (interned, st)
    | none =>
      let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode } := st
      let iriPool := iriPool.insert rawRef rawRef
      .ok (rawRef, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode })
  | some _ =>
    let key := "<" ++ rawRef
    match st.expanded.get? key with
    | some iri => .ok (iri, st)
    | none =>
      let resolved := resolveIRI st.baseIRI rawRef
      let k := resolved.utf8ByteSize
      if k > st.iriBudget then .error iriExpansionError else
      let { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode } := st
      let iriBudget := iriBudget - k
      let (iri, iriPool) :=
        match iriPool.get? resolved with
        | some interned => (interned, iriPool)
        | none => (resolved, iriPool.insert resolved resolved)
      let expanded := expanded.insert key iri
      .ok (iri, { pos, peeked, prefixes, prefixIndex, expanded, iriPool, iriBudget, baseIRI, triples, nextBNode })

@[inline] private def parseIRI : TtlP IRI := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    match tok.kind with
    | .iri => resolveIRITok tok src len st
    | .ident => expandPNameTok tok src len st
    | _ => .error s!"expected IRI or prefixed name in Turtle, got {tokRepr src tok}"

@[inline] private def parseVerb : TtlP IRI := fun src len st =>
  match peek src len st with
  | .error e => .error e
  | .ok (some tok, st) =>
    if tok.kind == .ident && !tok.hasEsc && rangeEqLit src tok.start tok.stop "a" then
      match nextTok src len st with
      | .ok (_, st) => .ok (rdfType, st)
      | .error e => .error e
    else parseIRI src len st
  | .ok (none, st) => parseIRI src len st

/-! ### 4. Grammar Rules -/

mutual

private partial def parseObject : TtlP RDFTerm := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    match tok.kind with
    | .iri =>
      let (iri, st) ← parseIRI src len st
      return (.iri iri, st)
    | .bnode =>
      let (_, st) ← nextTok src len st
      return (.bnode (rawExtract src tok.start tok.stop), st)
    | .str =>
      let (_, st) ← nextTok src len st
      let lex := decodeStr src tok
      let (ntok?, st) ← peek src len st
      match ntok? with
      | some ntok =>
        if ntok.kind == .caret2 then
          let (_, st) ← nextTok src len st
          let (dt, st) ← parseIRI src len st
          return (.literal lex dt none, st)
        else if ntok.kind == .langTag then
          let (_, st) ← nextTok src len st
          let tag := rawExtract src ntok.start ntok.stop
          return (.literal lex rdfLangString (some tag), st)
        else
          return (.literal lex xsdString none, st)
      | none => return (.literal lex xsdString none, st)
    | .numInt =>
      let (_, st) ← nextTok src len st
      return (.literal (rawExtract src tok.start tok.stop) xsdInteger none, st)
    | .numDecimal =>
      let (_, st) ← nextTok src len st
      return (.literal (rawExtract src tok.start tok.stop) xsdDecimal none, st)
    | .numDouble =>
      let (_, st) ← nextTok src len st
      return (.literal (rawExtract src tok.start tok.stop) xsdDouble none, st)
    | .ident =>
      let (_, st) ← nextTok src len st
      if !tok.hasEsc && rangeEqLit src tok.start tok.stop "true" then
        return (.literal "true" xsdBoolean none, st)
      if !tok.hasEsc && rangeEqLit src tok.start tok.stop "false" then
        return (.literal "false" xsdBoolean none, st)
      let (iri, st) ← expandPNameTok tok src len st
      return (.iri iri, st)
    | .lbrack =>
      let (_, st) ← nextTok src len st
      let (b, st) ← freshBNode src len st
      let (ntok?, st) ← peek src len st
      match ntok? with
      | some ntok =>
        if ntok.kind == .rbrack then
          let (_, st) ← nextTok src len st
          return (b, st)
      | none => pure ()
      let (_, st) ← parsePredicateObjectList b src len st
      let (_, st) ← expectKind .rbrack src len st
      return (b, st)
    | .lparen =>
      let (_, st) ← nextTok src len st
      let mut items : Array RDFTerm := #[]
      let mut st := st
      while true do
        let (ntok?, st1) ← peek src len st
        st := st1
        match ntok? with
        | some ntok => if ntok.kind == .rparen then break
        | none => break
        let (item, st2) ← parseObject src len st
        items := items.push item
        st := st2
      let (_, st3) ← expectKind .rparen src len st
      let rec buildList (xs : List RDFTerm) (st : TurtleState) : Except String (RDFTerm × TurtleState) :=
        match xs with
        | [] => .ok (.iri rdfNil, st)
        | x :: rest => do
          let (cell, st) ← freshBNode src len st
          let (tailTerm, st) ← buildList rest st
          let (_, st) ← emit cell rdfFirst x src len st
          let (_, st) ← emit cell rdfRest tailTerm src len st
          return (cell, st)
      buildList items.toList st3
    | _ => throw s!"unexpected token while parsing Turtle object: {tokRepr src tok}"
  | none => throw "unexpected token while parsing Turtle object: none"

private partial def parseObjectList (subj : RDFTerm) (pred : IRI) : TtlP Unit := fun src len st => do
  let (obj, st) ← parseObject src len st
  let (_, st) ← emit subj pred obj src len st
  let mut st := st
  while true do
    let (tok?, st1) ← peek src len st
    st := st1
    match tok? with
    | some tok =>
      if tok.kind == .comma then
        let (_, st2) ← nextTok src len st
        let (nextObj, st2) ← parseObject src len st2
        let (_, st2) ← emit subj pred nextObj src len st2
        st := st2
      else break
    | none => break
  return ((), st)

private partial def parsePredicateObjectList (subj : RDFTerm) : TtlP Unit := fun src len st => do
  let (pred, st) ← parseVerb src len st
  let (_, st) ← parseObjectList subj pred src len st
  let mut st := st
  while true do
    let (tok?, st1) ← peek src len st
    st := st1
    match tok? with
    | some tok =>
      if tok.kind == .semi then
        -- Consume one or more consecutive `;`
        while true do
          let (t2?, st2) ← peek src len st
          st := st2
          match t2? with
          | some t2 => if t2.kind == .semi then let (_, st3) ← nextTok src len st; st := st3 else break
          | none => break
        let (after?, st2) ← peek src len st
        st := st2
        match after? with
        | some t3 =>
          if t3.kind == .dot || t3.kind == .rbrack then break
          else
            let (p, st3) ← parseVerb src len st
            let (_, st3) ← parseObjectList subj p src len st3
            st := st3
        | none => break
      else break
    | none => break
  return ((), st)

end

private def parsePrefixName : TtlP String := fun src len st => do
  let (tok, st) ← nextTok src len st
  match tok.kind with
  | .ident =>
    let str := decodeIdent src tok
    let n := str.utf8ByteSize
    if n > 0 && byteAt str (n - 1) == 0x3A then
      return (rawExtract str 0 (n - 1), st)
    else
      throw s!"expected prefix label ending with ':', got '{str}'"
  | _ => throw s!"expected prefix label, got {tokRepr src tok}"

private def parseSubject : TtlP RDFTerm := fun src len st => do
  let (t, st) ← parseObject src len st
  match t with
  | .literal lex _ _ => throw s!"a literal cannot be a subject in Turtle: \"{lex}\""
  | _ => return (t, st)

private def setPrefix (pfx : String) (iri : IRI) : TtlP Unit := fun _ _ st =>
  let { pos, peeked, prefixes, prefixIndex, expanded := _, iriPool, iriBudget, baseIRI, triples, nextBNode } := st
  let prefixIndex := prefixIndex.insert pfx iri
  .ok ((), { pos, peeked, prefixes := (pfx, iri) :: prefixes, prefixIndex, expanded := {}, iriPool, iriBudget, baseIRI, triples, nextBNode })

private def setBase (iri : IRI) : TtlP Unit := fun _ _ st =>
  .ok ((), { st with baseIRI := some iri, expanded := {} })

private def parseStatement : TtlP Unit := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    match tok.kind with
    | .atPrefix =>
      let (_, st) ← nextTok src len st
      let (pfx, st) ← parsePrefixName src len st
      let (iriTok, st) ← nextTok src len st
      if iriTok.kind != .iri then throw s!"expected <IRI> in @prefix, got {tokRepr src iriTok}"
      let iri := resolveIRI st.baseIRI (decodeIRI src iriTok)
      let (_, st) ← expectKind .dot src len st
      setPrefix pfx iri src len st
    | .atBase =>
      let (_, st) ← nextTok src len st
      let (iriTok, st) ← nextTok src len st
      if iriTok.kind != .iri then throw s!"expected <IRI> in @base, got {tokRepr src iriTok}"
      let iri := resolveIRI st.baseIRI (decodeIRI src iriTok)
      let (_, st) ← expectKind .dot src len st
      setBase iri src len st
    | .ident =>
      if !tok.hasEsc && rangeCiEqUpper src tok.start tok.stop "PREFIX" then
        let (_, st) ← nextTok src len st
        let (pfx, st) ← parsePrefixName src len st
        let (iriTok, st) ← nextTok src len st
        if iriTok.kind != .iri then throw s!"expected <IRI> in PREFIX, got {tokRepr src iriTok}"
        let iri := resolveIRI st.baseIRI (decodeIRI src iriTok)
        setPrefix pfx iri src len st
      else if !tok.hasEsc && rangeCiEqUpper src tok.start tok.stop "BASE" then
        let (_, st) ← nextTok src len st
        let (iriTok, st) ← nextTok src len st
        if iriTok.kind != .iri then throw s!"expected <IRI> in BASE, got {tokRepr src iriTok}"
        let iri := resolveIRI st.baseIRI (decodeIRI src iriTok)
        setBase iri src len st
      else
        let (subj, st) ← parseSubject src len st
        let (_, st) ← parsePredicateObjectList subj src len st
        expectKind .dot src len st
    | .lbrack =>
      let (_, st) ← nextTok src len st
      let (b, st) ← freshBNode src len st
      let (ntok?, st) ← peek src len st
      let st ← match ntok? with
        | some ntok =>
          if ntok.kind != .rbrack then
            let (_, st) ← parsePredicateObjectList b src len st
            pure st
          else pure st
        | none =>
          let (_, st) ← parsePredicateObjectList b src len st
          pure st
      let (_, st) ← expectKind .rbrack src len st
      let (after?, st) ← peek src len st
      let st ← match after? with
        | some atok =>
          if atok.kind != .dot then
            let (_, st) ← parsePredicateObjectList b src len st
            pure st
          else pure st
        | none =>
          let (_, st) ← parsePredicateObjectList b src len st
          pure st
      expectKind .dot src len st
    | _ =>
      let (subj, st) ← parseSubject src len st
      let (_, st) ← parsePredicateObjectList subj src len st
      expectKind .dot src len st
  | none => return ((), st)

/-! ### 5. Public Entry Point -/

/-- Byte-level drop-in replacement for `Turtle.parseTurtle`. -/
def parseTurtle (input : String) (base : Option IRI := none) : Except String RDFGraph := do
  let len := input.utf8ByteSize
  let startPos :=
    if len >= 3 && byteAt input 0 == 0xEF && byteAt input 1 == 0xBB && byteAt input 2 == 0xBF then 3
    else 0
  let initState : TurtleState := { pos := startPos, baseIRI := base, iriBudget := iriExpansionBudget len }
  let ((), st) ← (fun src len st => do
    let mut st := st
    while true do
      let (tok?, st1) ← peek src len st
      st := st1
      if tok?.isNone then break
      let (_, st2) ← parseStatement src len st
      st := st2
    return ((), st)) input len initState
  return {
    triples := st.triples.toList
    prefixes := st.prefixes.reverse
    baseIRI := st.baseIRI
  }

end Sabrina.OWL2.RDF.TurtleFast
