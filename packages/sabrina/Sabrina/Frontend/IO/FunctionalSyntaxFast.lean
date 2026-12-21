import Sabrina.Frontend.IO.FunctionalSyntax
import Std.Data.HashMap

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
    - **Zero-copy slice tokens (`TokSlice`)**: a token is a `(kind, start, stop, hasEsc, nextPos)`
      slice into `src` with 1-token lookahead (`peek` / `nextTok`). Keywords are matched
      against input byte ranges (`rangeEqLit`) without allocating strings.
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
      comments, `PN_LOCAL_ESC` escapes, and parenthesis depth to locate top-level item
      boundaries and the closing `)`. Chunks are parsed in parallel with `Task.spawn` (up to
      16 chunks) sharing the read-only input and prefix map, then joined in exact document
      order. Unbalanced or small inputs fall back seamlessly to the sequential loop.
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
  deriving BEq, Repr, Inhabited

private structure TokSlice where
  kind : TokKind
  start : Nat
  stop : Nat
  hasEsc : Bool
  nextPos : Nat
  deriving Inhabited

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

/-- Tail-recursive inner scanner for `<IRI>` after `<`. -/
private partial def scanIRITail (s : String) (len start p : Nat) : Except String (Option TokSlice) :=
  if p >= len then .error "unterminated <IRI>"
  else
    let bi := byteAt s p
    if bi == 0x3E then .ok (some ⟨.iri, start, p, false, p + 1⟩)
    else if bi < 0x80 then
      if isAsciiWS bi || bi == 0x3C then
        .error s!"invalid character '{Char.ofNat bi.toNat}' inside <IRI>"
      else scanIRITail s len start (p + 1)
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if ch.isWhitespace then .error s!"invalid character '{ch}' inside <IRI>"
      else scanIRITail s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx

/-- Tail-recursive inner scanner for `"..."` after `"`. -/
private partial def scanStrTail (s : String) (len start p : Nat) (hasEsc : Bool) :
    Except String (Option TokSlice) :=
  if p >= len then .error "unterminated string literal"
  else
    let bi := byteAt s p
    if bi == 0x22 then .ok (some ⟨.str, start, p, hasEsc, p + 1⟩)
    else if bi == 0x5C then
      if p + 1 < len then scanStrTail s len start (nextCharPos s (p + 1)) true
      else scanStrTail s len start (p + 1) hasEsc
    else scanStrTail s len start (p + 1) hasEsc

/-- Tail-recursive inner scanner for an identifier after its first character. -/
private partial def scanIdentTail (s : String) (len start p : Nat) (hasEsc : Bool) : TokSlice :=
  if p >= len then ⟨.ident, start, p, hasEsc, p⟩
  else
    let bi := byteAt s p
    if bi < 0x80 then
      if isAsciiIdentByte bi then scanIdentTail s len start (p + 1) hasEsc
      else if bi == 0x5C && p + 1 < len && isPnLocalEscByte (byteAt s (p + 1)) then
        scanIdentTail s len start (p + 2) true
      else ⟨.ident, start, p, hasEsc, p⟩
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isNonAsciiIdentChar ch then
        scanIdentTail s len start (String.Pos.Raw.next s ⟨p⟩).byteIdx hasEsc
      else ⟨.ident, start, p, hasEsc, p⟩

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

/-- Scan the next token starting at or after byte offset `pos0`. -/
private def scanNext (s : String) (len : Nat) (pos0 : Nat) : Except String (Option TokSlice) :=
  let p := skipWSAndComments s len pos0
  if p >= len then .ok none
  else
    let b := byteAt s p
    if b == 0x3C then scanIRITail s len (p + 1) (p + 1)
    else if b == 0x28 then .ok (some ⟨.lparen, p, p + 1, false, p + 1⟩)
    else if b == 0x29 then .ok (some ⟨.rparen, p, p + 1, false, p + 1⟩)
    else if b == 0x22 then scanStrTail s len (p + 1) (p + 1) false
    else if b == 0x3D then .ok (some ⟨.eq, p, p + 1, false, p + 1⟩)
    else if b == 0x40 then .ok (some ⟨.atSign, p, p + 1, false, p + 1⟩)
    else if b == 0x5E then
      if p + 1 < len && byteAt s (p + 1) == 0x5E then
        .ok (some ⟨.caret2, p, p + 2, false, p + 2⟩)
      else
        .error "unexpected single '^' in Functional Syntax"
    else if b < 0x80 then
      if isAsciiIdentByte b then .ok (some (scanIdentTail s len p (p + 1) false))
      else .error s!"unexpected character '{Char.ofNat b.toNat}' in Functional Syntax"
    else
      let ch := String.Pos.Raw.get s ⟨p⟩
      if isNonAsciiIdentChar ch then
        .ok (some (scanIdentTail s len p (String.Pos.Raw.next s ⟨p⟩).byteIdx false))
      else
        .error s!"unexpected character '{ch}' in Functional Syntax"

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

@[inline] private def getDocId : Parser String := fun _ _ st => .ok (st.docId, st)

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

@[inline] private def peekIsKw (kw : String) : Parser Bool := fun src len st =>
  match peek src len st with
  | .error e => .error e
  | .ok (none, st) => .ok (false, st)
  | .ok (some tok, st) =>
    .ok (tok.kind == .ident && !tok.hasEsc && rangeEqLit src tok.start tok.stop kw, st)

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
    if byteAt s i == 0x3A then -- ':'
      return some (rawExtract s 0 i, rawExtract s (i + 1) n)
    i := i + 1
  return none

private def expandIRITok (tok : TokSlice) : Parser IRI := fun src len st =>
  if len < 4294967296 && tok.stop > 0 then
    match st.expandedSlice.get? src tok.start tok.stop with
    | some iri => .ok (iri, st)
    | none =>
      let s := decodeIdent src tok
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
    let s := decodeIdent src tok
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
    | .ident => expandIRITok tok src len st
    | _ => .error s!"expected IRI, got {tokRepr src tok}"

@[inline] private def isBNodeIdent (s : String) (tok : TokSlice) : Bool :=
  tok.stop - tok.start >= 2 && byteAt s tok.start == 0x5F && byteAt s (tok.start + 1) == 0x3A

private def parseIndividual : Parser Individual := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    match tok.kind with
    | .iri =>
      match internSlice tok src len st with
      | .ok (iri, st) => .ok (.named iri, st)
      | .error e => .error e
    | .ident =>
      if isBNodeIdent src tok then
        let full := decodeIdent src tok
        .ok (.anonymous st.docId (rawExtract full 2 full.utf8ByteSize), st)
      else
        match expandIRITok tok src len st with
        | .ok (iri, st) => .ok (.named iri, st)
        | .error e => .error e
    | _ => .error s!"expected individual, got {tokRepr src tok}"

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

private def parseNat : Parser Nat := fun src len st =>
  match nextTok src len st with
  | .error e => .error e
  | .ok (tok, st) =>
    match tok.kind with
    | .ident =>
      if !tok.hasEsc then
        match parseNatRange src tok.start tok.stop with
        | some n => .ok (n, st)
        | none => .error s!"expected nonnegative integer, got '{rawExtract src tok.start tok.stop}'"
      else
        let str := decodeIdent src tok
        match str.toNat? with
        | some n => .ok (n, st)
        | none => .error s!"expected nonnegative integer, got '{str}'"
    | _ => .error s!"expected nonnegative integer, got {tokRepr src tok}"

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
      else if ptok.kind == .atSign then
        let (_, st) ← nextTok src len st
        let (ltok, st) ← nextTok src len st
        match ltok.kind with
        | .ident =>
          let lang := decodeIdent src ltok
          return (⟨s!"{raw}@{lang}", rdfPlainLiteralIRI⟩, st)
        | _ => throw s!"expected language tag after '@', got {tokRepr src ltok}"
      else
        return (⟨raw, xsdStringIRI⟩, st)
    | none => return (⟨raw, xsdStringIRI⟩, st)
  | _ => throw s!"expected string literal, got {tokRepr src tok}"

private def parseObjProp : Parser ObjectProperty := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kind == .ident && !tok.hasEsc &&
       rangeEqLit src tok.start tok.stop "ObjectInverseOf" then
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

private partial def parseDataRange : Parser DataRange := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kind == .ident && !tok.hasEsc then
      let s0 := tok.start
      let en := tok.stop
      if byteAt src s0 == 0x44 then -- 'D'
        if rangeEqLit src s0 en "DataIntersectionOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (ds, st) ← parseManyUntilRParen parseDataRange src len st
          return (foldDataIntersect ds, st)
        if rangeEqLit src s0 en "DataUnionOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (ds, st) ← parseManyUntilRParen parseDataRange src len st
          return (foldDataUnite ds, st)
        if rangeEqLit src s0 en "DataComplementOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (d, st) ← parseDataRange src len st
          let (_, st) ← expectRParen src len st
          return (.complement d, st)
        if rangeEqLit src s0 en "DataOneOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (ls, st) ← parseManyUntilRParen parseLiteral src len st
          return (.oneOf ls, st)
        if rangeEqLit src s0 en "DatatypeRestriction" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (dt, st) ← parseIRI src len st
          let (fs, st) ← parseManyUntilRParen (do
            let f ← parseIRI
            let b ← parseLiteral
            return ⟨f, b⟩) src len st
          return (.restriction dt fs, st)
    let (iri, st) ← parseIRI src len st
    return (.datatype iri, st)
  | none =>
    let (iri, st) ← parseIRI src len st
    return (.datatype iri, st)

private partial def parseClassExpr : Parser ClassExpr := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kind == .iri then
      let (_, st) ← nextTok src len st
      let (iri, st) ← internSlice tok src len st
      return (.named iri, st)
    if tok.kind == .ident && !tok.hasEsc then
      let s0 := tok.start
      let en := tok.stop
      let b0 := byteAt src s0
      if b0 == 0x4F then -- 'O'
        if rangeEqLit src s0 en "ObjectSomeValuesFrom" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (r, st) ← parseObjProp src len st
          let (c, st) ← parseClassExpr src len st
          let (_, st) ← expectRParen src len st
          return (.objectSome r c, st)
        if rangeEqLit src s0 en "ObjectIntersectionOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (cs, st) ← parseManyUntilRParen parseClassExpr src len st
          return (foldClassIntersect cs, st)
        if rangeEqLit src s0 en "ObjectAllValuesFrom" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (r, st) ← parseObjProp src len st
          let (c, st) ← parseClassExpr src len st
          let (_, st) ← expectRParen src len st
          return (.objectAll r c, st)
        if rangeEqLit src s0 en "ObjectUnionOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (cs, st) ← parseManyUntilRParen parseClassExpr src len st
          return (foldClassUnite cs, st)
        if rangeEqLit src s0 en "ObjectComplementOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (c, st) ← parseClassExpr src len st
          let (_, st) ← expectRParen src len st
          return (.complement c, st)
        if rangeEqLit src s0 en "ObjectOneOf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (inds, st) ← parseManyUntilRParen parseIndividual src len st
          return (.oneOf inds, st)
        if rangeEqLit src s0 en "ObjectHasValue" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (r, st) ← parseObjProp src len st
          let (a, st) ← parseIndividual src len st
          let (_, st) ← expectRParen src len st
          return (.objectValue r a, st)
        if rangeEqLit src s0 en "ObjectHasSelf" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (r, st) ← parseObjProp src len st
          let (_, st) ← expectRParen src len st
          return (.objectSelf r, st)
        if rangeEqLit src s0 en "ObjectMinCardinality" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (n, st) ← parseNat src len st
          let (r, st) ← parseObjProp src len st
          let (isRP, st) ← peekIsRParen src len st
          let (c, st) ← if isRP then pure (.named thing, st) else parseClassExpr src len st
          let (_, st) ← expectRParen src len st
          return (.objectMin n r c, st)
        if rangeEqLit src s0 en "ObjectMaxCardinality" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (n, st) ← parseNat src len st
          let (r, st) ← parseObjProp src len st
          let (isRP, st) ← peekIsRParen src len st
          let (c, st) ← if isRP then pure (.named thing, st) else parseClassExpr src len st
          let (_, st) ← expectRParen src len st
          return (.objectMax n r c, st)
        if rangeEqLit src s0 en "ObjectExactCardinality" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (n, st) ← parseNat src len st
          let (r, st) ← parseObjProp src len st
          let (isRP, st) ← peekIsRParen src len st
          let (c, st) ← if isRP then pure (.named thing, st) else parseClassExpr src len st
          let (_, st) ← expectRParen src len st
          return (.objectExact n r c, st)
      else if b0 == 0x44 then -- 'D'
        if rangeEqLit src s0 en "DataSomeValuesFrom" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (dp, st) ← parseIRI src len st
          let (d, st) ← parseDataRange src len st
          let (_, st) ← expectRParen src len st
          return (.dataSome dp d, st)
        if rangeEqLit src s0 en "DataAllValuesFrom" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (dp, st) ← parseIRI src len st
          let (d, st) ← parseDataRange src len st
          let (_, st) ← expectRParen src len st
          return (.dataAll dp d, st)
        if rangeEqLit src s0 en "DataHasValue" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (dp, st) ← parseIRI src len st
          let (l, st) ← parseLiteral src len st
          let (_, st) ← expectRParen src len st
          return (.dataValue dp l, st)
        if rangeEqLit src s0 en "DataMinCardinality" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (n, st) ← parseNat src len st
          let (dp, st) ← parseIRI src len st
          let (isRP, st) ← peekIsRParen src len st
          let (d, st) ← if isRP then pure (.datatype literalDatatype, st) else parseDataRange src len st
          let (_, st) ← expectRParen src len st
          return (.dataMin n dp d, st)
        if rangeEqLit src s0 en "DataMaxCardinality" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (n, st) ← parseNat src len st
          let (dp, st) ← parseIRI src len st
          let (isRP, st) ← peekIsRParen src len st
          let (d, st) ← if isRP then pure (.datatype literalDatatype, st) else parseDataRange src len st
          let (_, st) ← expectRParen src len st
          return (.dataMax n dp d, st)
        if rangeEqLit src s0 en "DataExactCardinality" then
          let (_, st) ← nextTok src len st
          let (_, st) ← expectLParen src len st
          let (n, st) ← parseNat src len st
          let (dp, st) ← parseIRI src len st
          let (isRP, st) ← peekIsRParen src len st
          let (d, st) ← if isRP then pure (.datatype literalDatatype, st) else parseDataRange src len st
          let (_, st) ← expectRParen src len st
          return (.dataExact n dp d, st)
    let (iri, st) ← parseIRI src len st
    return (.named iri, st)
  | none =>
    let (iri, st) ← parseIRI src len st
    return (.named iri, st)

private def parseAnnotationSubject : Parser AnnotationSubject := fun src len st => do
  let (tok, st) ← nextTok src len st
  match tok.kind with
  | .iri =>
    let (iri, st) ← internSlice tok src len st
    return (.iri iri, st)
  | .ident =>
    if isBNodeIdent src tok then
      let full := decodeIdent src tok
      return (.anonymous st.docId (rawExtract full 2 full.utf8ByteSize), st)
    else
      let (iri, st) ← expandIRITok tok src len st
      return (.iri iri, st)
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
  | .ident =>
    if isBNodeIdent src tok then
      let full := decodeIdent src tok
      return (.anonymous st.docId (rawExtract full 2 full.utf8ByteSize), st)
    else
      let (iri, st) ← expandIRITok tok src len st
      return (.iri iri, st)
  | _ => throw s!"expected annotation value (IRI, anonymous individual, or literal), got {tokRepr src tok}"

private def parseEntityDecl : Parser EntityDecl := fun src len st => do
  let (_, st) ← expectLParen src len st
  let (_, st) ← skipAnnotations src len st
  let (tok, st) ← nextTok src len st
  let kind ←
    if tok.kind == .ident && !tok.hasEsc then
      let s0 := tok.start; let en := tok.stop
      if rangeEqLit src s0 en "Class" then pure EntityKind.cls
      else if rangeEqLit src s0 en "ObjectProperty" then pure EntityKind.objectProperty
      else if rangeEqLit src s0 en "NamedIndividual" then pure EntityKind.namedIndividual
      else if rangeEqLit src s0 en "AnnotationProperty" then pure EntityKind.annotationProperty
      else if rangeEqLit src s0 en "DataProperty" then pure EntityKind.dataProperty
      else if rangeEqLit src s0 en "Datatype" then pure EntityKind.datatype
      else throw s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr src tok}"
    else
      throw s!"expected entity declaration kind (Class, Datatype, ObjectProperty, DataProperty, AnnotationProperty, NamedIndividual), got {tokRepr src tok}"
  let (_, st) ← expectLParen src len st
  let (iri, st) ← parseIRI src len st
  let (_, st) ← expectRParen src len st
  let (_, st) ← expectRParen src len st
  return (⟨kind, iri⟩, st)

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

private def parseSWRLAtom : Parser SWRL.SWRLAtom := fun src len st => do
  let (tok, st) ← nextTok src len st
  if tok.kind == .ident && !tok.hasEsc then
    let s0 := tok.start; let en := tok.stop
    if rangeEqLit src s0 en "ClassAtom" then
      let (_, st) ← expectLParen src len st
      let (c, st) ← parseClassExpr src len st
      let (a, st) ← parseSWRLIArg src len st
      let (_, st) ← expectRParen src len st
      return (.classAtom c a, st)
    if rangeEqLit src s0 en "DataRangeAtom" then
      let (_, st) ← expectLParen src len st
      let (dr, st) ← parseDataRange src len st
      let (a, st) ← parseSWRLDArg src len st
      let (_, st) ← expectRParen src len st
      return (.dataRangeAtom dr a, st)
    if rangeEqLit src s0 en "ObjectPropertyAtom" then
      let (_, st) ← expectLParen src len st
      let (r, st) ← parseObjProp src len st
      let (a1, st) ← parseSWRLIArg src len st
      let (a2, st) ← parseSWRLIArg src len st
      let (_, st) ← expectRParen src len st
      return (.objectPropertyAtom r a1 a2, st)
    if rangeEqLit src s0 en "DataPropertyAtom" then
      let (_, st) ← expectLParen src len st
      let (p, st) ← parseIRI src len st
      let (a1, st) ← parseSWRLIArg src len st
      let (a2, st) ← parseSWRLDArg src len st
      let (_, st) ← expectRParen src len st
      return (.dataPropertyAtom p a1 a2, st)
    if rangeEqLit src s0 en "SameIndividualAtom" then
      let (_, st) ← expectLParen src len st
      let (a1, st) ← parseSWRLIArg src len st
      let (a2, st) ← parseSWRLIArg src len st
      let (_, st) ← expectRParen src len st
      return (.sameIndividualAtom a1 a2, st)
    if rangeEqLit src s0 en "DifferentIndividualsAtom" then
      let (_, st) ← expectLParen src len st
      let (a1, st) ← parseSWRLIArg src len st
      let (a2, st) ← parseSWRLIArg src len st
      let (_, st) ← expectRParen src len st
      return (.differentIndividualsAtom a1 a2, st)
    if rangeEqLit src s0 en "BuiltInAtom" then
      let (_, st) ← expectLParen src len st
      let (b, st) ← parseIRI src len st
      let (args, st) ← parseManyUntilRParen parseSWRLDArg src len st
      return (.builtinAtom b args, st)
  if tok.kind == .ident then
    throw s!"unsupported SWRL atom keyword: {decodeIdent src tok}"
  else
    throw s!"expected SWRL atom keyword, got {tokRepr src tok}"

private def parseSWRLRule : Parser SWRL.SWRLRule := fun src len st => do
  let (_, st) ← expectLParen src len st
  let (_, st) ← skipAnnotations src len st
  let (btok, st) ← nextTok src len st
  if !(btok.kind == .ident && !btok.hasEsc && rangeEqLit src btok.start btok.stop "Body") then
    throw s!"expected 'Body' in DLSafeRule, got {tokRepr src btok}"
  let (_, st) ← expectLParen src len st
  let (body, st) ← parseManyUntilRParen parseSWRLAtom src len st
  let (htok, st) ← nextTok src len st
  if !(htok.kind == .ident && !htok.hasEsc && rangeEqLit src htok.start htok.stop "Head") then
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
  if tok.kind == .ident && !tok.hasEsc then
    let s0 := tok.start; let en := tok.stop
    -- Hot path first: SubClassOf, Declaration, AnnotationAssertion, EquivalentClasses
    if rangeEqLit src s0 en "SubClassOf" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (a, st) ← parseClassExpr src len st
      let (b, st) ← parseClassExpr src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.subClassOf a b), st)
    if rangeEqLit src s0 en "Declaration" then
      let (d, st) ← parseEntityDecl src len st
      return (.decl d, st)
    if rangeEqLit src s0 en "AnnotationAssertion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (prop, st) ← parseIRI src len st
      let (subj, st) ← parseAnnotationSubject src len st
      let (val, st) ← parseAnnotationValue src len st
      let (_, st) ← expectRParen src len st
      return (.annot (.assertion prop subj val), st)
    if rangeEqLit src s0 en "EquivalentClasses" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (cs, st) ← parseManyUntilRParen parseClassExpr src len st
      return (.logical (.equivalentClasses cs), st)
    if rangeEqLit src s0 en "DisjointClasses" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (cs, st) ← parseManyUntilRParen parseClassExpr src len st
      return (.logical (.disjointClasses cs), st)
    if rangeEqLit src s0 en "ClassAssertion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (c, st) ← parseClassExpr src len st
      let (a, st) ← parseIndividual src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.classAssertion c a), st)
    if rangeEqLit src s0 en "ObjectPropertyAssertion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (a, st) ← parseIndividual src len st
      let (b, st) ← parseIndividual src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.objectAssertion r a b), st)
    if rangeEqLit src s0 en "DataPropertyAssertion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (dp, st) ← parseIRI src len st
      let (a, st) ← parseIndividual src len st
      let (l, st) ← parseLiteral src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.dataAssertion dp a l), st)
    if rangeEqLit src s0 en "Annotation" then
      let (_, st) ← skipBalanced src len st
      return (.ontAnnot, st)
    if rangeEqLit src s0 en "SubObjectPropertyOf" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (isChain, st) ← peekIsKw "ObjectPropertyChain" src len st
      if isChain then
        let (_, st) ← nextTok src len st
        let (_, st) ← expectLParen src len st
        let (rs, st) ← parseManyUntilRParen parseObjProp src len st
        let (sup, st) ← parseObjProp src len st
        let (_, st) ← expectRParen src len st
        return (.logical (.subObjectPropertyChain rs sup), st)
      else
        let (r, st) ← parseObjProp src len st
        let (s', st) ← parseObjProp src len st
        let (_, st) ← expectRParen src len st
        return (.logical (.subObjectProperty r s'), st)
    if rangeEqLit src s0 en "ObjectPropertyDomain" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (c, st) ← parseClassExpr src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.objectPropertyDomain r c), st)
    if rangeEqLit src s0 en "ObjectPropertyRange" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (c, st) ← parseClassExpr src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.objectPropertyRange r c), st)
    if rangeEqLit src s0 en "SubAnnotationPropertyOf" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (sub, st) ← parseIRI src len st
      let (sup, st) ← parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.annot (.subProperty sub sup), st)
    if rangeEqLit src s0 en "AnnotationPropertyDomain" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (prop, st) ← parseIRI src len st
      let (dom, st) ← parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.annot (.domain prop dom), st)
    if rangeEqLit src s0 en "AnnotationPropertyRange" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (prop, st) ← parseIRI src len st
      let (rng, st) ← parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.annot (.range prop rng), st)
    if rangeEqLit src s0 en "DisjointUnion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (h, st) ← parseIRI src len st
      let (cs, st) ← parseManyUntilRParen parseClassExpr src len st
      return (.logical (.disjointUnion h cs), st)
    if rangeEqLit src s0 en "EquivalentObjectProperties" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (rs, st) ← parseManyUntilRParen parseObjProp src len st
      return (.logical (.equivalentObjectProperties rs), st)
    if rangeEqLit src s0 en "DisjointObjectProperties" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (rs, st) ← parseManyUntilRParen parseObjProp src len st
      return (.logical (.disjointObjectProperties rs), st)
    if rangeEqLit src s0 en "InverseObjectProperties" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (s', st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.inverseObjectProperties r s'), st)
    if rangeEqLit src s0 en "FunctionalObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.functionalObjectProperty r), st)
    if rangeEqLit src s0 en "InverseFunctionalObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.inverseFunctionalObjectProperty r), st)
    if rangeEqLit src s0 en "ReflexiveObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.reflexiveObjectProperty r), st)
    if rangeEqLit src s0 en "IrreflexiveObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.irreflexiveObjectProperty r), st)
    if rangeEqLit src s0 en "SymmetricObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.symmetricObjectProperty r), st)
    if rangeEqLit src s0 en "AsymmetricObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.asymmetricObjectProperty r), st)
    if rangeEqLit src s0 en "TransitiveObjectProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.transitiveObjectProperty r), st)
    if rangeEqLit src s0 en "SubDataPropertyOf" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseIRI src len st
      let (s', st) ← parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.subDataProperty r s'), st)
    if rangeEqLit src s0 en "EquivalentDataProperties" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (ds, st) ← parseManyUntilRParen parseIRI src len st
      return (.logical (.equivalentDataProperties ds), st)
    if rangeEqLit src s0 en "DisjointDataProperties" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (ds, st) ← parseManyUntilRParen parseIRI src len st
      return (.logical (.disjointDataProperties ds), st)
    if rangeEqLit src s0 en "DataPropertyDomain" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (dp, st) ← parseIRI src len st
      let (c, st) ← parseClassExpr src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.dataPropertyDomain dp c), st)
    if rangeEqLit src s0 en "DataPropertyRange" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (dp, st) ← parseIRI src len st
      let (d, st) ← parseDataRange src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.dataPropertyRange dp d), st)
    if rangeEqLit src s0 en "FunctionalDataProperty" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (dp, st) ← parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.functionalDataProperty dp), st)
    if rangeEqLit src s0 en "DatatypeDefinition" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (dt, st) ← parseIRI src len st
      let (d, st) ← parseDataRange src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.datatypeDefinition dt d), st)
    if rangeEqLit src s0 en "HasKey" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (c, st) ← parseClassExpr src len st
      let (_, st) ← expectLParen src len st
      let (os, st) ← parseManyUntilRParen parseObjProp src len st
      let (_, st) ← expectLParen src len st
      let (ds, st) ← parseManyUntilRParen parseIRI src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.hasKey c os ds), st)
    if rangeEqLit src s0 en "SameIndividual" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (inds, st) ← parseManyUntilRParen parseIndividual src len st
      return (.logical (.sameIndividuals inds), st)
    if rangeEqLit src s0 en "DifferentIndividuals" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (inds, st) ← parseManyUntilRParen parseIndividual src len st
      return (.logical (.differentIndividuals inds), st)
    if rangeEqLit src s0 en "NegativeObjectPropertyAssertion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (r, st) ← parseObjProp src len st
      let (a, st) ← parseIndividual src len st
      let (b, st) ← parseIndividual src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.negativeObjectAssertion r a b), st)
    if rangeEqLit src s0 en "NegativeDataPropertyAssertion" then
      let (_, st) ← expectLParen src len st
      let (_, st) ← skipAnnotations src len st
      let (dp, st) ← parseIRI src len st
      let (a, st) ← parseIndividual src len st
      let (l, st) ← parseLiteral src len st
      let (_, st) ← expectRParen src len st
      return (.logical (.negativeDataAssertion dp a l), st)
    if rangeEqLit src s0 en "DLSafeRule" then
      let (r, st) ← parseSWRLRule src len st
      return (.rule r, st)
  if tok.kind == .ident then
    throw s!"unsupported Functional Syntax axiom: {decodeIdent src tok}"
  else
    throw s!"expected axiom keyword, got {tokRepr src tok}"

private def addPrefix (pfx : String) (iri : IRI) : Parser Unit := fun _ _ st =>
  let { pos, peeked, prefixes, prefixIndex, expanded := _, iriPool, iriSlicePool,
        expandedSlice := _, iriBudget, docId } := st
  let prefixIndex := prefixIndex.insert pfx iri
  .ok ((), { pos, peeked, prefixes := (pfx, iri) :: prefixes, prefixIndex, expanded := {},
             iriPool, iriSlicePool, expandedSlice := {}, iriBudget, docId })

private def parsePrefixDecls : Parser Unit := fun src len st => do
  let mut st := st
  while true do
    let (isPfx, st1) ← peekIsKw "Prefix" src len st
    if !isPfx then return ((), st1)
    let (_, st1) ← nextTok src len st1
    let (_, st1) ← expectLParen src len st1
    let (pfxTok, st1) ← nextTok src len st1
    let pfx ← match pfxTok.kind with
      | .ident =>
        let str := decodeIdent src pfxTok
        let n := str.utf8ByteSize
        if n > 0 && byteAt str (n - 1) == 0x3A then
          pure (rawExtract str 0 (n - 1))
        else
          throw s!"expected prefix name ending with ':', got '{str}'"
      | _ => throw s!"expected prefix name, got {tokRepr src pfxTok}"
    let (eqTok, st1) ← nextTok src len st1
    if eqTok.kind != .eq then
      throw s!"expected '=' in Prefix declaration, got {tokRepr src eqTok}"
    let (iriTok, st1) ← nextTok src len st1
    let (iri, st1) ← match iriTok.kind with
      | .iri =>
        if iriTok.start == iriTok.stop then
          throw "empty <IRI> in Prefix declaration"
        else
          internSlice iriTok src len st1
      | _ => throw s!"expected <IRI> in Prefix declaration, got {tokRepr src iriTok}"
    let (_, st1) ← expectRParen src len st1
    let (_, st1) ← addPrefix pfx iri src len st1
    st := st1
  return ((), st)

private def rangeHasColon (s : String) (start stop : Nat) : Bool := Id.run do
  let mut i := start
  while i < stop do
    if byteAt s i == 0x3A then return true
    i := i + 1
  return false

private def parseOptionalHeaderIRI : Parser (Option IRI) := fun src len st => do
  let (tok?, st) ← peek src len st
  match tok? with
  | some tok =>
    if tok.kind == .iri then
      let (_, st) ← nextTok src len st
      let (iri, st) ← internSlice tok src len st
      return (some iri, st)
    else if tok.kind == .ident then
      if rangeHasColon src tok.start tok.stop then
        let (_, st) ← nextTok src len st
        let (iri, st) ← expandIRITok tok src len st
        return (some iri, st)
      else
        return (none, st)
    else
      return (none, st)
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
    `Ontology(...)` (depth 0), skipping `<IRI>`s, string literals (with `\` escapes),
    `# ... \n` comments, and `PN_LOCAL_ESC` escapes inside identifiers. Records split offsets
    right after top-level `)` tokens (depth returning from 1 to 0) approximately every
    `chunkBytes`. Returns `some (splits, bodyEnd)` or `none` if EOF is reached before that `)`. -/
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
        if p + 1 < len then skipStr (nextCharPos s (p + 1))
        else none
      else skipStr (p + 1)
  skipComment (p : Nat) : Nat :=
    if p >= len then p
    else if byteAt s p == 0x0A then p + 1
    else skipComment (p + 1)
  skipIdent (p : Nat) : Nat :=
    if p >= len then p
    else
      let bi := byteAt s p
      if bi < 0x80 then
        if isAsciiIdentByte bi then skipIdent (p + 1)
        else if bi == 0x5C && p + 1 < len && isPnLocalEscByte (byteAt s (p + 1)) then
          skipIdent (p + 2)
        else p
      else skipIdent (p + 1)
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
      else if (b < 0x80 && isAsciiIdentByte b) || b >= 0x80 then
        go (skipIdent (p + 1)) depth nextTarget splits
      else
        go (p + 1) depth nextTarget splits

/-- Parse all top-level items (`Import` or `parseItem`) within byte slice `[lo, hi)`. -/
private def parseBodyChunk (input : String) (docId : String) (prefixes : PrefixMap)
    (prefixIndex : Std.HashMap String IRI) (iriBudget : Nat) (lo hi : Nat) : Except String ChunkResult := do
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
    return ({ imps, decls, annots, axioms, rules, iriLeft := 0 } : ChunkResult)
  ) input hi initState
  return { res with iriLeft := st.iriBudget }

private def concatChunksToList {α : Type} (chunks : Array ChunkResult)
    (proj : ChunkResult → Array α) : List α :=
  chunks.foldr (fun c acc => (proj c).foldr List.cons acc) []

/-! ### 6. Public Entry Point -/

/-- Byte-level drop-in replacement for `FunctionalSyntax.parseDocumentWithId`.
    When `numWorkers >= 2` and the ontology body is at least 1 MiB, top-level items are
    parsed in parallel across up to `min numWorkers 16` chunks via `Task.spawn`. -/
def parseDocumentWithId (docId : String) (input : String) (numWorkers : Nat := 4) :
    Except String ParsedDocument := do
  let len := input.utf8ByteSize
  let initState : ParseState := {
    docId := docId
    prefixIndex := Std.HashMap.ofList defaultPrefixes
    iriBudget := iriExpansionBudget len
  }
  let ((ontIRI, verIRI), stHdr) ← (do
    parsePrefixDecls
    let hdr ← nextTok
    if !(hdr.kind == TokKind.ident && !hdr.hasEsc && rangeEqLit input hdr.start hdr.stop "Ontology") then
      throw s!"expected 'Ontology', got {tokRepr input hdr}"
    expectLParen
    let ontIRI ← parseOptionalHeaderIRI
    let verIRI ← if ontIRI.isSome then parseOptionalHeaderIRI else pure none
    return (ontIRI, verIRI)
  ) input len initState
  let bodyStart := stHdr.pos
  let remaining := len - bodyStart
  let maxChunks := min numWorkers maxParallelChunks
  -- Parallel path for large document bodies (>= 1 MiB)
  if maxChunks >= 2 && remaining >= parallelMinBytes then
    let targetChunks := min maxChunks (remaining / (512 * 1024))
    let chunkBytes := remaining / targetChunks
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
            Task.spawn fun () => parseBodyChunk input docId prefixes prefixIndex stHdr.iriBudget lo hi
          let mut chunkResults : Array ChunkResult := Array.mkEmpty tasks.size
          -- Each chunk may use the whole budget; together they may not either.
          let mut iriUsed := 0
          for t in tasks do
            let r ← t.get
            iriUsed := iriUsed + (stHdr.iriBudget - r.iriLeft)
            chunkResults := chunkResults.push r
          if iriUsed > stHdr.iriBudget then throw iriExpansionError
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
  -- Sequential path (small documents or unbalanced bodies needing exact error reporting)
  let ((imps, decls, annots, ont, rules), st) ← (do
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

/-- Byte-level drop-in replacement for `FunctionalSyntax.parseDocument`. -/
def parseDocument (input : String) : Except String ParsedDocument :=
  parseDocumentWithId "doc:0" input

end Sabrina.OWL2.FunctionalSyntaxFast
