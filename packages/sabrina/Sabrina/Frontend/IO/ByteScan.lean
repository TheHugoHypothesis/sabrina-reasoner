/-! Byte-level helpers that the fast readers of the functional syntax, Turtle and RDF/XML share. -/

namespace Sabrina.OWL2.ByteScan

@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

@[inline] def rawExtract (s : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract s ⟨start⟩ ⟨stop⟩

@[inline] def rangeEqLit (s : String) (start stop : Nat) (lit : String) : Bool :=
  let n := stop - start
  if n != lit.utf8ByteSize then false
  else Id.run do
    let mut k := 0
    while k < n do
      if byteAt s (start + k) != byteAt lit k then return false
      k := k + 1
    return true

@[inline] def isAsciiWS (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

/-- W3C SPARQL/OWL 2 `PN_LOCAL_ESC` characters permitted after `\` inside prefixed names. -/
@[inline] def isPnLocalEscByte (b : UInt8) : Bool :=
  b == 0x5F || b == 0x7E || b == 0x2E || b == 0x2D || b == 0x21 || b == 0x24 || b == 0x26 ||
  b == 0x27 || b == 0x28 || b == 0x29 || b == 0x2A || b == 0x2B || b == 0x2C || b == 0x3B ||
  b == 0x3D || b == 0x2F || b == 0x3F || b == 0x23 || b == 0x40 || b == 0x25

/-- Skip whitespace and `# ... \n` comments starting at `p`. -/
partial def skipWSAndComments (s : String) (len p : Nat) : Nat :=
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

end Sabrina.OWL2.ByteScan
