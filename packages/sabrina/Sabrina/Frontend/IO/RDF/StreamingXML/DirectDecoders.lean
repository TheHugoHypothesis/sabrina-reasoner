import Sabrina.Frontend.IO.RDF.StreamingXML.Primitives
import Sabrina.Frontend.IO.ByteScan

namespace Sabrina.OWL2.RDF.StreamingXML

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.ByteScan (byteAt rawExtract rangeEqLit)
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
        let decoded ← match unescapeRange (← get).entities (← get).entityBudget s tStart q with
          | .ok (v, b) => modify (fun st' => { st' with entityBudget := b }); pure v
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
    let (tagIRI, _) ← resolveNodeTag scope ts te
    let na ← classifyNodeAttrs scope rawAttrs
    let subj : RDFTerm ← match na.about?, na.id?, na.nodeId? with
      | some a, none, none => pure (.iri ((← resolveIRIFastM scope a)))
      | none, some i, none => pure (.iri ((← resolveIRIFastM scope ("#" ++ i))))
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
    let (tagIRI, _) ← resolvePropTag scope ts te
    let predIRI ← numberLi tagIRI
    let pa ← classifyPropAttrs scope rawAttrs
    let stmtId? ← pa.id?.mapM (fun i => do return RDFTerm.iri (← resolveIRIFastM scope ("#" ++ i)))
    -- The triple of this property element, reified when it has `rdf:ID` (RDF/XML §7.2.21).
    let emitStmt (o : RDFTerm) : StreamM Unit := do
      emitResidual subj predIRI o
      if let some r := stmtId? then
        emitResidual r rdfType (.iri (rdfNS ++ "Statement"))
        emitResidual r (rdfNS ++ "subject") subj
        emitResidual r (rdfNS ++ "predicate") (.iri predIRI)
        emitResidual r (rdfNS ++ "object") o
    -- Fast skip for known annotation properties when !keepAnnotations and subject != header
    let stNow ← get
    let isKnownAnnot := !stNow.keepAnnotations && isAnnotPropNow stNow predIRI &&
      stNow.ontologyHeaderTerm != some subj &&
      pa.parseType?.isNone && pa.simple
    if isKnownAnnot then
      if selfClose then return ()
      if let some pNext := tryFastSkipLeafBody s len ts te stNow.pos then
        set { stNow with pos := pNext }
        return ()
    match pa.parseType? with
    | some "Resource" =>
      let b ← freshBNode
      emitStmt b
      if !selfClose then withLiScope do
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
            let item ← withLiScope (parseNodeToResidual scope)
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
      emitStmt head
    | some "Literal" =>
      let xmlStr ← if selfClose then pure "" else captureRawXMLChildren ts te
      -- The value is the exclusive canonical form of the content (RDF/XML §7.2.17).
      let inScope := scope.nsMap.toList ++ (match scope.defaultNS with | some d => [("", d)] | none => [])
      let lex := (Datatypes.canonicalizeXMLLiteralIn inScope xmlStr).getD xmlStr
      emitStmt (.literal lex rdfXMLLiteral none)
    | some other =>
      throw s!"unsupported rdf:parseType='{other}'"
    | none =>
      match pa.resource?, pa.nodeId? with
      | some r, none =>
        let obj := RDFTerm.iri ((← resolveIRIFastM scope r))
        emitStmt obj
        if !pa.extraProps.isEmpty then emitPropAttrList scope obj pa.extraProps
        if !selfClose then
          match ← readLeafTextOrDetectChild ts te with
          | .ok _ => pure ()
          | .error () => throw s!"unexpected child element inside rdf:resource property <{rawExtract s ts te}>"
      | none, some nid =>
        let obj := RDFTerm.bnode nid
        emitStmt obj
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
            emitStmt obj
            emitPropAttrList scope obj pa.extraProps
          else
            let dtOpt ← pa.datatype?.mapM (resolveIRIFastM scope)
            emitStmt (makeLiteralTerm "" dtOpt scope.lang)
        else
          match ← readLeafTextOrDetectChild ts te with
          | .ok lex =>
            if !pa.extraProps.isEmpty && lex.toList.all (·.isWhitespace) then
              let obj ← freshBNode
              emitStmt obj
              emitPropAttrList scope obj pa.extraProps
            else
              let dtOpt ← pa.datatype?.mapM (resolveIRIFastM scope)
              emitStmt (makeLiteralTerm lex dtOpt scope.lang)
          | .error () =>
            -- Single child node element
            let obj ← withLiScope (parseNodeToResidual scope)
            emitStmt obj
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

def parseNonNegIntStr (lex : String) : Option Nat := Id.run do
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

def skipToNextTagOrClose (ts te : Nat) : StreamM Bool := do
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
  let out : InlineRes ObjectProperty ← (do
    let (_, tagKind) ← resolveNodeTag scope ts te
    let na ← classifyNodeAttrs scope rawAttrs
    if !na.extraProps.isEmpty || na.nodeId?.isSome || (na.about?.isSome && na.id?.isSome) then return .fallback
    let subjIRI? : Option IRI ← match na.about?, na.id? with
      | some a, none => some <$> resolveIRIFastM scope a
      | none, some i => some <$> resolveIRIFastM scope ("#" ++ i)
      | _, _ => pure none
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
        let (_, pKind) ← resolvePropTag pScope pts pte
        let pa ← classifyPropAttrs pScope pRawAttrs
        restoreCache pSaved
        if pKind == .owlInverseOf && invTarget.isNone && pa.parseType?.isNone &&
           pa.simple && pa.nodeId?.isNone then
          if let some r := pa.resource? then
            if !pSelfClose then
              if !(← skipToNextTagOrClose pts pte) then ok := false; break
            invTarget := some ((← resolveIRIFastM pScope r))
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
  if pa.parseType?.isSome || !pa.simple || pa.nodeId?.isSome then
    return .fallback
  if let some r := pa.resource? then
    let iri := (← resolveIRIFastM pScope r)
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
  let out : InlineRes ClassExpr ← (do
    let (_, tagKind) ← resolveNodeTag scope ts te
    let na ← classifyNodeAttrs scope rawAttrs
    if !na.extraProps.isEmpty || na.nodeId?.isSome || (na.about?.isSome && na.id?.isSome) then return .fallback
    let subjIRI? : Option IRI ← match na.about?, na.id? with
      | some a, none => some <$> resolveIRIFastM scope a
      | none, some i => some <$> resolveIRIFastM scope ("#" ++ i)
      | _, _ => pure none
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
          let (_, pKind) ← resolvePropTag pScope pts pte
          let pa ← classifyPropAttrs pScope pRawAttrs
          match pKind with
          | .owlOnProperty =>
            if onProp?.isSome || pa.parseType?.isSome || !pa.simple || pa.nodeId?.isSome then
              restoreCache pSaved; ok := false; break
            if let some r := pa.resource? then
              if !pSelfClose then
                if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
              let pIRI := (← resolveIRIFastM pScope r)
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
            if fillerKind != 0 || pa.parseType?.isSome || !pa.simple || pa.nodeId?.isSome then
              restoreCache pSaved; ok := false; break
            if let some r := pa.resource? then
              if !pSelfClose then
                if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
              fillerKind := 3
              hasValInd? := some (.named ((← resolveIRIFastM pScope r)))
              restoreCache pSaved
            else restoreCache pSaved; ok := false; break
          | .owlHasSelf =>
            if fillerKind != 0 || pa.parseType?.isSome || !pa.simple ||
               pa.resource?.isSome || pa.nodeId?.isSome || pSelfClose then
              restoreCache pSaved; ok := false; break
            match ← readLeafTextOrDetectChild pts pte with
            | .ok "true" => fillerKind := 4; restoreCache pSaved
            | _ => restoreCache pSaved; ok := false; break
          | .owlMinQualifiedCardinality | .owlMaxQualifiedCardinality | .owlQualifiedCardinality
          | .owlMinCardinality | .owlMaxCardinality | .owlCardinality =>
            if fillerKind != 0 || pa.parseType?.isSome || !pa.simple ||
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
        let (_, pKind) ← resolvePropTag pScope pts pte
        let pa ← classifyPropAttrs pScope pRawAttrs
        let innerRes : InlineRes ClassExpr ← match pKind with
          | .owlComplementOf =>
            match ← tryParseClassExprPropObj pScope pts pte pa pSelfClose with
            | .ok c ds ups => pure (.ok (.complement c) ds ups)
            | .fallback => pure .fallback
          | .owlIntersectionOf | .owlUnionOf =>
            if pa.parseType? == some "Collection" && pa.simple && !pSelfClose then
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
            if pa.parseType? == some "Collection" && pa.simple && !pSelfClose then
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
                let (_, iKind) ← resolveNodeTag iScope its ite
                let ina ← classifyNodeAttrs iScope iRawAttrs
                restoreCache iSaved
                if !ina.extraProps.isEmpty || ina.nodeId?.isSome then ok := false; break
                let iri? : Option IRI ← match ina.about?, ina.id? with
                  | some a, none => some <$> resolveIRIFastM iScope a
                  | none, some i => some <$> resolveIRIFastM iScope ("#" ++ i)
                  | _, _ => pure none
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
  -- Several headers: the graph mapper merges them (`mapRDFGraph`), so fall back to it.
  if hc > 1 || st0.sawNonHeaderNode then
    modify fun st => { st with needsFallback := true }
  let hdrTerm : RDFTerm ← match na.about?, na.id?, na.nodeId? with
    | some a, none, none => pure (.iri ((← resolveIRIFastM scope a)))
    | none, some i, none => pure (.iri ((← resolveIRIFastM scope ("#" ++ i))))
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
      let iri ← resolveIRIFastM scope val
      emitResidual hdrTerm rdfType (.iri iri)
    else if iri == owlVersionIRI then
      let v ← resolveIRIFastM scope val
      modify fun st => { st with versionIRI := some v }
    else if iri == owlImports then
      let v ← resolveIRIFastM scope val
      modify fun st => { st with imports := st.imports.push v }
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
    let (_, pKind) ← resolvePropTag pScope pts pte
    let pa ← classifyPropAttrs pScope pRawAttrs
    match pKind with
    | .owlVersionIRI =>
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if !pSelfClose then
            if !(← skipToNextTagOrClose pts pte) then
              restoreCache pSaved
              modify fun st => { st with pos := propStart }
              parsePropToResidual scope hdrTerm
              continue
          let vIRI := (← resolveIRIFastM pScope r)
          modify fun st => { st with versionIRI := some vIRI }
          restoreCache pSaved
        else
          -- A nested node element as the object: the residual mapper reads it.
          restoreCache pSaved
          modify fun st => { st with pos := propStart }
          parsePropToResidual scope hdrTerm
      else
        restoreCache pSaved
        modify fun st => { st with pos := propStart }
        parsePropToResidual scope hdrTerm
    | .owlImports =>
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if !pSelfClose then
            if !(← skipToNextTagOrClose pts pte) then
              restoreCache pSaved
              modify fun st => { st with pos := propStart }
              parsePropToResidual scope hdrTerm
              continue
          let impIRI := (← resolveIRIFastM pScope r)
          modify fun st => { st with imports := st.imports.push impIRI }
          restoreCache pSaved
        else
          -- A nested node element as the object: the residual mapper reads it.
          restoreCache pSaved
          modify fun st => { st with pos := propStart }
          parsePropToResidual scope hdrTerm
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
      if pa.parseType?.isNone && pa.simple then
        if pSelfClose then continue
        let stAfter ← get
        if let some pNext := tryFastSkipLeafBody s len pts pte stAfter.pos then
          set { stAfter with pos := pNext }
          continue
      modify fun st => { st with pos := propStart }
      parsePropToResidual scope hdrTerm

/-- Zero-allocation byte-level skip for a known annotation-property child tag starting
    at `tagNamePos` (right after `<`). Returns `some posAfterClose` iff all attributes
    are simple leaf attributes (no `xmlns`, `xml:base`, `rdf:parseType`, `rdf:ID`, or
    extra property attrs) and the body is a simple leaf (or self-closing). -/
private def tryFastSkipSimpleAnnotAfterName (s : String) (len : Nat)
    (ts te pos0 : Nat) : Option Nat := Id.run do
  let mut p := pos0
  let mut selfClose := false
  while true do
    p := skipWSAt s len p
    if p >= len then return none
    let b := byteAt s p
    if b == 0x3E then -- '>'
      p := p + 1; break
    else if b == 0x2F && p + 1 < len && byteAt s (p + 1) == 0x3E then -- '/>'
      p := p + 2; selfClose := true; break
    let ans := p
    while p < len && isXmlNameByte (byteAt s p) do p := p + 1
    let ane := p
    if ane == ans then return none
    let okAttr :=
      rangeEqLit s ans ane "rdf:resource" ||
      rangeEqLit s ans ane "rdf:nodeID" ||
      rangeEqLit s ans ane "rdf:datatype" ||
      rangeEqLit s ans ane "xml:lang"
    if !okAttr then return none
    p := skipWSAt s len p
    if p >= len || byteAt s p != 0x3D then return none
    p := skipWSAt s len (p + 1)
    if p >= len then return none
    let q := byteAt s p
    if q != 0x22 && q != 0x27 then return none
    p := p + 1
    let mut closed := false
    while p < len do
      if byteAt s p == q then
        p := p + 1; closed := true; break
      p := p + 1
    if !closed then return none
  if selfClose then return some p
  else return tryFastSkipLeafBody s len ts te p

@[inline] private def inSkipAnnCache (s : String) (cache : Array (Nat × Nat))
    (ts te : Nat) : Bool := Id.run do
  let n := cache.size
  let mut i := 0
  while i < n do
    let (cs, ce) := cache[i]!
    if bytesEqRange s cs ce ts te then return true
    i := i + 1
  return false

/-- Pure zero-allocation helper to check and skip a cached annotation child tag.
    Kept outside `StreamM` so the caller never holds `StreamState` alive across loops
    (keeping `declarations` and `directAxioms` strictly `RC = 1`). -/
@[inline] private def trySkipCachedAnnot (s : String) (len : Nat)
    (cache : Array (Nat × Nat)) (propStart : Nat) : Option Nat := Id.run do
  if cache.isEmpty then return none
  let fts := propStart + 1
  let mut fte := fts
  while fte < len && isXmlNameByte (byteAt s fte) do fte := fte + 1
  if fte > fts && inSkipAnnCache s cache fts fte then
    return tryFastSkipSimpleAnnotAfterName s len fts fte fte
  return none

private def streamNamedEntityChildren (scope : NsScope) (ts te : Nat)
    (kind : EntityKind) (subjIRI : IRI) : StreamM Unit := do
  let (s, len, keepAnnGlobal) ← do
    let st0 ← get
    pure (st0.src, st0.len, st0.keepAnnotations)
  let subj : RDFTerm := .iri subjIRI
  while true do
    if ← skipToNextTagOrClose ts te then break
    let propStart ← do
      let st ← get
      pure st.pos
    if byteAt s propStart != 0x3C then
      throw s!"unexpected character data inside <{rawExtract s ts te}>"
    -- Fast path 0 (zero Array RawAttr / zero String alloc): if !keepAnnotations and the
    -- raw tag byte range matches a confirmed annotation property in the current xmlns scope,
    -- skip attributes and leaf body strictly at the byte level.
    if !keepAnnGlobal then
      let pNext? ← modifyGet fun st =>
        let r := trySkipCachedAnnot s len st.skipAnnCache propStart
        match r with
        | some pNext => (some pNext, { st with pos := pNext })
        | none => (none, { st with pos := propStart + 1 })
      if pNext?.isSome then continue
    else
      modify fun st => { st with pos := propStart + 1 }
    let (pts, pte) ← scanNameRange
    let (pRawAttrs, pSelfClose) ← scanAttrs
    let (pScope, pSaved) ← updateScope scope pRawAttrs
    let (predIRI, pKind) ← resolvePropTag pScope pts pte
    -- Fast path 1: Known annotation property (covers ~55% of all OBO elements!)
    let (isAnn, keepAnn, docId) ← do
      let stNow ← get
      pure (isAnnotPropNow stNow predIRI, stNow.keepAnnotations, stNow.docId)
    if isAnn then
      if !keepAnn && pSaved.isNone then
        modify fun st =>
          if st.skipAnnCache.size < 24 && !inSkipAnnCache s st.skipAnnCache pts pte then
            { st with skipAnnCache := st.skipAnnCache.push (pts, pte) }
          else st
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.simple then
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
              addDirectAnnot (.assertion predIRI (.iri subjIRI) (.iri ((← resolveIRIFastM pScope r))))
              restoreCache pSaved; continue
          | none, some nid =>
            let ok ← if pSelfClose then pure true else skipToNextTagOrClose pts pte
            if ok then
              addDirectAnnot (.assertion predIRI (.iri subjIRI) (.anonymous docId nid))
              restoreCache pSaved; continue
          | none, none =>
            if pSelfClose then
              let dtOpt ← pa.datatype?.mapM (resolveIRIFastM pScope)
              if let some lit := (makeLiteralTerm "" dtOpt pScope.lang).toOwlLiteral then
                addDirectAnnot (.assertion predIRI (.iri subjIRI) (.literal lit))
                restoreCache pSaved; continue
            else
              let savedPos := (← get).pos
              match ← readLeafTextOrDetectChild pts pte with
              | .ok lex =>
                let dtOpt ← pa.datatype?.mapM (resolveIRIFastM pScope)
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
      if pa.parseType? == some "Collection" && pa.simple && !pSelfClose then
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
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          let tyIRI := (← resolveIRIFastM pScope r)
          if tyIRI == owlClass then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then handled := true
    | .objectProperty, .rdfType =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          let tyIRI := (← resolveIRIFastM pScope r)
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
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
            addDirectAxiom (.inverseObjectProperties (.named subjIRI) (.named ((← resolveIRIFastM pScope r))))
            handled := true
    | .objectProperty, .owlPropertyChainAxiom =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType? == some "Collection" && pa.simple && !pSelfClose then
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
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          let tyIRI := (← resolveIRIFastM pScope r)
          if tyIRI == owlNamedIndividual then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then handled := true
          else if !isSpecialTypeIRI tyIRI then
            if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
              addDirectAxiom (.classAssertion (.named tyIRI) (.named subjIRI))
              handled := true
    | .namedIndividual, .owlSameAs =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
            addDirectAxiom (.sameIndividuals [.named subjIRI, .named ((← resolveIRIFastM pScope r))])
            handled := true
    | .namedIndividual, .owlDifferentFrom =>
      let pa ← classifyPropAttrs pScope pRawAttrs
      if pa.parseType?.isNone && pa.simple && pa.nodeId?.isNone then
        if let some r := pa.resource? then
          if ← (if pSelfClose then pure true else skipToNextTagOrClose pts pte) then
            addDirectAxiom (.differentIndividuals [.named subjIRI, .named ((← resolveIRIFastM pScope r))])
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
    let (_, pKind) ← resolvePropTag pScope pts pte
    let pa ← classifyPropAttrs pScope pRawAttrs
    if pKind == .owlMembers && members?.isNone && pa.parseType? == some "Collection" &&
       pa.simple && !pSelfClose then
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
    let (_, pKind) ← resolvePropTag pScope pts pte
    let pa ← classifyPropAttrs pScope pRawAttrs
    match pKind with
    | .owlOnProperty =>
      if onProp?.isSome || pa.parseType?.isSome || !pa.simple || pa.nodeId?.isSome then
        restoreCache pSaved; ok := false; break
      if let some r := pa.resource? then
        if !pSelfClose then
          if !(← skipToNextTagOrClose pts pte) then restoreCache pSaved; ok := false; break
        let pIRI := (← resolveIRIFastM pScope r)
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
def streamTopLevelNode (parentScope : NsScope) : StreamM Unit := do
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
  let (_, tagKind) ← resolveNodeTag scope ts te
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
    let _ ← withLiScope (parseNodeToResidual parentScope)
    return
  -- Case 2: owl:Ontology header
  if tagKind == .owlOntology then
    withLiScope (streamOntologyHeader scope ts te na selfClose)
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
      | some a, none, none => pure (some ((← resolveIRIFastM scope a)))
      | none, some i, none => pure (some ((← resolveIRIFastM scope ("#" ++ i))))
      | _, _, _ => pure none
    if let some subjIRI := subjIRI? then
      let stNow ← get
      if stNow.ontologyHeaderTerm != some (.iri subjIRI) then
        addDecl dk subjIRI
        if !na.extraProps.isEmpty then
          emitPropAttrList scope (.iri subjIRI) na.extraProps
        if !selfClose then
          withLiScope (streamNamedEntityChildren scope ts te dk subjIRI)
        restoreCache savedCache
        return
  -- Case 4: Top-level anonymous owl:AllDisjointClasses
  if tagKind == .owlAllDisjointClasses &&
     na.about?.isNone && na.id?.isNone && na.nodeId?.isNone && na.extraProps.isEmpty then
    let ok ← tryStreamAllDisjointClasses scope ts te selfClose
    restoreCache savedCache
    if ok then return
    modify fun st => { st with pos := nodeStart }
    let _ ← withLiScope (parseNodeToResidual parentScope)
    return
  -- Case 5: Top-level anonymous owl:Restriction GCI/disjointness
  if tagKind == .owlRestriction &&
     na.about?.isNone && na.id?.isNone && na.nodeId?.isNone && na.extraProps.isEmpty then
    let ok ← tryStreamTopLevelRestriction scope ts te selfClose
    restoreCache savedCache
    if ok then return
    modify fun st => { st with pos := nodeStart }
    let _ ← withLiScope (parseNodeToResidual parentScope)
    return
  -- Case 6: Non-anonymous owl:Axiom / owl:Annotation could invalidate earlier direct axioms on same IRI
  if (tagKind == .owlAxiom || tagKind == .owlAnnotation) &&
     (na.about?.isSome || na.id?.isSome) then
    modify fun st => { st with needsFallback := true }
  -- Case 7: General node (rdf:Description, rdf:nodeID blank nodes, SWRL, AllDifferent, etc.)
  restoreCache savedCache
  modify fun st => { st with pos := nodeStart }
  let _ ← withLiScope (parseNodeToResidual parentScope)

end Sabrina.OWL2.RDF.StreamingXML
