import Std.Data.HashMap
import Std.Data.HashSet
import Sabrina.Frontend.IO.RDF.Graph

/-! Native Lean 4 W3C Turtle 1.1 (`renderTurtle`) and RDF/XML 1.1 (`renderRDFXML`)
    serializers for `Sabrina.OWL2.RDF.RDFGraph`.

    Used together with `Sabrina.OWL2.RDF.OWLMapping.encodeOntologyRDF` to export
    materialized OWL 2 DL ontologies as `.ttl` and `.owl` (RDF/XML) files that
    round-trip cleanly through both SABRINA's native parsers and external OWL 2 tools. -/

namespace Sabrina.OWL2.RDF.Serialize

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF

/-! ### 1. Shared Helpers -/

private def standardPrefixes : List (String × IRI) := [
  ("rdf", rdfNS),
  ("rdfs", rdfsNS),
  ("owl", owlNS),
  ("xsd", xsdNS)
]

private def isXMLNameStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isXMLNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- An ASCII NCName: what the Turtle writer abbreviates as a local name. -/
private def isValidNCName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isXMLNameStart c && rest.all isXMLNameChar

/-- XML 1.0 `NameStartChar` without `:` (XML 1.0 Fifth Edition §2.3). -/
private def isXMLNameStartU (c : Char) : Bool :=
  let n := c.toNat
  c.isAlpha || c == '_' || (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) ||
  (0xF8 ≤ n && n ≤ 0x2FF) || (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) ||
  (0x200C ≤ n && n ≤ 0x200D) || (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) ||
  (0x3001 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- XML 1.0 `NameChar` without `:`. -/
private def isXMLNameCharU (c : Char) : Bool :=
  let n := c.toNat
  isXMLNameStartU c || c.isDigit || c == '-' || c == '.' || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- An NCName (Namespaces in XML 1.0): what an RDF/XML property element's local name must be. -/
private def isNCNameU (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isXMLNameStartU c && rest.all isXMLNameCharU

/-- A local name the Turtle writer may abbreviate: an ASCII NCName that does not end in `.`
    (a final `.` would end the statement, Turtle 1.1 `PN_LOCAL`). -/
private def isTurtleLocal (s : String) : Bool :=
  isValidNCName s && !s.endsWith "."

private def hexOf (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 n)

/-- A blank-node label valid in Turtle (`BLANK_NODE_LABEL`) and as an RDF/XML `rdf:nodeID`
    (an NCName), injectively: a label of ASCII letters and digits starting with a letter is
    kept; any other becomes `u_` followed by its characters with `_` written `__` and every
    character other than an ASCII letter or digit written `_hex_`. Kept labels contain no `_`,
    so the two kinds never collide. -/
private def sanitizeBNodeId (id : String) : String :=
  let plain := match id.toList with
    | c :: rest => c.isAlpha && rest.all Char.isAlphanum
    | [] => false
  if plain then id
  else
    "u_" ++ id.foldl (fun acc c =>
      if c.isAlphanum then acc.push c
      else if c == '_' then acc ++ "__"
      else acc ++ "_" ++ hexOf c.toNat ++ "_") ""

/-- Split an `rdf:PlainLiteral` lexical value `"text@lang"` at the last `'@'`. -/
private def splitPlainLiteral (lex : String) : String × String :=
  let cs := lex.toList.reverse
  let rec go (langRev : List Char) : List Char → Option (String × String)
    | [] => none
    | '@' :: rest => some (String.ofList rest.reverse, String.ofList langRev)
    | c :: rest => go (c :: langRev) rest
  match go [] cs with
  | some p => p
  | none => (lex, "")

/-! ### 2. W3C Turtle 1.1 Serializer -/

private def escapeTurtleString (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c) ""

private def renderTurtleIRI (prefixes : List (String × IRI)) (iri : IRI) : String :=
  let matched := prefixes.findSome? fun (pfx, ns) =>
    if !ns.isEmpty && iri.startsWith ns then
      let loc := String.ofList (iri.toList.drop ns.length)
      if isTurtleLocal loc then some s!"{pfx}:{loc}" else none
    else none
  match matched with
  | some qname => qname
  | none => s!"<{iri}>"

private def renderTurtleTerm (prefixes : List (String × IRI)) : RDFTerm → String
  | .iri i => renderTurtleIRI prefixes i
  | .bnode id => s!"_:{sanitizeBNodeId id}"
  | .literal lex dt lang? =>
    if dt == rdfPlainLiteral then
      let (txt, tag) := splitPlainLiteral lex
      let esc := escapeTurtleString txt
      if tag.isEmpty then s!"\"{esc}\"" else s!"\"{esc}\"@{tag}"
    else
      let esc := escapeTurtleString lex
      match lang? with
      | some l => if l.isEmpty then s!"\"{esc}\"" else s!"\"{esc}\"@{l}"
      | none =>
        if dt == xsdString then s!"\"{esc}\""
        else s!"\"{esc}\"^^{renderTurtleIRI prefixes dt}"

private def mergePrefixes (custom : PrefixMap) (triples : List RDFTriple := []) : List (String × IRI) := Id.run do
  let mut out : List (String × IRI) := standardPrefixes
  let usesSWRL := triples.any fun t =>
    t.predicate.startsWith swrlNS ||
    match t.object with | .iri u => u.startsWith swrlNS | _ => false
  let usesSWRLB := triples.any fun t =>
    match t.object with | .iri u => u.startsWith swrlbNS | _ => false
  if usesSWRL && !custom.any (fun (p, _) => p == "swrl") then
    out := out ++ [("swrl", swrlNS)]
  if usesSWRLB && !custom.any (fun (p, _) => p == "swrlb") then
    out := out ++ [("swrlb", swrlbNS)]
  for (pfx, ns) in custom do
    if !out.any (fun (p, _) => p == pfx) && !ns.isEmpty then
      out := out ++ [(pfx, ns)]
  return out

/-- Render an `RDFGraph` as a valid W3C Turtle 1.1 document. -/
def renderTurtle (g : RDFGraph) : String := Id.run do
  let pfxs := mergePrefixes g.prefixes g.triples
  let mut predicates : Std.HashMap IRI String := {}
  let mut lines : Array String := #[]
  for (pfx, ns) in pfxs do
    lines := lines.push s!"@prefix {pfx}: <{ns}> ."
  if !g.triples.isEmpty then
    lines := lines.push ""
  for t in g.triples do
    let s := renderTurtleTerm pfxs t.subject
    let p ← match predicates[t.predicate]? with
      | some name => pure name
      | none =>
        let name := renderTurtleIRI pfxs t.predicate
        predicates := predicates.insert t.predicate name
        pure name
    let o := renderTurtleTerm pfxs t.object
    lines := lines.push s!"{s} {p} {o} ."
  return "\n".intercalate lines.toList ++ "\n"

/-! ### 3. W3C RDF/XML 1.1 Serializer -/

/-- A character XML 1.0 cannot contain at all, not even as a character reference
    (XML 1.0 §2.2 `Char`). -/
private def xmlForbidden (c : Char) : Bool :=
  let n := c.toNat
  (n < 0x20 && n != 0x9 && n != 0xA && n != 0xD) || n == 0xFFFE || n == 0xFFFF

/-- Character data: `&`, `<`, `>` escaped, and a carriage return written `&#13;` (a raw one
    would become a line feed by XML end-of-line handling, §2.11). -/
private def xmlEscapeText (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '\r' => acc ++ "&#13;"
    | _ => acc.push c) ""

private def xmlEscapeAttr (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&quot;"
    | '\'' => acc ++ "&apos;"
    | '\r' => acc ++ "&#13;"
    | '\n' => acc ++ "&#10;"
    | '\t' => acc ++ "&#9;"
    | _ => acc.push c) ""

/-- Split a predicate IRI into `(namespace, local name)` for an RDF/XML property element: the
    local name is the longest NCName suffix. `none` when the IRI has no NCName suffix, so that
    no property element can name it (RDF 1.1 XML Syntax §2.5). -/
private def splitPredicateIRI (iri : IRI) : Option (String × String) :=
  let cs := iri.toList
  let rec scan (idx : Nat) : List Char → Option (String × String)
    | [] => none
    | rest@(_ :: tl) =>
      if idx > 0 && isNCNameU (String.ofList rest) then some (String.ofList (cs.take idx), String.ofList rest)
      else scan (idx + 1) tl
  scan 0 cs

private def subjectKey : RDFTerm → String
  | .iri i => "I:" ++ i
  | .bnode id => "B:" ++ sanitizeBNodeId id
  | .literal lex dt _ => "L:" ++ dt ++ ":" ++ lex

private def xmlSubjectTag : RDFTerm → String
  | .iri i => s!"  <rdf:Description rdf:about=\"{xmlEscapeAttr i}\">"
  | .bnode id => s!"  <rdf:Description rdf:nodeID=\"{sanitizeBNodeId id}\">"
  | .literal .. => "  <rdf:Description>"

/-- Why the graph cannot be written in RDF/XML, if it cannot: a predicate with no NCName
    suffix, or a literal with a character XML 1.0 forbids. -/
def rdfxmlUnwritable (g : RDFGraph) : Option String :=
  g.triples.findSome? fun t =>
    if (splitPredicateIRI t.predicate).isNone then
      some s!"RDF/XML cannot write the predicate <{t.predicate}>: its IRI does not end in an XML name"
    else match t.object with
      | .literal lex _ _ =>
        if lex.any xmlForbidden then
          some s!"RDF/XML cannot write the literal \"{lex.take 40}\": it contains a character XML 1.0 forbids"
        else none
      | _ => none

/-- Render an `RDFGraph` as a W3C RDF/XML 1.1 document, or say why RDF/XML cannot express it
    (`rdfxmlUnwritable`); Turtle can express every graph. -/
def renderRDFXML (g : RDFGraph) : Except String String :=
  match rdfxmlUnwritable g with
  | some why => .error s!"{why}; write Turtle or Functional-Style Syntax instead"
  | none => .ok (renderRDFXMLUnchecked g)
where
  renderRDFXMLUnchecked (g : RDFGraph) : String := Id.run do
  let mut nsToPfx : Std.HashMap String String := {}
  let mut usedPrefixes : Std.HashSet String := {}
  let mut pfxList : Array (String × String) := #[]
  for (pfx, ns) in standardPrefixes do
    nsToPfx := nsToPfx.insert ns pfx
    usedPrefixes := usedPrefixes.insert pfx
    pfxList := pfxList.push (pfx, ns)
  let usesSWRL := g.triples.any fun t =>
    t.predicate.startsWith swrlNS ||
    match t.object with | .iri u => u.startsWith swrlNS | _ => false
  if usesSWRL && !nsToPfx.contains swrlNS then
    nsToPfx := nsToPfx.insert swrlNS "swrl"
    usedPrefixes := usedPrefixes.insert "swrl"
    pfxList := pfxList.push ("swrl", swrlNS)
  for (pfx, ns) in g.prefixes do
    if !pfx.isEmpty && isValidNCName pfx && !ns.isEmpty && !nsToPfx.contains ns &&
        !usedPrefixes.contains pfx then
      nsToPfx := nsToPfx.insert ns pfx
      usedPrefixes := usedPrefixes.insert pfx
      pfxList := pfxList.push (pfx, ns)
  -- Assign IDs in first-seen order and resolve each predicate QName once.
  let mut nextNs : Nat := 1
  let mut predicateIds : Std.HashMap IRI Nat := {}
  let mut predicateTags : Array String := #[]
  let mut subjectIds : Std.HashMap String Nat := {}
  let mut subjectTags : Array String := #[]
  let mut groups : Array (Array (Nat × RDFTerm)) := #[]
  for t in g.triples do
    let predicateId ← match predicateIds[t.predicate]? with
      | some id => pure id
      | none =>
        let (ns, loc) := (splitPredicateIRI t.predicate).getD (t.predicate, "")
        let pfx ← match nsToPfx[ns]? with
          | some pfx => pure pfx
          | none =>
            let mut pfx := s!"ns{nextNs}"
            nextNs := nextNs + 1
            while usedPrefixes.contains pfx do
              pfx := s!"ns{nextNs}"
              nextNs := nextNs + 1
            nsToPfx := nsToPfx.insert ns pfx
            usedPrefixes := usedPrefixes.insert pfx
            pfxList := pfxList.push (pfx, ns)
            pure pfx
        let id := predicateTags.size
        predicateIds := predicateIds.insert t.predicate id
        predicateTags := predicateTags.push s!"{pfx}:{loc}"
        pure id
    let key := subjectKey t.subject
    match subjectIds[key]? with
    | some id => groups := groups.modify id (·.push (predicateId, t.object))
    | none =>
      subjectIds := subjectIds.insert key groups.size
      subjectTags := subjectTags.push (xmlSubjectTag t.subject)
      groups := groups.push #[(predicateId, t.object)]
  let mut lines : Array String := #["<?xml version=\"1.0\" encoding=\"UTF-8\"?>"]
  let xmlnsAttrs := pfxList.toList.map fun (pfx, ns) =>
    s!"    xmlns:{pfx}=\"{xmlEscapeAttr ns}\""
  lines := lines.push ("<rdf:RDF\n" ++ "\n".intercalate xmlnsAttrs ++ ">")
  for (openTag, triples) in subjectTags.zip groups do
    lines := lines.push openTag
    for (predicateId, object) in triples do
      let tag := predicateTags[predicateId]!
      let elemLine := match object with
        | .iri u =>
          s!"    <{tag} rdf:resource=\"{xmlEscapeAttr u}\"/>"
        | .bnode id =>
          s!"    <{tag} rdf:nodeID=\"{sanitizeBNodeId id}\"/>"
        | .literal lex dt lang? =>
          if dt == rdfPlainLiteral then
            let (txt, ltag) := splitPlainLiteral lex
            if ltag.isEmpty then
              s!"    <{tag}>{xmlEscapeText txt}</{tag}>"
            else
              s!"    <{tag} xml:lang=\"{xmlEscapeAttr ltag}\">{xmlEscapeText txt}</{tag}>"
          else
            match lang? with
            | some l =>
              if l.isEmpty then s!"    <{tag}>{xmlEscapeText lex}</{tag}>"
              else s!"    <{tag} xml:lang=\"{xmlEscapeAttr l}\">{xmlEscapeText lex}</{tag}>"
            | none =>
              if dt == xsdString then
                s!"    <{tag}>{xmlEscapeText lex}</{tag}>"
              else
                s!"    <{tag} rdf:datatype=\"{xmlEscapeAttr dt}\">{xmlEscapeText lex}</{tag}>"
      lines := lines.push elemLine
    lines := lines.push "  </rdf:Description>"
  lines := lines.push "</rdf:RDF>"
  return "\n".intercalate lines.toList ++ "\n"

end Sabrina.OWL2.RDF.Serialize
