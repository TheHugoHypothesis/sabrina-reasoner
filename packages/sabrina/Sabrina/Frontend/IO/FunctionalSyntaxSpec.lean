import Sabrina.Semantics.OWL2.Syntax
import Sabrina.Semantics.Rules.SWRL
import Sabrina.Frontend.IO.FunctionalSyntax

/-! # Independent Specification of W3C OWL 2 Functional-Style Syntax

This module defines two independent relations over OWL 2 Functional-Style Syntax texts:

1. **`Denotes docId (s : String) (doc : ParsedDocument) : Prop`** — directly from the W3C
   Recommendation *OWL 2 Web Ontology Language Structural Specification and
   Functional-Style Syntax (Second Edition)*, 11 December 2012
   (<https://www.w3.org/TR/owl2-syntax/>).
2. **`Reads docId (s : String) (doc : ParsedDocument) : Prop`** (§7) — the same grammar
   plus **only** four separate, named, documented practical extensions (`E1`–`E4`) needed
   for real-world `.ofn` corpora:
   - **E1** (`PrefixDeclsR`): `Prefix(...)` may repeat a standard (`owl:`, `rdf:`,
     `rdfs:`, `xsd:`) or already declared prefix with the **same** IRI; a different IRI
     is rejected.
   - **E2** (`IsE2LocalChar`, `MatchItemR`, `IRIR`): local names may be empty (`pfx:`)
     or contain any XML character except white space, the delimiters `= ( ) < > @ ^`,
     the quote `"`, and `#` (blank node labels `_:lid` likewise, still nonempty).
   - **E3** (`BalancedR`, `AnnotationR`, `AnnotationsR`): the body of `Annotation(...)`
     may be any balanced sequence of valid terminals (it is discarded).
   - **E4** (`BodyItemR`, `BodyItemP`, `DocumentR`): `Import(...)` and `Annotation(...)`
     may also stand between axioms inside `Ontology(...)`.

It imports `Sabrina.Frontend.IO.FunctionalSyntax` **solely** for the target AST data
types (`ParsedDocument`, `PrefixMap`, `EntityKind`, `EntityDecl`, `AnnotationSubject`,
`AnnotationValue`, `AnnotationAxiom`); it never calls or copies any parser function.

## What is NOT in the W3C 2012 text (stated separately in §2 and §4 below)

1. **`DLSafeRule` (SWRL) syntax**: `DLSafeRule`, `Body`, `Head`, `Variable`, and the
   seven SWRL atom keywords (`ClassAtom`, `DataRangeAtom`, `ObjectPropertyAtom`,
   `DataPropertyAtom`, `SameIndividualAtom`, `DifferentIndividualsAtom`, `BuiltInAtom`)
   are SABRINA's functional-syntax encoding of DL-safe SWRL rules.
2. **N-ary expressions folded into binary AST nodes**: `ObjectIntersectionOf`,
   `ObjectUnionOf`, `DataIntersectionOf`, and `DataUnionOf` (arity ≥ 2 in W3C §13.2) are
   folded right-associatively into SABRINA's binary `ClassExpr` / `DataRange` constructors
   (`[a, b, c]` ↦ `a ⊓ (b ⊓ c)`).
3. **Plain literals without language tag**: W3C §5.7 specifies `"x"` as shorthand for
   `"x@"^^rdf:PlainLiteral`. As a documented AST convention, both `Denotes` and `Reads`
   represent `"x"` as `⟨"x", xsd:string⟩` (`xsdStringDatatype`). This is semantically
   identical under SABRINA's datatype map, proved by
   `decodeLiteral_plainLiteral_eq_xsdString` in `Proofs/Frontend/IO/FunctionalSyntaxSpec`.
4. **Annotations**: `ontologyAnnotations` and `axiomAnnotations` are discarded, because
   `ParsedDocument` retains only the four §10.2 `AnnotationAxiom` forms
   (`AnnotationAssertion`, `SubAnnotationPropertyOf`, `AnnotationPropertyDomain`,
   `AnnotationPropertyRange`).
5. **`ParsedDocument` metadata**: `ParsedDocument.prefixes` stores the declared prefixes
   in reverse declaration order prepended to the four Table 2 standard prefixes (`owl`,
   `rdf`, `rdfs`, `xsd`), and `ParsedDocument.unmappedTriples` is `0`.
6. **Unary `DataSomeValuesFrom` / `DataAllValuesFrom` (AST limit)**: W3C §13.2 permits
   n ≥ 1 `DataPropertyExpression`s for n-ary data-range extensions, whereas OWL 2 DL only
   has unary data ranges and `Sabrina.OWL2.ClassExpr` represents unary `dataSome`/`dataAll`
   only. N-ary `DataSomeValuesFrom`/`DataAllValuesFrom` are therefore omitted.

## Simplifications of external standards cited by W3C §2.3–§2.4

- **RFC 3987 `fullIRI`**: checked for absolute `scheme ":"` prefix and legal RFC 3987 /
  XML `Char` characters (disallowing U+00..U+20 and `< > " { } | \ ^ \``); full RFC 3986
  authority/IPv6/percent-encoding sub-grammar is not re-formalized here.
- **SPARQL `[SPARQL]` (2008)**: `PN_CHARS_BASE`, `PN_CHARS_U`, `PN_CHARS`, `PN_PREFIX`,
  `PNAME_NS`, `PN_LOCAL`, `PNAME_LN`, and `BLANK_NODE_LABEL` are formalized directly from
  the normative 2008 SPARQL grammar cited by W3C OWL 2 §16.1 (without SPARQL 1.1
  `PN_LOCAL_ESC`).
- **BCP 47 `langtag`**: formalized directly from RFC 5646 §2.1 ABNF (`language`, optional
  `script`, `region`, `variant`s, `extension`s, `privateuse`). -/

namespace Sabrina.OWL2.FunctionalSyntaxSpec

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
  (PrefixMap EntityKind EntityDecl AnnotationSubject AnnotationValue AnnotationAxiom
   ParsedDocument)

/-! ### 1. Character Classes and Lexical Rules (W3C §§2.2–2.4, §13.1) -/

/-- W3C §2.2: "whitespace is a nonempty sequence of space (U+20), horizontal tab (U+9),
    line feed (U+A), or carriage return (U+D) characters". -/
def IsWS (c : Char) : Prop :=
  c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

/-- W3C §2.2: "The following characters are called delimiters:
    `=` (U+3D), `(` (U+28), `)` (U+29), `<` (U+3C), `>` (U+3E), `@` (U+40), `^` (U+5E)". -/
def IsDelimiter (c : Char) : Prop :=
  c = '=' ∨ c = '(' ∨ c = ')' ∨ c = '<' ∨ c = '>' ∨ c = '@' ∨ c = '^'

/-- W3C §2.3: "Each character MUST match the Char production from XML [XML]."
    XML 1.0 Fifth Edition §2.2:
    `#x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`. -/
def IsXMLChar (c : Char) : Prop :=
  let n := c.toNat
  n = 0x9 ∨ n = 0xA ∨ n = 0xD ∨
  (0x20 ≤ n ∧ n ≤ 0xD7FF) ∨
  (0xE000 ≤ n ∧ n ≤ 0xFFFD) ∨
  (0x10000 ≤ n ∧ n ≤ 0x10FFFF)

/-- ASCII letter `[A-Za-z]`. -/
def IsAsciiAlpha (c : Char) : Prop :=
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z')

/-- W3C §2.3: "digits between 0 and 9". -/
def IsAsciiDigit (c : Char) : Prop :=
  '0' ≤ c ∧ c ≤ '9'

/-- ASCII alphanumeric `[A-Za-z0-9]`. -/
def IsAsciiAlphanum (c : Char) : Prop :=
  IsAsciiAlpha c ∨ IsAsciiDigit c

/-- W3C §2.3: `nonNegativeInteger := a nonempty finite sequence of digits between 0 and 9`.
    Relates a nonempty list of ASCII digits to its base-10 natural number value. -/
def DigitsVal : List Char → Nat → Prop
  | [], _ => False
  | [c], n => IsAsciiDigit c ∧ n = c.toNat - '0'.toNat
  | c :: d :: rest, n =>
      IsAsciiDigit c ∧
      ∃ m, DigitsVal (d :: rest) m ∧
        n = (c.toNat - '0'.toNat) * 10 ^ (d :: rest).length + m

/-- W3C §2.3:
    `quotedString := a finite sequence of characters in which " (U+22) and \ (U+5C)
     occur only in pairs of the form \" (U+5C, U+22) and \\ (U+5C, U+5C), enclosed in
     a pair of " (U+22) characters`.
    Relates the raw characters between the enclosing quotes to the unescaped string value. -/
inductive QuotedStringBody : List Char → List Char → Prop where
  | nil : QuotedStringBody [] []
  | plain {c raw val} :
      IsXMLChar c → c ≠ '"' → c ≠ '\\' →
      QuotedStringBody raw val →
      QuotedStringBody (c :: raw) (c :: val)
  | escQuote {raw val} :
      QuotedStringBody raw val →
      QuotedStringBody ('\\' :: '"' :: raw) ('"' :: val)
  | escBackslash {raw val} :
      QuotedStringBody raw val →
      QuotedStringBody ('\\' :: '\\' :: raw) ('\\' :: val)

/-! #### 1.1 BCP 47 `langtag` (W3C §2.3) -/

/-- Subtag of `lo` to `hi` characters all satisfying `P`. -/
def Subtag (P : Char → Prop) (lo hi : Nat) (cs : List Char) : Prop :=
  lo ≤ cs.length ∧ cs.length ≤ hi ∧ ∀ c ∈ cs, P c

/-- Join nonempty subtags with `'-'`. -/
def JoinHyphen : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: rest => s ++ '-' :: JoinHyphen rest

/-- RFC 5646 §2.1 `extlang = 3ALPHA *2("-" 3ALPHA)`. -/
def IsBCP47Extlang (parts : List (List Char)) : Prop :=
  1 ≤ parts.length ∧ parts.length ≤ 3 ∧ ∀ s ∈ parts, Subtag IsAsciiAlpha 3 3 s

/-- RFC 5646 §2.1 `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA`. -/
def IsBCP47Language (parts : List (List Char)) : Prop :=
  (∃ primary ext, parts = primary :: ext ∧ Subtag IsAsciiAlpha 2 3 primary ∧
    (ext = [] ∨ IsBCP47Extlang ext)) ∨
  (∃ primary, parts = [primary] ∧ Subtag IsAsciiAlpha 4 8 primary)

/-- RFC 5646 §2.1 `script = 4ALPHA`. -/
def IsBCP47Script (s : List Char) : Prop := Subtag IsAsciiAlpha 4 4 s

/-- RFC 5646 §2.1 `region = 2ALPHA / 3DIGIT`. -/
def IsBCP47Region (s : List Char) : Prop :=
  Subtag IsAsciiAlpha 2 2 s ∨ Subtag IsAsciiDigit 3 3 s

/-- RFC 5646 §2.1 `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def IsBCP47Variant (s : List Char) : Prop :=
  Subtag IsAsciiAlphanum 5 8 s ∨
  (∃ d a b c, s = [d, a, b, c] ∧ IsAsciiDigit d ∧
    IsAsciiAlphanum a ∧ IsAsciiAlphanum b ∧ IsAsciiAlphanum c)

/-- RFC 5646 §2.1 `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A`
    (alphanumeric other than `'x'` / `'X'`). -/
def IsBCP47Singleton (s : List Char) : Prop :=
  ∃ c, s = [c] ∧ IsAsciiAlphanum c ∧ c ≠ 'x' ∧ c ≠ 'X'

/-- RFC 5646 §2.1 `extension = singleton 1*("-" (2*8alphanum))`. -/
def IsBCP47Extension (parts : List (List Char)) : Prop :=
  ∃ sig rest, parts = sig :: rest ∧ IsBCP47Singleton sig ∧
    rest ≠ [] ∧ ∀ s ∈ rest, Subtag IsAsciiAlphanum 2 8 s

/-- RFC 5646 §2.1 `privateuse = "x" 1*("-" (1*8alphanum))` (case-insensitive `'x'`). -/
def IsBCP47PrivateUse (parts : List (List Char)) : Prop :=
  ∃ x rest, parts = x :: rest ∧ (x = ['x'] ∨ x = ['X']) ∧
    rest ≠ [] ∧ ∀ s ∈ rest, Subtag IsAsciiAlphanum 1 8 s

/-- W3C §2.3:
    `languageTag := @ (U+40) followed a nonempty sequence of characters matching the
     langtag production from [BCP 47]`.
    `IsBCP47LangTag tag` holds iff `tag` matches RFC 5646 §2.1 `langtag`. -/
def IsBCP47LangTag (tag : List Char) : Prop :=
  ∃ (lang script region variants : List (List Char))
    (exts : List (List (List Char))) (priv : List (List Char)),
    IsBCP47Language lang ∧
    (script = [] ∨ ∃ s, script = [s] ∧ IsBCP47Script s) ∧
    (region = [] ∨ ∃ r, region = [r] ∧ IsBCP47Region r) ∧
    (∀ v ∈ variants, IsBCP47Variant v) ∧
    (∀ e ∈ exts, IsBCP47Extension e) ∧
    (priv = [] ∨ IsBCP47PrivateUse priv) ∧
    tag = JoinHyphen (lang ++ script ++ region ++ variants ++ exts.flatten ++ priv)

/-- ASCII lowercase conversion for case-insensitive BCP 47 grandfathered matching. -/
def toAsciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- RFC 5646 §2.1 `grandfathered = irregular / regular` tags (ASCII lowercase). -/
def bcp47Grandfathered : List String :=
  [ "en-gb-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon",
    "i-lux", "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu",
    "sgn-be-fr", "sgn-be-nl", "sgn-ch-de",
    "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka",
    "zh-min", "zh-min-nan", "zh-xiang" ]

/-- RFC 5646 §2.1 `grandfathered` production (case-insensitive per RFC 5234). -/
def IsBCP47Grandfathered (tag : List Char) : Prop :=
  ∃ g ∈ bcp47Grandfathered, tag.map toAsciiLowerChar = g.toList

/-- **Extension E5** (`IsBCP47LanguageTag`): RFC 5646 §2.1 full `Language-Tag`
    production (`langtag / privateuse / grandfathered`), extending W3C §2.3's
    narrower `langtag` production to allow standalone private-use tags (such as
    `@x-all`) and grandfathered tags (such as `@i-klingon`, `@en-GB-oed`). -/
def IsBCP47LanguageTag (tag : List Char) : Prop :=
  IsBCP47LangTag tag ∨
  (∃ priv, IsBCP47PrivateUse priv ∧ tag = JoinHyphen priv) ∨
  IsBCP47Grandfathered tag

/-! #### 1.2 RFC 3987 Absolute IRIs (W3C §2.4) -/

/-- Character permitted in an RFC 3987 scheme after the initial letter:
    `ALPHA / DIGIT / "+" / "-" / "."`. -/
def IsSchemeContChar (c : Char) : Prop :=
  IsAsciiAlphanum c ∨ c = '+' ∨ c = '-' ∨ c = '.'

/-- Character permitted inside `<fullIRI>` per RFC 3987 §2.2 / XML `Char`:
    above U+20, XML `Char`, and none of `< > " { } | \ ^ \``. -/
def IsIRIChar (c : Char) : Prop :=
  IsXMLChar c ∧ 0x20 < c.toNat ∧
  c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '{' ∧ c ≠ '}' ∧
  c ≠ '|' ∧ c ≠ '\\' ∧ c ≠ '^' ∧ c ≠ '`'

/-- W3C §2.4: "Each IRI MUST be absolute (i.e., not relative)."
    `fullIRI := an IRI as defined in [RFC3987], enclosed in a pair of < (U+3C) and > (U+3E)
     characters`.
    Checks RFC 3987 absolute `scheme ":"` prefix and legal IRI characters. -/
def IsAbsoluteIRI (cs : List Char) : Prop :=
  ∃ c0 sRest tail,
    cs = c0 :: sRest ++ ':' :: tail ∧
    IsAsciiAlpha c0 ∧
    (∀ c ∈ sRest, IsSchemeContChar c) ∧
    (∀ c ∈ tail, IsIRIChar c)

/-! #### 1.3 SPARQL Prefixed Names and Blank Node Labels (W3C §§2.3–2.4, `[SPARQL]` 2008) -/

/-- SPARQL (2008) `[95] PN_CHARS_BASE`. -/
def IsPNCharsBase (c : Char) : Prop :=
  let n := c.toNat
  IsAsciiAlpha c ∨
  (0x00C0 ≤ n ∧ n ≤ 0x00D6) ∨
  (0x00D8 ≤ n ∧ n ≤ 0x00F6) ∨
  (0x00F8 ≤ n ∧ n ≤ 0x02FF) ∨
  (0x0370 ≤ n ∧ n ≤ 0x037D) ∨
  (0x037F ≤ n ∧ n ≤ 0x1FFF) ∨
  (0x200C ≤ n ∧ n ≤ 0x200D) ∨
  (0x2070 ≤ n ∧ n ≤ 0x218F) ∨
  (0x2C00 ≤ n ∧ n ≤ 0x2FEF) ∨
  (0x3001 ≤ n ∧ n ≤ 0xD7FF) ∨
  (0xF900 ≤ n ∧ n ≤ 0xFDCF) ∨
  (0xFDF0 ≤ n ∧ n ≤ 0xFFFD) ∨
  (0x10000 ≤ n ∧ n ≤ 0xEFFFF)

/-- SPARQL (2008) `[96] PN_CHARS_U ::= PN_CHARS_BASE | '_'`. -/
def IsPNCharsU (c : Char) : Prop :=
  IsPNCharsBase c ∨ c = '_'

/-- SPARQL (2008) `[98] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 |
    [#x0300-#x036F] | [#x203F-#x2040]`. -/
def IsPNChars (c : Char) : Prop :=
  let n := c.toNat
  IsPNCharsU c ∨ c = '-' ∨ IsAsciiDigit c ∨
  n = 0x00B7 ∨ (0x0300 ≤ n ∧ n ≤ 0x036F) ∨ (0x203F ≤ n ∧ n ≤ 0x2040)

/-- SPARQL (2008) `[99] PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS | '.')* PN_CHARS)?`. -/
def IsPNPrefix (cs : List Char) : Prop :=
  ∃ c0 rest, cs = c0 :: rest ∧ IsPNCharsBase c0 ∧
    (rest = [] ∨ ∃ mid last, rest = mid ++ [last] ∧
      (∀ c ∈ mid, IsPNChars c ∨ c = '.') ∧ IsPNChars last)

/-- SPARQL (2008) `[100] PN_LOCAL ::= (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?`. -/
def IsPNLocal (cs : List Char) : Prop :=
  ∃ c0 rest, cs = c0 :: rest ∧ (IsPNCharsU c0 ∨ IsAsciiDigit c0) ∧
    (rest = [] ∨ ∃ mid last, rest = mid ++ [last] ∧
      (∀ c ∈ mid, IsPNChars c ∨ c = '.') ∧ IsPNChars last)

/-! #### 1.4 Terminal Symbols and W3C §2.2 Greedy Lexer -/

/-- All single-quoted keywords in W3C OWL 2 §13.1–§13.2. -/
def owl2Keywords : List String :=
  [ "Prefix", "Ontology", "Import",
    "Declaration", "Class", "Datatype", "ObjectProperty", "DataProperty",
    "AnnotationProperty", "NamedIndividual",
    "Annotation", "AnnotationAssertion", "SubAnnotationPropertyOf",
    "AnnotationPropertyDomain", "AnnotationPropertyRange",
    "ObjectInverseOf",
    "DataIntersectionOf", "DataUnionOf", "DataComplementOf", "DataOneOf",
    "DatatypeRestriction",
    "ObjectIntersectionOf", "ObjectUnionOf", "ObjectComplementOf", "ObjectOneOf",
    "ObjectSomeValuesFrom", "ObjectAllValuesFrom", "ObjectHasValue", "ObjectHasSelf",
    "ObjectMinCardinality", "ObjectMaxCardinality", "ObjectExactCardinality",
    "DataSomeValuesFrom", "DataAllValuesFrom", "DataHasValue",
    "DataMinCardinality", "DataMaxCardinality", "DataExactCardinality",
    "SubClassOf", "EquivalentClasses", "DisjointClasses", "DisjointUnion",
    "SubObjectPropertyOf", "ObjectPropertyChain",
    "EquivalentObjectProperties", "DisjointObjectProperties", "InverseObjectProperties",
    "ObjectPropertyDomain", "ObjectPropertyRange",
    "FunctionalObjectProperty", "InverseFunctionalObjectProperty",
    "ReflexiveObjectProperty", "IrreflexiveObjectProperty",
    "SymmetricObjectProperty", "AsymmetricObjectProperty", "TransitiveObjectProperty",
    "SubDataPropertyOf", "EquivalentDataProperties", "DisjointDataProperties",
    "DataPropertyDomain", "DataPropertyRange", "FunctionalDataProperty",
    "DatatypeDefinition", "HasKey",
    "SameIndividual", "DifferentIndividuals", "ClassAssertion",
    "ObjectPropertyAssertion", "NegativeObjectPropertyAssertion",
    "DataPropertyAssertion", "NegativeDataPropertyAssertion" ]

/-- Non-W3C extension keywords for DL-Safe SWRL rules (see §6). -/
def swrlKeywords : List String :=
  [ "DLSafeRule", "Body", "Head", "Variable",
    "ClassAtom", "DataRangeAtom", "ObjectPropertyAtom", "DataPropertyAtom",
    "SameIndividualAtom", "DifferentIndividualsAtom", "BuiltInAtom" ]

/-- Combined keyword set (every keyword consists strictly of ASCII letters). -/
def allKeywords : List String := owl2Keywords ++ swrlKeywords

/-- Regular (non-whitespace, non-comment) terminal symbols of W3C OWL 2 §13.1–§13.2
    plus SABRINA's SWRL rule keywords. -/
inductive Terminal where
  | lparen
  | rparen
  | eq
  | caret2
  | keyword (k : String)
  | nat (n : Nat)
  | fullIRI (iri : IRI)
  | prefixName (pfx : String)
  | abbrevIRI (pfx loc : String)
  | nodeID (lid : String)
  | quotedStr (val : String)
  | langTag (tag : String)
  deriving DecidableEq, Repr

/-- Every lexical terminal symbol including the two W3C §2.2 special terminals
    (`whitespace` and `comment`). -/
inductive LexItem where
  | ws
  | comment
  | tok (t : Terminal)
  deriving DecidableEq, Repr

/-- Exact character-level specification of each terminal symbol from W3C §§2.2–2.4 & §13.1.
    Every terminal matches a nonempty sequence of XML characters, and distinct `LexItem`s
    never match the same character sequence ("there are no ties", §2.2 Step 3). -/
def MatchItem : LexItem → List Char → Prop
  | .ws, w => w ≠ [] ∧ ∀ c ∈ w, IsWS c
  | .comment, w =>
      ∃ body, w = '#' :: body ∧ ∀ c ∈ body, IsXMLChar c ∧ c ≠ '\n' ∧ c ≠ '\r'
  | .tok .lparen, w => w = ['(']
  | .tok .rparen, w => w = [')']
  | .tok .eq, w => w = ['=']
  | .tok .caret2, w => w = ['^', '^']
  | .tok (.keyword k), w => k ∈ allKeywords ∧ w = k.toList
  | .tok (.nat n), w => DigitsVal w n
  | .tok (.fullIRI iri), w =>
      w = '<' :: iri.toList ++ ['>'] ∧ IsAbsoluteIRI iri.toList
  | .tok (.prefixName pfx), w =>
      w = pfx.toList ++ [':'] ∧ (pfx = "" ∨ IsPNPrefix pfx.toList)
  | .tok (.abbrevIRI pfx loc), w =>
      w = pfx.toList ++ ':' :: loc.toList ∧
      (pfx = "" ∨ IsPNPrefix pfx.toList) ∧ IsPNLocal loc.toList
  | .tok (.nodeID lid), w =>
      w = '_' :: ':' :: lid.toList ∧ IsPNLocal lid.toList
  | .tok (.quotedStr val), w =>
      ∃ raw, w = '"' :: raw ++ ['"'] ∧ QuotedStringBody raw val.toList
  | .tok (.langTag tag), w =>
      w = '@' :: tag.toList ∧ IsBCP47LangTag tag.toList

/-- W3C §2.2 Step 3: "Matches are greedy — that is, if several regular expressions match
    a portion of the input, a regular expression with the longest match wins." -/
def GreedyMatch (cs : List Char) (item : LexItem) (w rest : List Char) : Prop :=
  cs = w ++ rest ∧
  MatchItem item w ∧
  ∀ item' w' rest', cs = w' ++ rest' → MatchItem item' w' → w'.length ≤ w.length

/-- Whether a matched lexeme ends with a W3C §2.2 delimiter character. -/
def EndsWithDelimiter (w : List Char) : Prop :=
  ∃ c, w.getLast? = some c ∧ IsDelimiter c

/-- Whether the remaining input starts with a W3C §2.2 delimiter character. -/
def StartsWithDelimiter (cs : List Char) : Prop :=
  ∃ c, cs.head? = some c ∧ IsDelimiter c

/-- W3C §2.2 Steps 1–7: transforming an input character sequence into a sequence of
    regular terminal symbols.
    - Step 3–4: greedily match the longest terminal; discard `whitespace` and `comment`,
      emit regular terminals.
    - Step 6: "If the terminal symbol matched in step 3 does not end with a delimiter
      character and `p` points to a character that is not a delimiter, then the regular
      expressions for whitespace and comment are matched to the characters in the input
      starting from `p`. If there is no match, the input SHOULD be rejected; otherwise,
      `p` is moved to the first character after the match (and thus the match is
      discarded)." -/
inductive Tokenizes : List Char → List Terminal → Prop where
  | nil : Tokenizes [] []
  | skipWS {cs w rest ts} :
      GreedyMatch cs .ws w rest →
      Tokenizes rest ts →
      Tokenizes cs ts
  | skipComment {cs w rest ts} :
      GreedyMatch cs .comment w rest →
      Tokenizes rest ts →
      Tokenizes cs ts
  | emitNoSep {cs t w rest ts} :
      GreedyMatch cs (.tok t) w rest →
      (EndsWithDelimiter w ∨ rest = [] ∨ StartsWithDelimiter rest) →
      Tokenizes rest ts →
      Tokenizes cs (t :: ts)
  | emitWithSep {cs t w rest sep wSep rest' ts} :
      GreedyMatch cs (.tok t) w rest →
      ¬ EndsWithDelimiter w →
      rest ≠ [] →
      ¬ StartsWithDelimiter rest →
      (sep = .ws ∨ sep = .comment) →
      GreedyMatch rest sep wSep rest' →
      Tokenizes rest' ts →
      Tokenizes cs (t :: ts)

/-! ### 2. Non-W3C AST Representations & Conventions (Separated Explicitly)

Everything in this section captures how SABRINA's `ParsedDocument` / `ClassExpr` /
`DataRange` / `SWRL.SWRLRule` ASTs represent constructs not fixed by the W3C 2012 text. -/

/-- W3C §2.4 Table 2: "Declarations of the Standard Prefix Names".
    SABRINA convention: `ParsedDocument.prefixes` starts with this list and prepends
    each declared `(pfx, iri)` in document order (so later declarations appear first). -/
def standardPrefixes : PrefixMap :=
  [ ("owl", "http://www.w3.org/2002/07/owl#"),
    ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#") ]

/-- Table 2 standard prefix names that MUST NOT be declared by `Prefix(...)` (§3.7). -/
def IsStandardPrefixName (pfx : String) : Prop :=
  pfx = "rdf" ∨ pfx = "rdfs" ∨ pfx = "xsd" ∨ pfx = "owl"

/-- Non-W3C AST convention: n-ary `DataIntersectionOf(d1 d2 ... dn)` (n ≥ 2) folds
    right-associatively into binary `DataRange.intersection`. -/
def foldDataIntersection (d1 d2 : DataRange) : List DataRange → DataRange
  | [] => .intersection d1 d2
  | d3 :: rest => .intersection d1 (foldDataIntersection d2 d3 rest)

/-- Non-W3C AST convention: n-ary `DataUnionOf(d1 d2 ... dn)` (n ≥ 2) folds
    right-associatively into binary `DataRange.union`. -/
def foldDataUnion (d1 d2 : DataRange) : List DataRange → DataRange
  | [] => .union d1 d2
  | d3 :: rest => .union d1 (foldDataUnion d2 d3 rest)

/-- Non-W3C AST convention: n-ary `ObjectIntersectionOf(c1 c2 ... cn)` (n ≥ 2) folds
    right-associatively into binary `ClassExpr.intersection`. -/
def foldClassIntersection (c1 c2 : ClassExpr) : List ClassExpr → ClassExpr
  | [] => .intersection c1 c2
  | c3 :: rest => .intersection c1 (foldClassIntersection c2 c3 rest)

/-- Non-W3C AST convention: n-ary `ObjectUnionOf(c1 c2 ... cn)` (n ≥ 2) folds
    right-associatively into binary `ClassExpr.union`. -/
def foldClassUnion (c1 c2 : ClassExpr) : List ClassExpr → ClassExpr
  | [] => .union c1 c2
  | c3 :: rest => .union c1 (foldClassUnion c2 c3 rest)

/-- `rdf:PlainLiteral` IRI (W3C §4.3, §5.7). -/
def plainLiteralDatatype : IRI :=
  "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

/-- `xsd:string` IRI (W3C §4.3, §5.7). Used as the AST datatype of untagged plain
    literals `"x"` (justified by `decodeLiteral_plainLiteral_eq_xsdString`). -/
def xsdStringDatatype : IRI :=
  "http://www.w3.org/2001/XMLSchema#string"

/-! ### 3. Phrase-Structure Grammar: Atomic Terms, Annotations, Expressions (W3C §§3–10, §13)

The shared grammar productions below are parameterized by an IRI-parsing relation
`I : IRIRel` and an annotation-list relation `A : AnnotsRel`, so `Denotes` (strict W3C
`IRIP` + `AnnotationsP`) and `Reads` (extensions `IRIR` + `AnnotationsR`) share the
exact same phrase-structure rules without duplicating them. -/

/-- Parameter type for IRI-parsing relations (`IRIP` for `Denotes`, `IRIR` for `Reads`). -/
abbrev IRIRel := PrefixMap → List Terminal → List Terminal → IRI → Prop

/-- Parameter type for annotation-list relations (`AnnotationsP` vs `AnnotationsR`). -/
abbrev AnnotsRel := String → PrefixMap → List Terminal → List Terminal → Prop

/-- Generic zero-or-more sequence combinator over terminal streams, stopping only when
    the remaining stream satisfies `Stop` (which is disjoint from what `P` can consume). -/
inductive ManyP {α : Type} (P : List Terminal → List Terminal → α → Prop)
    (Stop : List Terminal → Prop) : List Terminal → List Terminal → List α → Prop where
  | nil {ts} : Stop ts → ManyP P Stop ts ts []
  | cons {ts ts1 rem x xs} :
      P ts ts1 x → ManyP P Stop ts1 rem xs → ManyP P Stop ts rem (x :: xs)

/-- W3C §2.4 & §3.7:
    `IRI := fullIRI | abbreviatedIRI`.
    - For `abbreviatedIRI` `pn:rp`: "If `pn:` is not one of the standard prefix names
      listed in Table 2, then the prefix declarations of the ontology document being
      parsed MUST contain a declaration for `pn:` associating it with a prefix IRI `PI`.
      The resulting full IRI is obtained by concatenating the string representation of
      `PI` with `rp`. The resulting IRI MUST be a valid IRI." -/
inductive IRIP (pm : PrefixMap) : List Terminal → List Terminal → IRI → Prop where
  | full {iri rem} : IRIP pm (.fullIRI iri :: rem) rem iri
  | abbrev {pfx loc base rem} :
      pm.lookup pfx = some base →
      IsAbsoluteIRI (base ++ loc).toList →
      IRIP pm (.abbrevIRI pfx loc :: rem) rem (base ++ loc)

/-- W3C §5.6 & §13.2:
    `Individual := NamedIndividual | AnonymousIndividual`
    `NamedIndividual := IRI`
    `AnonymousIndividual := nodeID`
    (Anonymous individuals are scoped to `docId` per W3C §5.6.2.) -/
inductive IndividualG (I : IRIRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → Individual → Prop where
  | named {ts rem iri} :
      I pm ts rem iri →
      IndividualG I docId pm ts rem (.named iri)
  | anon {lid rem} :
      IndividualG I docId pm (.nodeID lid :: rem) rem (.anonymous docId lid)

abbrev IndividualP := IndividualG IRIP

/-- W3C §5.7 & §13.2:
    `Literal := typedLiteral | stringLiteralNoLanguage | stringLiteralWithLanguage`
    `typedLiteral := lexicalForm '^^' Datatype`
    `stringLiteralNoLanguage := quotedString`
    `stringLiteralWithLanguage := quotedString languageTag`
    - "Literals of the form `\"abc@\"^^rdf:PlainLiteral` SHOULD be abbreviated in
      functional-style syntax ontology documents to `\"abc\"` whenever possible."
    - "Literals of the form `\"abc@langTag\"^^rdf:PlainLiteral` where `\"langTag\"` is
      not empty SHOULD be abbreviated in functional-style syntax documents to
      `\"abc\"@langTag` whenever possible."
    - **Documented AST convention**: untagged `"abc"` is represented as
      `⟨"abc", xsd:string⟩` (`xsdStringDatatype`), which denotes the exact same value
      as `⟨"abc@", rdf:PlainLiteral⟩` under `Datatypes.decodeLiteral`
      (`decodeLiteral_plainLiteral_eq_xsdString`). -/
inductive LiteralG (I : IRIRel) (pm : PrefixMap) :
    List Terminal → List Terminal → Literal → Prop where
  | typedLit {raw rest rem dt} :
      I pm rest rem dt →
      LiteralG I pm (.quotedStr raw :: .caret2 :: rest) rem ⟨raw, dt⟩
  | langLit {raw tag rem} :
      LiteralG I pm (.quotedStr raw :: .langTag tag :: rem) rem
        ⟨raw ++ "@" ++ tag, plainLiteralDatatype⟩
  | plainLit {raw rem} :
      rem.head? ≠ some .caret2 →
      (∀ tag, rem.head? ≠ some (.langTag tag)) →
      LiteralG I pm (.quotedStr raw :: rem) rem
        ⟨raw, xsdStringDatatype⟩

abbrev LiteralP := LiteralG IRIP

/-- W3C §6.1 & §13.2:
    `ObjectPropertyExpression := ObjectProperty | InverseObjectProperty`
    `InverseObjectProperty := 'ObjectInverseOf' '(' ObjectProperty ')'`
    `ObjectProperty := IRI`. -/
inductive ObjPropG (I : IRIRel) (pm : PrefixMap) :
    List Terminal → List Terminal → ObjectProperty → Prop where
  | named {ts rem r} :
      I pm ts rem r →
      ObjPropG I pm ts rem (.named r)
  | inverse {rest rem r} :
      I pm rest (.rparen :: rem) r →
      ObjPropG I pm (.keyword "ObjectInverseOf" :: .lparen :: rest) rem (.inverse r)

abbrev ObjPropP := ObjPropG IRIP

/-- W3C §10.2.1 & §13.1: `AnnotationSubject := IRI | AnonymousIndividual`. -/
inductive AnnotationSubjectG (I : IRIRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → AnnotationSubject → Prop where
  | iri {ts rem v} :
      I pm ts rem v →
      AnnotationSubjectG I docId pm ts rem (.iri v)
  | anon {lid rem} :
      AnnotationSubjectG I docId pm (.nodeID lid :: rem) rem (.anonymous docId lid)

abbrev AnnotationSubjectP := AnnotationSubjectG IRIP

/-- W3C §10.1 & §13.1: `AnnotationValue := AnonymousIndividual | IRI | Literal`. -/
inductive AnnotationValueG (I : IRIRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → AnnotationValue → Prop where
  | anon {lid rem} :
      AnnotationValueG I docId pm (.nodeID lid :: rem) rem (.anonymous docId lid)
  | iri {ts rem v} :
      I pm ts rem v →
      AnnotationValueG I docId pm ts rem (.iri v)
  | lit {ts rem l} :
      LiteralG I pm ts rem l →
      AnnotationValueG I docId pm ts rem (.literal l)

abbrev AnnotationValueP := AnnotationValueG IRIP

mutual
  /-- W3C §10.1 & §13.1:
      `Annotation := 'Annotation' '(' annotationAnnotations AnnotationProperty AnnotationValue ')'`
      `annotationAnnotations := { Annotation }`.
      Non-W3C AST convention: annotations are validated structurally and discarded
      (only §10.2 `AnnotationAxiom`s are stored in `ParsedDocument`). -/
  inductive AnnotationP (docId : String) (pm : PrefixMap) :
      List Terminal → List Terminal → Prop where
    | mk {rest ts1 ts2 rem prop val} :
        AnnotationsP docId pm rest ts1 →
        IRIP pm ts1 ts2 prop →
        AnnotationValueP docId pm ts2 (.rparen :: rem) val →
        AnnotationP docId pm (.keyword "Annotation" :: .lparen :: rest) rem

  /-- Zero or more W3C §10.1 `Annotation`s (`annotationAnnotations`, `axiomAnnotations`,
      `ontologyAnnotations`). -/
  inductive AnnotationsP (docId : String) (pm : PrefixMap) :
      List Terminal → List Terminal → Prop where
    | nil {ts} :
        ts.head? ≠ some (.keyword "Annotation") →
        AnnotationsP docId pm ts ts
    | cons {ts ts1 rem} :
        AnnotationP docId pm ts ts1 →
        AnnotationsP docId pm ts1 rem →
        AnnotationsP docId pm ts rem
end

/-- W3C §7.5 & §13.2:
    `constrainingFacet := IRI`, `restrictionValue := Literal`. -/
def FacetPairG (I : IRIRel) (pm : PrefixMap) (ts rem : List Terminal) (f : Facet) : Prop :=
  ∃ ts1, I pm ts ts1 f.name ∧ LiteralG I pm ts1 rem f.bound

abbrev FacetPairP := FacetPairG IRIP

mutual
  /-- W3C §7 & §13.2: `DataRange`:
      - `Datatype := IRI`
      - `DataIntersectionOf := 'DataIntersectionOf' '(' DataRange DataRange { DataRange } ')'`
      - `DataUnionOf := 'DataUnionOf' '(' DataRange DataRange { DataRange } ')'`
      - `DataComplementOf := 'DataComplementOf' '(' DataRange ')'`
      - `DataOneOf := 'DataOneOf' '(' Literal { Literal } ')'`
      - `DatatypeRestriction := 'DatatypeRestriction' '(' Datatype constrainingFacet
          restrictionValue { constrainingFacet restrictionValue } ')'`. -/
  inductive DataRangeG (I : IRIRel) (pm : PrefixMap) :
      List Terminal → List Terminal → DataRange → Prop where
    | datatype {ts rem dt} :
        I pm ts rem dt →
        DataRangeG I pm ts rem (.datatype dt)
    | intersection {rest ts1 ts2 rem d1 d2 ds} :
        DataRangeG I pm rest ts1 d1 →
        DataRangeG I pm ts1 ts2 d2 →
        DataRangesG I pm ts2 (.rparen :: rem) ds →
        DataRangeG I pm (.keyword "DataIntersectionOf" :: .lparen :: rest) rem
          (foldDataIntersection d1 d2 ds)
    | union {rest ts1 ts2 rem d1 d2 ds} :
        DataRangeG I pm rest ts1 d1 →
        DataRangeG I pm ts1 ts2 d2 →
        DataRangesG I pm ts2 (.rparen :: rem) ds →
        DataRangeG I pm (.keyword "DataUnionOf" :: .lparen :: rest) rem
          (foldDataUnion d1 d2 ds)
    | complement {rest rem d} :
        DataRangeG I pm rest (.rparen :: rem) d →
        DataRangeG I pm (.keyword "DataComplementOf" :: .lparen :: rest) rem (.complement d)
    | oneOf {rest ts1 rem l1 ls} :
        LiteralG I pm rest ts1 l1 →
        ManyP (LiteralG I pm) (fun ts => ts.head? = some .rparen) ts1 (.rparen :: rem) ls →
        DataRangeG I pm (.keyword "DataOneOf" :: .lparen :: rest) rem (.oneOf (l1 :: ls))
    | restriction {rest ts1 ts2 rem dt f1 fs} :
        I pm rest ts1 dt →
        FacetPairG I pm ts1 ts2 f1 →
        ManyP (FacetPairG I pm) (fun ts => ts.head? = some .rparen) ts2 (.rparen :: rem) fs →
        DataRangeG I pm (.keyword "DatatypeRestriction" :: .lparen :: rest) rem
          (.restriction dt (f1 :: fs))

  /-- Zero or more `DataRange`s ending at `')'`. -/
  inductive DataRangesG (I : IRIRel) (pm : PrefixMap) :
      List Terminal → List Terminal → List DataRange → Prop where
    | nil {ts} : ts.head? = some .rparen → DataRangesG I pm ts ts []
    | cons {ts ts1 rem d ds} :
        DataRangeG I pm ts ts1 d →
        DataRangesG I pm ts1 rem ds →
        DataRangesG I pm ts rem (d :: ds)
end

abbrev DataRangeP := DataRangeG IRIP
abbrev DataRangesP := DataRangesG IRIP

mutual
  /-- W3C §8 & §13.2: `ClassExpression`:
      - `Class := IRI`
      - `ObjectIntersectionOf := 'ObjectIntersectionOf' '(' CE CE { CE } ')'`
      - `ObjectUnionOf := 'ObjectUnionOf' '(' CE CE { CE } ')'`
      - `ObjectComplementOf := 'ObjectComplementOf' '(' CE ')'`
      - `ObjectOneOf := 'ObjectOneOf' '(' Individual { Individual } ')'`
      - `ObjectSomeValuesFrom`, `ObjectAllValuesFrom`, `ObjectHasValue`, `ObjectHasSelf`
      - `ObjectMinCardinality`, `ObjectMaxCardinality`, `ObjectExactCardinality`
        (§8.3: "If `CE` is missing, it is taken to be `owl:Thing`.")
      - `DataSomeValuesFrom`, `DataAllValuesFrom` (unary `DataPropertyExpression`; see header)
      - `DataHasValue`
      - `DataMinCardinality`, `DataMaxCardinality`, `DataExactCardinality`
        (§8.5: "If `DR` is not present, it is taken to be `rdfs:Literal`.") -/
  inductive ClassExprG (I : IRIRel) (docId : String) (pm : PrefixMap) :
      List Terminal → List Terminal → ClassExpr → Prop where
    | named {ts rem c} :
        I pm ts rem c →
        ClassExprG I docId pm ts rem (.named c)
    | intersection {rest ts1 ts2 rem c1 c2 cs} :
        ClassExprG I docId pm rest ts1 c1 →
        ClassExprG I docId pm ts1 ts2 c2 →
        ClassExprsG I docId pm ts2 (.rparen :: rem) cs →
        ClassExprG I docId pm (.keyword "ObjectIntersectionOf" :: .lparen :: rest) rem
          (foldClassIntersection c1 c2 cs)
    | union {rest ts1 ts2 rem c1 c2 cs} :
        ClassExprG I docId pm rest ts1 c1 →
        ClassExprG I docId pm ts1 ts2 c2 →
        ClassExprsG I docId pm ts2 (.rparen :: rem) cs →
        ClassExprG I docId pm (.keyword "ObjectUnionOf" :: .lparen :: rest) rem
          (foldClassUnion c1 c2 cs)
    | complement {rest rem c} :
        ClassExprG I docId pm rest (.rparen :: rem) c →
        ClassExprG I docId pm (.keyword "ObjectComplementOf" :: .lparen :: rest) rem
          (.complement c)
    | oneOf {rest ts1 rem a1 inds} :
        IndividualG I docId pm rest ts1 a1 →
        ManyP (IndividualG I docId pm) (fun ts => ts.head? = some .rparen)
          ts1 (.rparen :: rem) inds →
        ClassExprG I docId pm (.keyword "ObjectOneOf" :: .lparen :: rest) rem
          (.oneOf (a1 :: inds))
    | objectSome {rest ts1 rem r c} :
        ObjPropG I pm rest ts1 r →
        ClassExprG I docId pm ts1 (.rparen :: rem) c →
        ClassExprG I docId pm (.keyword "ObjectSomeValuesFrom" :: .lparen :: rest) rem
          (.objectSome r c)
    | objectAll {rest ts1 rem r c} :
        ObjPropG I pm rest ts1 r →
        ClassExprG I docId pm ts1 (.rparen :: rem) c →
        ClassExprG I docId pm (.keyword "ObjectAllValuesFrom" :: .lparen :: rest) rem
          (.objectAll r c)
    | objectValue {rest ts1 rem r a} :
        ObjPropG I pm rest ts1 r →
        IndividualG I docId pm ts1 (.rparen :: rem) a →
        ClassExprG I docId pm (.keyword "ObjectHasValue" :: .lparen :: rest) rem
          (.objectValue r a)
    | objectSelf {rest rem r} :
        ObjPropG I pm rest (.rparen :: rem) r →
        ClassExprG I docId pm (.keyword "ObjectHasSelf" :: .lparen :: rest) rem
          (.objectSelf r)
    | objectMinUnqual {n rest rem r} :
        ObjPropG I pm rest (.rparen :: rem) r →
        ClassExprG I docId pm (.keyword "ObjectMinCardinality" :: .lparen :: .nat n :: rest) rem
          (.objectMin n r (.named thing))
    | objectMinQual {n rest ts1 rem r c} :
        ObjPropG I pm rest ts1 r →
        ClassExprG I docId pm ts1 (.rparen :: rem) c →
        ClassExprG I docId pm (.keyword "ObjectMinCardinality" :: .lparen :: .nat n :: rest) rem
          (.objectMin n r c)
    | objectMaxUnqual {n rest rem r} :
        ObjPropG I pm rest (.rparen :: rem) r →
        ClassExprG I docId pm (.keyword "ObjectMaxCardinality" :: .lparen :: .nat n :: rest) rem
          (.objectMax n r (.named thing))
    | objectMaxQual {n rest ts1 rem r c} :
        ObjPropG I pm rest ts1 r →
        ClassExprG I docId pm ts1 (.rparen :: rem) c →
        ClassExprG I docId pm (.keyword "ObjectMaxCardinality" :: .lparen :: .nat n :: rest) rem
          (.objectMax n r c)
    | objectExactUnqual {n rest rem r} :
        ObjPropG I pm rest (.rparen :: rem) r →
        ClassExprG I docId pm (.keyword "ObjectExactCardinality" :: .lparen :: .nat n :: rest) rem
          (.objectExact n r (.named thing))
    | objectExactQual {n rest ts1 rem r c} :
        ObjPropG I pm rest ts1 r →
        ClassExprG I docId pm ts1 (.rparen :: rem) c →
        ClassExprG I docId pm (.keyword "ObjectExactCardinality" :: .lparen :: .nat n :: rest) rem
          (.objectExact n r c)
    | dataSome {rest ts1 rem dp d} :
        I pm rest ts1 dp →
        DataRangeG I pm ts1 (.rparen :: rem) d →
        ClassExprG I docId pm (.keyword "DataSomeValuesFrom" :: .lparen :: rest) rem
          (.dataSome dp d)
    | dataAll {rest ts1 rem dp d} :
        I pm rest ts1 dp →
        DataRangeG I pm ts1 (.rparen :: rem) d →
        ClassExprG I docId pm (.keyword "DataAllValuesFrom" :: .lparen :: rest) rem
          (.dataAll dp d)
    | dataValue {rest ts1 rem dp l} :
        I pm rest ts1 dp →
        LiteralG I pm ts1 (.rparen :: rem) l →
        ClassExprG I docId pm (.keyword "DataHasValue" :: .lparen :: rest) rem
          (.dataValue dp l)
    | dataMinUnqual {n rest rem dp} :
        I pm rest (.rparen :: rem) dp →
        ClassExprG I docId pm (.keyword "DataMinCardinality" :: .lparen :: .nat n :: rest) rem
          (.dataMin n dp (.datatype literalDatatype))
    | dataMinQual {n rest ts1 rem dp d} :
        I pm rest ts1 dp →
        DataRangeG I pm ts1 (.rparen :: rem) d →
        ClassExprG I docId pm (.keyword "DataMinCardinality" :: .lparen :: .nat n :: rest) rem
          (.dataMin n dp d)
    | dataMaxUnqual {n rest rem dp} :
        I pm rest (.rparen :: rem) dp →
        ClassExprG I docId pm (.keyword "DataMaxCardinality" :: .lparen :: .nat n :: rest) rem
          (.dataMax n dp (.datatype literalDatatype))
    | dataMaxQual {n rest ts1 rem dp d} :
        I pm rest ts1 dp →
        DataRangeG I pm ts1 (.rparen :: rem) d →
        ClassExprG I docId pm (.keyword "DataMaxCardinality" :: .lparen :: .nat n :: rest) rem
          (.dataMax n dp d)
    | dataExactUnqual {n rest rem dp} :
        I pm rest (.rparen :: rem) dp →
        ClassExprG I docId pm (.keyword "DataExactCardinality" :: .lparen :: .nat n :: rest) rem
          (.dataExact n dp (.datatype literalDatatype))
    | dataExactQual {n rest ts1 rem dp d} :
        I pm rest ts1 dp →
        DataRangeG I pm ts1 (.rparen :: rem) d →
        ClassExprG I docId pm (.keyword "DataExactCardinality" :: .lparen :: .nat n :: rest) rem
          (.dataExact n dp d)

  /-- Zero or more `ClassExpression`s ending at `')'`. -/
  inductive ClassExprsG (I : IRIRel) (docId : String) (pm : PrefixMap) :
      List Terminal → List Terminal → List ClassExpr → Prop where
    | nil {ts} : ts.head? = some .rparen → ClassExprsG I docId pm ts ts []
    | cons {ts ts1 rem c cs} :
        ClassExprG I docId pm ts ts1 c →
        ClassExprsG I docId pm ts1 rem cs →
        ClassExprsG I docId pm ts rem (c :: cs)
end

abbrev ClassExprP := ClassExprG IRIP
abbrev ClassExprsP := ClassExprsG IRIP

/-! ### 4. Phrase-Structure Grammar: Non-W3C DL-Safe SWRL Extension -/

/-- Non-W3C extension: SWRL individual argument `Variable(IRI) | Individual`. -/
inductive SWRLIArgG (I : IRIRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → SWRL.IArg → Prop where
  | var {rest rem v} :
      I pm rest (.rparen :: rem) v →
      SWRLIArgG I docId pm (.keyword "Variable" :: .lparen :: rest) rem (.var v)
  | ind {ts rem a} :
      IndividualG I docId pm ts rem a →
      SWRLIArgG I docId pm ts rem (.ind a)

abbrev SWRLIArgP := SWRLIArgG IRIP

/-- Non-W3C extension: SWRL data argument `Variable(IRI) | Literal`. -/
inductive SWRLDArgG (I : IRIRel) (pm : PrefixMap) :
    List Terminal → List Terminal → SWRL.DArg → Prop where
  | var {rest rem v} :
      I pm rest (.rparen :: rem) v →
      SWRLDArgG I pm (.keyword "Variable" :: .lparen :: rest) rem (.var v)
  | lit {ts rem l} :
      LiteralG I pm ts rem l →
      SWRLDArgG I pm ts rem (.lit l)

abbrev SWRLDArgP := SWRLDArgG IRIP

/-- Non-W3C extension: SWRL atom syntax inside `Body(...)` and `Head(...)`. -/
inductive SWRLAtomG (I : IRIRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → SWRL.SWRLAtom → Prop where
  | classAtom {rest ts1 rem c a} :
      ClassExprG I docId pm rest ts1 c →
      SWRLIArgG I docId pm ts1 (.rparen :: rem) a →
      SWRLAtomG I docId pm (.keyword "ClassAtom" :: .lparen :: rest) rem (.classAtom c a)
  | dataRangeAtom {rest ts1 rem dr a} :
      DataRangeG I pm rest ts1 dr →
      SWRLDArgG I pm ts1 (.rparen :: rem) a →
      SWRLAtomG I docId pm (.keyword "DataRangeAtom" :: .lparen :: rest) rem
        (.dataRangeAtom dr a)
  | objectPropertyAtom {rest ts1 ts2 rem r a1 a2} :
      ObjPropG I pm rest ts1 r →
      SWRLIArgG I docId pm ts1 ts2 a1 →
      SWRLIArgG I docId pm ts2 (.rparen :: rem) a2 →
      SWRLAtomG I docId pm (.keyword "ObjectPropertyAtom" :: .lparen :: rest) rem
        (.objectPropertyAtom r a1 a2)
  | dataPropertyAtom {rest ts1 ts2 rem p a1 a2} :
      I pm rest ts1 p →
      SWRLIArgG I docId pm ts1 ts2 a1 →
      SWRLDArgG I pm ts2 (.rparen :: rem) a2 →
      SWRLAtomG I docId pm (.keyword "DataPropertyAtom" :: .lparen :: rest) rem
        (.dataPropertyAtom p a1 a2)
  | sameIndividualAtom {rest ts1 rem a1 a2} :
      SWRLIArgG I docId pm rest ts1 a1 →
      SWRLIArgG I docId pm ts1 (.rparen :: rem) a2 →
      SWRLAtomG I docId pm (.keyword "SameIndividualAtom" :: .lparen :: rest) rem
        (.sameIndividualAtom a1 a2)
  | differentIndividualsAtom {rest ts1 rem a1 a2} :
      SWRLIArgG I docId pm rest ts1 a1 →
      SWRLIArgG I docId pm ts1 (.rparen :: rem) a2 →
      SWRLAtomG I docId pm (.keyword "DifferentIndividualsAtom" :: .lparen :: rest) rem
        (.differentIndividualsAtom a1 a2)
  | builtinAtom {rest ts1 rem b args} :
      I pm rest ts1 b →
      ManyP (SWRLDArgG I pm) (fun ts => ts.head? = some .rparen) ts1 (.rparen :: rem) args →
      SWRLAtomG I docId pm (.keyword "BuiltInAtom" :: .lparen :: rest) rem
        (.builtinAtom b args)

abbrev SWRLAtomP := SWRLAtomG IRIP

/-- Non-W3C extension:
    `DLSafeRule '(' axiomAnnotations 'Body' '(' { SWRLAtom } ')'
                    'Head' '(' { SWRLAtom } ')' ')'`. -/
inductive SWRLRuleG (I : IRIRel) (A : AnnotsRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → SWRL.SWRLRule → Prop where
  | mk {rest ts1 ts2 rem body head} :
      A docId pm rest (.keyword "Body" :: .lparen :: ts1) →
      ManyP (SWRLAtomG I docId pm) (fun ts => ts.head? = some .rparen)
        ts1 (.rparen :: .keyword "Head" :: .lparen :: ts2) body →
      ManyP (SWRLAtomG I docId pm) (fun ts => ts.head? = some .rparen)
        ts2 (.rparen :: .rparen :: rem) head →
      SWRLRuleG I A docId pm (.keyword "DLSafeRule" :: .lparen :: rest) rem { body, head }

abbrev SWRLRuleP := SWRLRuleG IRIP AnnotationsP

/-! ### 5. Phrase-Structure Grammar: Axioms and Ontology Documents (W3C §§3.7, 5.8, 9, 10.2, 13) -/

/-- W3C §5.8 & §13.1:
    `Declaration := 'Declaration' '(' axiomAnnotations Entity ')'`
    `Entity := 'Class' '(' Class ')' | 'Datatype' '(' Datatype ')' |
               'ObjectProperty' '(' ObjectProperty ')' | 'DataProperty' '(' DataProperty ')' |
               'AnnotationProperty' '(' AnnotationProperty ')' |
               'NamedIndividual' '(' NamedIndividual ')'`. -/
inductive EntityG (I : IRIRel) (pm : PrefixMap) :
    List Terminal → List Terminal → EntityDecl → Prop where
  | cls {rest rem iri} :
      I pm rest (.rparen :: rem) iri →
      EntityG I pm (.keyword "Class" :: .lparen :: rest) rem ⟨.cls, iri⟩
  | datatype {rest rem iri} :
      I pm rest (.rparen :: rem) iri →
      EntityG I pm (.keyword "Datatype" :: .lparen :: rest) rem ⟨.datatype, iri⟩
  | objectProperty {rest rem iri} :
      I pm rest (.rparen :: rem) iri →
      EntityG I pm (.keyword "ObjectProperty" :: .lparen :: rest) rem ⟨.objectProperty, iri⟩
  | dataProperty {rest rem iri} :
      I pm rest (.rparen :: rem) iri →
      EntityG I pm (.keyword "DataProperty" :: .lparen :: rest) rem ⟨.dataProperty, iri⟩
  | annotationProperty {rest rem iri} :
      I pm rest (.rparen :: rem) iri →
      EntityG I pm (.keyword "AnnotationProperty" :: .lparen :: rest) rem
        ⟨.annotationProperty, iri⟩
  | namedIndividual {rest rem iri} :
      I pm rest (.rparen :: rem) iri →
      EntityG I pm (.keyword "NamedIndividual" :: .lparen :: rest) rem ⟨.namedIndividual, iri⟩

abbrev EntityP := EntityG IRIP

/-- A single item in the `axioms` section of `Ontology(...)`. -/
inductive DocItem where
  | decl (d : EntityDecl)
  | annot (a : AnnotationAxiom)
  | logical (ax : Axiom)
  | rule (r : SWRL.SWRLRule)
  deriving DecidableEq, Repr

/-- W3C §§5.8, 9, 10.2 & §13.2: every `Axiom` form (plus SABRINA's `DLSafeRule`). -/
inductive AxiomItemG (I : IRIRel) (A : AnnotsRel) (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → DocItem → Prop where
  -- §5.8 Declaration
  | declaration {rest ts1 rem d} :
      A docId pm rest ts1 →
      EntityG I pm ts1 (.rparen :: rem) d →
      AxiomItemG I A docId pm (.keyword "Declaration" :: .lparen :: rest) rem (.decl d)
  -- §10.2 AnnotationAxioms
  | annotAssertion {rest ts1 ts2 ts3 rem prop subj val} :
      A docId pm rest ts1 →
      I pm ts1 ts2 prop →
      AnnotationSubjectG I docId pm ts2 ts3 subj →
      AnnotationValueG I docId pm ts3 (.rparen :: rem) val →
      AxiomItemG I A docId pm (.keyword "AnnotationAssertion" :: .lparen :: rest) rem
        (.annot (.assertion prop subj val))
  | subAnnotProp {rest ts1 ts2 rem sub sup} :
      A docId pm rest ts1 →
      I pm ts1 ts2 sub →
      I pm ts2 (.rparen :: rem) sup →
      AxiomItemG I A docId pm (.keyword "SubAnnotationPropertyOf" :: .lparen :: rest) rem
        (.annot (.subProperty sub sup))
  | annotDomain {rest ts1 ts2 rem prop dom} :
      A docId pm rest ts1 →
      I pm ts1 ts2 prop →
      I pm ts2 (.rparen :: rem) dom →
      AxiomItemG I A docId pm (.keyword "AnnotationPropertyDomain" :: .lparen :: rest) rem
        (.annot (.domain prop dom))
  | annotRange {rest ts1 ts2 rem prop rng} :
      A docId pm rest ts1 →
      I pm ts1 ts2 prop →
      I pm ts2 (.rparen :: rem) rng →
      AxiomItemG I A docId pm (.keyword "AnnotationPropertyRange" :: .lparen :: rest) rem
        (.annot (.range prop rng))
  -- §9.1 ClassAxioms
  | subClassOf {rest ts1 ts2 rem a b} :
      A docId pm rest ts1 →
      ClassExprG I docId pm ts1 ts2 a →
      ClassExprG I docId pm ts2 (.rparen :: rem) b →
      AxiomItemG I A docId pm (.keyword "SubClassOf" :: .lparen :: rest) rem
        (.logical (.subClassOf a b))
  | equivalentClasses {rest ts1 ts2 ts3 rem c1 c2 cs} :
      A docId pm rest ts1 →
      ClassExprG I docId pm ts1 ts2 c1 →
      ClassExprG I docId pm ts2 ts3 c2 →
      ManyP (ClassExprG I docId pm) (fun ts => ts.head? = some .rparen)
        ts3 (.rparen :: rem) cs →
      AxiomItemG I A docId pm (.keyword "EquivalentClasses" :: .lparen :: rest) rem
        (.logical (.equivalentClasses (c1 :: c2 :: cs)))
  | disjointClasses {rest ts1 ts2 ts3 rem c1 c2 cs} :
      A docId pm rest ts1 →
      ClassExprG I docId pm ts1 ts2 c1 →
      ClassExprG I docId pm ts2 ts3 c2 →
      ManyP (ClassExprG I docId pm) (fun ts => ts.head? = some .rparen)
        ts3 (.rparen :: rem) cs →
      AxiomItemG I A docId pm (.keyword "DisjointClasses" :: .lparen :: rest) rem
        (.logical (.disjointClasses (c1 :: c2 :: cs)))
  | disjointUnion {rest ts1 ts2 ts3 ts4 rem h c1 c2 cs} :
      A docId pm rest ts1 →
      I pm ts1 ts2 h →
      ClassExprG I docId pm ts2 ts3 c1 →
      ClassExprG I docId pm ts3 ts4 c2 →
      ManyP (ClassExprG I docId pm) (fun ts => ts.head? = some .rparen)
        ts4 (.rparen :: rem) cs →
      AxiomItemG I A docId pm (.keyword "DisjointUnion" :: .lparen :: rest) rem
        (.logical (.disjointUnion h (c1 :: c2 :: cs)))
  -- §9.2 ObjectPropertyAxioms
  | subObjectProperty {rest ts1 ts2 rem r s} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r →
      ObjPropG I pm ts2 (.rparen :: rem) s →
      AxiomItemG I A docId pm (.keyword "SubObjectPropertyOf" :: .lparen :: rest) rem
        (.logical (.subObjectProperty r s))
  | subObjectPropertyChain {rest ts1 ts2 ts3 ts4 rem r1 r2 rs sup} :
      A docId pm rest (.keyword "ObjectPropertyChain" :: .lparen :: ts1) →
      ObjPropG I pm ts1 ts2 r1 →
      ObjPropG I pm ts2 ts3 r2 →
      ManyP (ObjPropG I pm) (fun ts => ts.head? = some .rparen) ts3 (.rparen :: ts4) rs →
      ObjPropG I pm ts4 (.rparen :: rem) sup →
      AxiomItemG I A docId pm (.keyword "SubObjectPropertyOf" :: .lparen :: rest) rem
        (.logical (.subObjectPropertyChain (r1 :: r2 :: rs) sup))
  | equivalentObjectProperties {rest ts1 ts2 ts3 rem r1 r2 rs} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r1 →
      ObjPropG I pm ts2 ts3 r2 →
      ManyP (ObjPropG I pm) (fun ts => ts.head? = some .rparen) ts3 (.rparen :: rem) rs →
      AxiomItemG I A docId pm (.keyword "EquivalentObjectProperties" :: .lparen :: rest) rem
        (.logical (.equivalentObjectProperties (r1 :: r2 :: rs)))
  | disjointObjectProperties {rest ts1 ts2 ts3 rem r1 r2 rs} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r1 →
      ObjPropG I pm ts2 ts3 r2 →
      ManyP (ObjPropG I pm) (fun ts => ts.head? = some .rparen) ts3 (.rparen :: rem) rs →
      AxiomItemG I A docId pm (.keyword "DisjointObjectProperties" :: .lparen :: rest) rem
        (.logical (.disjointObjectProperties (r1 :: r2 :: rs)))
  | inverseObjectProperties {rest ts1 ts2 rem r s} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r →
      ObjPropG I pm ts2 (.rparen :: rem) s →
      AxiomItemG I A docId pm (.keyword "InverseObjectProperties" :: .lparen :: rest) rem
        (.logical (.inverseObjectProperties r s))
  | objectPropertyDomain {rest ts1 ts2 rem r c} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r →
      ClassExprG I docId pm ts2 (.rparen :: rem) c →
      AxiomItemG I A docId pm (.keyword "ObjectPropertyDomain" :: .lparen :: rest) rem
        (.logical (.objectPropertyDomain r c))
  | objectPropertyRange {rest ts1 ts2 rem r c} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r →
      ClassExprG I docId pm ts2 (.rparen :: rem) c →
      AxiomItemG I A docId pm (.keyword "ObjectPropertyRange" :: .lparen :: rest) rem
        (.logical (.objectPropertyRange r c))
  | functionalObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm (.keyword "FunctionalObjectProperty" :: .lparen :: rest) rem
        (.logical (.functionalObjectProperty r))
  | inverseFunctionalObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm
        (.keyword "InverseFunctionalObjectProperty" :: .lparen :: rest) rem
        (.logical (.inverseFunctionalObjectProperty r))
  | reflexiveObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm (.keyword "ReflexiveObjectProperty" :: .lparen :: rest) rem
        (.logical (.reflexiveObjectProperty r))
  | irreflexiveObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm (.keyword "IrreflexiveObjectProperty" :: .lparen :: rest) rem
        (.logical (.irreflexiveObjectProperty r))
  | symmetricObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm (.keyword "SymmetricObjectProperty" :: .lparen :: rest) rem
        (.logical (.symmetricObjectProperty r))
  | asymmetricObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm (.keyword "AsymmetricObjectProperty" :: .lparen :: rest) rem
        (.logical (.asymmetricObjectProperty r))
  | transitiveObjectProperty {rest ts1 rem r} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 (.rparen :: rem) r →
      AxiomItemG I A docId pm (.keyword "TransitiveObjectProperty" :: .lparen :: rest) rem
        (.logical (.transitiveObjectProperty r))
  -- §9.3 DataPropertyAxioms
  | subDataProperty {rest ts1 ts2 rem r s} :
      A docId pm rest ts1 →
      I pm ts1 ts2 r →
      I pm ts2 (.rparen :: rem) s →
      AxiomItemG I A docId pm (.keyword "SubDataPropertyOf" :: .lparen :: rest) rem
        (.logical (.subDataProperty r s))
  | equivalentDataProperties {rest ts1 ts2 ts3 rem d1 d2 ds} :
      A docId pm rest ts1 →
      I pm ts1 ts2 d1 →
      I pm ts2 ts3 d2 →
      ManyP (I pm) (fun ts => ts.head? = some .rparen) ts3 (.rparen :: rem) ds →
      AxiomItemG I A docId pm (.keyword "EquivalentDataProperties" :: .lparen :: rest) rem
        (.logical (.equivalentDataProperties (d1 :: d2 :: ds)))
  | disjointDataProperties {rest ts1 ts2 ts3 rem d1 d2 ds} :
      A docId pm rest ts1 →
      I pm ts1 ts2 d1 →
      I pm ts2 ts3 d2 →
      ManyP (I pm) (fun ts => ts.head? = some .rparen) ts3 (.rparen :: rem) ds →
      AxiomItemG I A docId pm (.keyword "DisjointDataProperties" :: .lparen :: rest) rem
        (.logical (.disjointDataProperties (d1 :: d2 :: ds)))
  | dataPropertyDomain {rest ts1 ts2 rem dp c} :
      A docId pm rest ts1 →
      I pm ts1 ts2 dp →
      ClassExprG I docId pm ts2 (.rparen :: rem) c →
      AxiomItemG I A docId pm (.keyword "DataPropertyDomain" :: .lparen :: rest) rem
        (.logical (.dataPropertyDomain dp c))
  | dataPropertyRange {rest ts1 ts2 rem dp d} :
      A docId pm rest ts1 →
      I pm ts1 ts2 dp →
      DataRangeG I pm ts2 (.rparen :: rem) d →
      AxiomItemG I A docId pm (.keyword "DataPropertyRange" :: .lparen :: rest) rem
        (.logical (.dataPropertyRange dp d))
  | functionalDataProperty {rest ts1 rem dp} :
      A docId pm rest ts1 →
      I pm ts1 (.rparen :: rem) dp →
      AxiomItemG I A docId pm (.keyword "FunctionalDataProperty" :: .lparen :: rest) rem
        (.logical (.functionalDataProperty dp))
  -- §9.4 DatatypeDefinition
  | datatypeDefinition {rest ts1 ts2 rem dt d} :
      A docId pm rest ts1 →
      I pm ts1 ts2 dt →
      DataRangeG I pm ts2 (.rparen :: rem) d →
      AxiomItemG I A docId pm (.keyword "DatatypeDefinition" :: .lparen :: rest) rem
        (.logical (.datatypeDefinition dt d))
  -- §9.5 HasKey
  | hasKey {rest ts1 ts2 ts3 rem c os ds} :
      A docId pm rest ts1 →
      ClassExprG I docId pm ts1 (.lparen :: ts2) c →
      ManyP (ObjPropG I pm) (fun ts => ts.head? = some .rparen)
        ts2 (.rparen :: .lparen :: ts3) os →
      ManyP (I pm) (fun ts => ts.head? = some .rparen)
        ts3 (.rparen :: .rparen :: rem) ds →
      AxiomItemG I A docId pm (.keyword "HasKey" :: .lparen :: rest) rem
        (.logical (.hasKey c os ds))
  -- §9.6 Assertions
  | sameIndividual {rest ts1 ts2 ts3 rem a1 a2 inds} :
      A docId pm rest ts1 →
      IndividualG I docId pm ts1 ts2 a1 →
      IndividualG I docId pm ts2 ts3 a2 →
      ManyP (IndividualG I docId pm) (fun ts => ts.head? = some .rparen)
        ts3 (.rparen :: rem) inds →
      AxiomItemG I A docId pm (.keyword "SameIndividual" :: .lparen :: rest) rem
        (.logical (.sameIndividuals (a1 :: a2 :: inds)))
  | differentIndividuals {rest ts1 ts2 ts3 rem a1 a2 inds} :
      A docId pm rest ts1 →
      IndividualG I docId pm ts1 ts2 a1 →
      IndividualG I docId pm ts2 ts3 a2 →
      ManyP (IndividualG I docId pm) (fun ts => ts.head? = some .rparen)
        ts3 (.rparen :: rem) inds →
      AxiomItemG I A docId pm (.keyword "DifferentIndividuals" :: .lparen :: rest) rem
        (.logical (.differentIndividuals (a1 :: a2 :: inds)))
  | classAssertion {rest ts1 ts2 rem c a} :
      A docId pm rest ts1 →
      ClassExprG I docId pm ts1 ts2 c →
      IndividualG I docId pm ts2 (.rparen :: rem) a →
      AxiomItemG I A docId pm (.keyword "ClassAssertion" :: .lparen :: rest) rem
        (.logical (.classAssertion c a))
  | objectAssertion {rest ts1 ts2 ts3 rem r a b} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r →
      IndividualG I docId pm ts2 ts3 a →
      IndividualG I docId pm ts3 (.rparen :: rem) b →
      AxiomItemG I A docId pm (.keyword "ObjectPropertyAssertion" :: .lparen :: rest) rem
        (.logical (.objectAssertion r a b))
  | negativeObjectAssertion {rest ts1 ts2 ts3 rem r a b} :
      A docId pm rest ts1 →
      ObjPropG I pm ts1 ts2 r →
      IndividualG I docId pm ts2 ts3 a →
      IndividualG I docId pm ts3 (.rparen :: rem) b →
      AxiomItemG I A docId pm
        (.keyword "NegativeObjectPropertyAssertion" :: .lparen :: rest) rem
        (.logical (.negativeObjectAssertion r a b))
  | dataAssertion {rest ts1 ts2 ts3 rem dp a l} :
      A docId pm rest ts1 →
      I pm ts1 ts2 dp →
      IndividualG I docId pm ts2 ts3 a →
      LiteralG I pm ts3 (.rparen :: rem) l →
      AxiomItemG I A docId pm (.keyword "DataPropertyAssertion" :: .lparen :: rest) rem
        (.logical (.dataAssertion dp a l))
  | negativeDataAssertion {rest ts1 ts2 ts3 rem dp a l} :
      A docId pm rest ts1 →
      I pm ts1 ts2 dp →
      IndividualG I docId pm ts2 ts3 a →
      LiteralG I pm ts3 (.rparen :: rem) l →
      AxiomItemG I A docId pm
        (.keyword "NegativeDataPropertyAssertion" :: .lparen :: rest) rem
        (.logical (.negativeDataAssertion dp a l))
  -- Non-W3C extension: DL-Safe SWRL rule
  | dlSafeRule {ts rem r} :
      SWRLRuleG I A docId pm ts rem r →
      AxiomItemG I A docId pm ts rem (.rule r)

abbrev AxiomItemP := AxiomItemG IRIP AnnotationsP

/-- W3C §3.7 & §13.1:
    `prefixDeclaration := 'Prefix' '(' prefixName '=' fullIRI ')'`.
    "An ontology document MUST contain at most one such declaration per prefix name,
     and it MUST NOT declare a prefix name listed in Table 2."
    Accumulates declared prefixes by prepending to `pm` (starting from `standardPrefixes`). -/
inductive PrefixDeclsP :
    PrefixMap → List Terminal → List Terminal → PrefixMap → Prop where
  | nil {pm ts} :
      ts.head? ≠ some (.keyword "Prefix") →
      PrefixDeclsP pm ts ts pm
  | cons {pm pfx iri rest rem pmFinal} :
      ¬ IsStandardPrefixName pfx →
      pm.lookup pfx = none →
      PrefixDeclsP ((pfx, iri) :: pm) rest rem pmFinal →
      PrefixDeclsP pm
        (.keyword "Prefix" :: .lparen :: .prefixName pfx :: .eq :: .fullIRI iri ::
          .rparen :: rest)
        rem pmFinal

/-- Predicate for a terminal that cannot begin a strict `IRIP` (used to stop optional
    `ontologyIRI` / `versionIRI` in `Denotes`). -/
def NotIRIStart (ts : List Terminal) : Prop :=
  (∀ iri, ts.head? ≠ some (.fullIRI iri)) ∧
  (∀ pfx loc, ts.head? ≠ some (.abbrevIRI pfx loc))

/-- W3C §3.7 & §13.1: `[ ontologyIRI [ versionIRI ] ]`, parameterized over `I` and its
    negative lookahead `Stop`. -/
inductive OptHeaderIRIsG (I : IRIRel) (Stop : List Terminal → Prop) (pm : PrefixMap) :
    List Terminal → List Terminal → Option IRI × Option IRI → Prop where
  | none {ts} :
      Stop ts →
      OptHeaderIRIsG I Stop pm ts ts (none, none)
  | ontOnly {ts ts1 ont} :
      I pm ts ts1 ont →
      Stop ts1 →
      OptHeaderIRIsG I Stop pm ts ts1 (some ont, none)
  | ontAndVer {ts ts1 ts2 ont ver} :
      I pm ts ts1 ont →
      I pm ts1 ts2 ver →
      OptHeaderIRIsG I Stop pm ts ts2 (some ont, some ver)

abbrev OptHeaderIRIsP := OptHeaderIRIsG IRIP NotIRIStart

/-- W3C §3.7 & §13.1: `directlyImportsDocuments := { 'Import' '(' IRI ')' }`. -/
inductive ImportG (I : IRIRel) (pm : PrefixMap) :
    List Terminal → List Terminal → IRI → Prop where
  | mk {rest rem target} :
      I pm rest (.rparen :: rem) target →
      ImportG I pm (.keyword "Import" :: .lparen :: rest) rem target

abbrev ImportP := ImportG IRIP

/-- Partition a list of parsed `DocItem`s into `(declarations, annotationAxioms, ontology,
    rules)` preserving document order. -/
def partitionItems (items : List DocItem) :
    List EntityDecl × List AnnotationAxiom × Ontology × List SWRL.SWRLRule :=
  ( items.filterMap (fun | .decl d => some d | _ => none),
    items.filterMap (fun | .annot a => some a | _ => none),
    items.filterMap (fun | .logical ax => some ax | _ => none),
    items.filterMap (fun | .rule r => some r | _ => none) )

/-- Build a `ParsedDocument` from parsed prefixes, header IRIs, imports, and `DocItem`s. -/
def mkParsedDoc (pm : PrefixMap) (ontIRI verIRI : Option IRI) (imps : List IRI)
    (items : List DocItem) : ParsedDocument :=
  let (decls, annots, ont, rules) := partitionItems items
  { prefixes := pm
    ontologyIRI := ontIRI
    versionIRI := verIRI
    imports := imps
    declarations := decls
    annotationAxioms := annots
    ontology := ont
    rules := rules
    unmappedTriples := 0 }

/-- W3C §3.7 & §13.1:
    `ontologyDocument := { prefixDeclaration } Ontology`
    `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ]
                    directlyImportsDocuments
                    ontologyAnnotations
                    axioms ')'`. -/
inductive DocumentP (docId : String) : List Terminal → ParsedDocument → Prop where
  | mk {ts ts1 ts2 ts3 ts4 pm ontIRI verIRI imps items} :
      PrefixDeclsP standardPrefixes ts (.keyword "Ontology" :: .lparen :: ts1) pm →
      OptHeaderIRIsP pm ts1 ts2 (ontIRI, verIRI) →
      ManyP (ImportP pm) (fun t => t.head? ≠ some (.keyword "Import")) ts2 ts3 imps →
      AnnotationsP docId pm ts3 ts4 →
      ManyP (AxiomItemP docId pm) (fun t => t.head? = some .rparen) ts4 [.rparen] items →
      DocumentP docId ts (mkParsedDoc pm ontIRI verIRI imps items)

/-! ### 6. Top-Level W3C Denotation Relation -/

/-- **Strict specification of W3C OWL 2 Functional-Style Syntax**:
    `Denotes docId s doc` holds iff the character string `s` lexes under the W3C §2.2
    greedy tokenizer to a terminal sequence that parses under the W3C §13 grammar (plus
    SABRINA's `DLSafeRule` extension and AST conventions documented above) into `doc`,
    with anonymous individuals scoped to `docId`. -/
def Denotes (docId : String) (s : String) (doc : ParsedDocument) : Prop :=
  ∃ ts, Tokenizes s.toList ts ∧ DocumentP docId ts doc

/-! ### 7. Reader Relation `Reads` (W3C Grammar + Named Extensions E1–E5)

`Reads docId s doc` is the exact grammar accepted by SABRINA's `.ofn` readers. It extends
`Denotes` by **only** the five separate, named rules `E1`–`E5` below. Every W3C document
satisfies `Denotes docId s doc → Reads docId s doc`, and `Reads` is still deterministic
(`Reads docId s a → Reads docId s b → a = b`). -/

/-- **Extension E1** (`PrefixDeclsR`): `Prefix(...)` may repeat a standard prefix
    (`owl:`, `rdf:`, `rdfs:`, `xsd:`) or an already-declared prefix provided it binds
    the **same** IRI (`pm.lookup pfx = some iri`). Binding an existing prefix to a
    different IRI is rejected. -/
inductive PrefixDeclsR :
    PrefixMap → List Terminal → List Terminal → PrefixMap → Prop where
  | nil {pm ts} :
      ts.head? ≠ some (.keyword "Prefix") →
      PrefixDeclsR pm ts ts pm
  | cons {pm pfx iri rest rem pmFinal} :
      (pm.lookup pfx = none ∨ pm.lookup pfx = some iri) →
      PrefixDeclsR ((pfx, iri) :: pm) rest rem pmFinal →
      PrefixDeclsR pm
        (.keyword "Prefix" :: .lparen :: .prefixName pfx :: .eq :: .fullIRI iri ::
          .rparen :: rest)
        rem pmFinal

/-- **Extension E2** (`IsE2LocalChar`): character allowed in an extended local name (or
    blank node label). Any XML `Char` except white space (`IsWS`), the W3C §2.2
    delimiters (`= ( ) < > @ ^`), the double quote `"`, and `#`. -/
def IsE2LocalChar (c : Char) : Prop :=
  IsXMLChar c ∧ ¬ IsWS c ∧ ¬ IsDelimiter c ∧ c ≠ '"' ∧ c ≠ '#'

/-- **Extensions E2 and E5** (`MatchItemR`): identical to `MatchItem` on every terminal except:
    - E2: `.abbrevIRI` and `.nodeID` local names / labels may use any nonempty sequence
      of `IsE2LocalChar` characters (empty local names are matched as `.prefixName` and
      expanded by `IRIR.emptyLocal`; empty blank nodes `_:` remain rejected).
    - E5: `.langTag` accepts any RFC 5646 §2.1 `Language-Tag` (`IsBCP47LanguageTag`),
      including standalone `privateuse` and `grandfathered` tags. -/
def MatchItemR : LexItem → List Char → Prop
  | .tok (.abbrevIRI pfx loc), w =>
      w = pfx.toList ++ ':' :: loc.toList ∧
      (pfx = "" ∨ IsPNPrefix pfx.toList) ∧
      loc ≠ "" ∧ ∀ c ∈ loc.toList, IsE2LocalChar c
  | .tok (.nodeID lid), w =>
      w = '_' :: ':' :: lid.toList ∧
      lid ≠ "" ∧ ∀ c ∈ lid.toList, IsE2LocalChar c
  | .tok (.langTag tag), w =>
      w = '@' :: tag.toList ∧ IsBCP47LanguageTag tag.toList
  | item, w => MatchItem item w

/-- **Extension E2**: greedy longest-match rule over `MatchItemR`. -/
def GreedyMatchR (cs : List Char) (item : LexItem) (w rest : List Char) : Prop :=
  cs = w ++ rest ∧
  MatchItemR item w ∧
  ∀ item' w' rest', cs = w' ++ rest' → MatchItemR item' w' → w'.length ≤ w.length

/-- **Extension E2**: W3C §2.2 tokenizer using `GreedyMatchR` (preserving all §2.2
    whitespace, comment, and separator rules). -/
inductive TokenizesR : List Char → List Terminal → Prop where
  | nil : TokenizesR [] []
  | skipWS {cs w rest ts} :
      GreedyMatchR cs .ws w rest →
      TokenizesR rest ts →
      TokenizesR cs ts
  | skipComment {cs w rest ts} :
      GreedyMatchR cs .comment w rest →
      TokenizesR rest ts →
      TokenizesR cs ts
  | emitNoSep {cs t w rest ts} :
      GreedyMatchR cs (.tok t) w rest →
      (EndsWithDelimiter w ∨ rest = [] ∨ StartsWithDelimiter rest) →
      TokenizesR rest ts →
      TokenizesR cs (t :: ts)
  | emitWithSep {cs t w rest sep wSep rest' ts} :
      GreedyMatchR cs (.tok t) w rest →
      ¬ EndsWithDelimiter w →
      rest ≠ [] →
      ¬ StartsWithDelimiter rest →
      (sep = .ws ∨ sep = .comment) →
      GreedyMatchR rest sep wSep rest' →
      TokenizesR rest' ts →
      TokenizesR cs (t :: ts)

/-- **Extension E2** (`IRIR`): IRI resolution permitting empty local names (`pfx:`) and
    extended local names (`IsE2LocalChar`) concatenated onto the declared prefix IRI. -/
inductive IRIR (pm : PrefixMap) : List Terminal → List Terminal → IRI → Prop where
  | full {iri rem} : IRIR pm (.fullIRI iri :: rem) rem iri
  | abbrev {pfx loc base rem} :
      pm.lookup pfx = some base →
      IRIR pm (.abbrevIRI pfx loc :: rem) rem (base ++ loc)
  | emptyLocal {pfx base rem} :
      pm.lookup pfx = some base →
      IRIR pm (.prefixName pfx :: rem) rem base

/-- Negative lookahead for `IRIR` (used to stop optional `ontologyIRI` / `versionIRI`
    in `DocumentR`). -/
def NotIRIStartR (ts : List Terminal) : Prop :=
  (∀ iri, ts.head? ≠ some (.fullIRI iri)) ∧
  (∀ pfx loc, ts.head? ≠ some (.abbrevIRI pfx loc)) ∧
  (∀ pfx, ts.head? ≠ some (.prefixName pfx))

/-- **Extension E3** (`BalancedR`): any parenthesis-balanced sequence of valid terminals
    ending at `')'` (leaving that `')'` on the stream). -/
inductive BalancedR : List Terminal → List Terminal → Prop where
  | nil {ts} :
      ts.head? = some .rparen →
      BalancedR ts ts
  | paren {ts ts1 rem} :
      BalancedR ts (.rparen :: ts1) →
      BalancedR ts1 rem →
      BalancedR (.lparen :: ts) rem
  | atom {t ts rem} :
      t ≠ .lparen →
      t ≠ .rparen →
      BalancedR ts rem →
      BalancedR (t :: ts) rem

/-- **Extension E3** (`AnnotationR`): `Annotation '(' <balanced terminals> ')'`,
    whose body is discarded. -/
inductive AnnotationR : List Terminal → List Terminal → Prop where
  | mk {rest rem} :
      BalancedR rest (.rparen :: rem) →
      AnnotationR (.keyword "Annotation" :: .lparen :: rest) rem

/-- **Extension E3** (`AnnotationsR`): zero or more `AnnotationR` blocks. -/
inductive AnnotationsR : List Terminal → List Terminal → Prop where
  | nil {ts} :
      ts.head? ≠ some (.keyword "Annotation") →
      AnnotationsR ts ts
  | cons {ts ts1 rem} :
      AnnotationR ts ts1 →
      AnnotationsR ts1 rem →
      AnnotationsR ts rem

/-- **Extension E4** (`BodyItemR`): a single top-level item inside `Ontology(...)`,
    allowing `Import(...)`, `Annotation(...)`, and axioms to be interleaved. -/
inductive BodyItemR where
  | imp (iri : IRI)
  | ontAnnot
  | item (d : DocItem)
  deriving DecidableEq, Repr

/-- **Extension E4** (`BodyItemP`): parses one top-level `Import(...)`,
    `Annotation(...)`, or `AxiomItemG` inside `Ontology(...)`. -/
inductive BodyItemP (docId : String) (pm : PrefixMap) :
    List Terminal → List Terminal → BodyItemR → Prop where
  | imp {ts rem iri} :
      ImportG IRIR pm ts rem iri →
      BodyItemP docId pm ts rem (.imp iri)
  | ontAnnot {ts rem} :
      AnnotationR ts rem →
      BodyItemP docId pm ts rem .ontAnnot
  | item {ts rem d} :
      AxiomItemG IRIR (fun _ _ => AnnotationsR) docId pm ts rem d →
      BodyItemP docId pm ts rem (.item d)

/-- Assemble a `ParsedDocument` from interleaved E4 body items. -/
def mkParsedDocR (pm : PrefixMap) (ontIRI verIRI : Option IRI)
    (body : List BodyItemR) : ParsedDocument :=
  let imps := body.filterMap (fun | .imp iri => some iri | _ => none)
  let items := body.filterMap (fun | .item d => some d | _ => none)
  mkParsedDoc pm ontIRI verIRI imps items

/-- Top-level document grammar for `Reads`, combining E1 (`PrefixDeclsR`), E2 (`IRIR`),
    E3 (`AnnotationsR`), and E4 (`BodyItemP`). -/
inductive DocumentR (docId : String) : List Terminal → ParsedDocument → Prop where
  | mk {ts ts1 ts2 pm ontIRI verIRI body} :
      PrefixDeclsR standardPrefixes ts (.keyword "Ontology" :: .lparen :: ts1) pm →
      OptHeaderIRIsG IRIR NotIRIStartR pm ts1 ts2 (ontIRI, verIRI) →
      ManyP (BodyItemP docId pm) (fun t => t.head? = some .rparen) ts2 [.rparen] body →
      DocumentR docId ts (mkParsedDocR pm ontIRI verIRI body)

/-- **Reader specification** (`Denotes` plus extensions E1–E4):
    `Reads docId s doc` holds iff `s` lexes under `TokenizesR` (E2) to a terminal stream
    that parses under `DocumentR` (E1, E2, E3, E4) into `doc`. -/
def Reads (docId : String) (s : String) (doc : ParsedDocument) : Prop :=
  ∃ ts, TokenizesR s.toList ts ∧ DocumentR docId ts doc

end Sabrina.OWL2.FunctionalSyntaxSpec
