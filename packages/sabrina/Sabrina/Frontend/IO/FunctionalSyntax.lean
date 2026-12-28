import Sabrina.Semantics.OWL2.Syntax
import Sabrina.Semantics.Rules.SWRL
import Std.Data.HashMap

/-! Total recursive-descent parser for W3C OWL 2 Functional-Style Syntax (`.ofn`),
    producing `Sabrina.OWL2.Ontology`, standalone OWL 2 query axioms, and
    multi-document `Import(...)` closure resolution with version IRIs and
    document-scoped anonymous individuals.

    All lexer and parser functions are total (no `partial`, no fuel limits):
    - `parseDocumentUnbounded` accepts exactly the `FunctionalSyntaxSpec.Reads` relation
      (W3C 2012 Functional-Style Syntax plus extensions E1–E4).
    - `parseDocumentWithId` runs the same parser with the `iriExpansionBudget` guard. -/

namespace Sabrina.OWL2.FunctionalSyntax

open Sabrina.OWL2

/-! ### 1. Character Classes and Lexical Validators (W3C §§2.2–2.4, §13.1, E2) -/

/-- W3C §2.2 whitespace: space (U+20), horizontal tab (U+9), LF (U+A), or CR (U+D). -/
def isWSChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- W3C §2.2 delimiters: `= ( ) < > @ ^`. -/
def isDelimiterChar (c : Char) : Bool :=
  c == '=' || c == '(' || c == ')' || c == '<' || c == '>' || c == '@' || c == '^'

/-- W3C §2.3 XML 1.0 Fifth Edition `Char` production. -/
def isXMLChar (c : Char) : Bool :=
  let n := c.toNat
  n == 0x9 || n == 0xA || n == 0xD ||
  (0x20 <= n && n <= 0xD7FF) ||
  (0xE000 <= n && n <= 0xFFFD) ||
  (0x10000 <= n && n <= 0x10FFFF)

/-- ASCII letter `[A-Za-z]`. -/
def isAsciiAlpha (c : Char) : Bool :=
  ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')

/-- ASCII digit `[0-9]`. -/
def isAsciiDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

/-- ASCII alphanumeric `[A-Za-z0-9]`. -/
def isAsciiAlphanum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

/-- RFC 3987 scheme continuation character `ALPHA / DIGIT / "+" / "-" / "."`. -/
def isSchemeContChar (c : Char) : Bool :=
  isAsciiAlphanum c || c == '+' || c == '-' || c == '.'

/-- RFC 3987 / XML `Char` permitted inside `<fullIRI>`. -/
def isIRIChar (c : Char) : Bool :=
  isXMLChar c && 0x20 < c.toNat &&
  c != '<' && c != '>' && c != '"' && c != '{' && c != '}' &&
  c != '|' && c != '\\' && c != '^' && c != '`'

/-- Helper scanning `scheme ":" tail` for `isAbsoluteIRIChars`. -/
def isAbsoluteIRIScheme : List Char → Bool
  | [] => false
  | ':' :: tail => tail.all isIRIChar
  | c :: rest => isSchemeContChar c && isAbsoluteIRIScheme rest

/-- W3C §2.4 absolute `<fullIRI>` check (`ALPHA *(ALPHA/DIGIT/"+"/"-"/".") ":" *IRIChar`). -/
def isAbsoluteIRIChars : List Char → Bool
  | [] => false
  | c0 :: rest => isAsciiAlpha c0 && isAbsoluteIRIScheme rest

/-- String wrapper for `isAbsoluteIRIChars`. -/
def isAbsoluteIRI (s : String) : Bool :=
  isAbsoluteIRIChars s.toList

/-- SPARQL (2008) `[95] PN_CHARS_BASE`. -/
def isPNCharsBase (c : Char) : Bool :=
  let n := c.toNat
  isAsciiAlpha c ||
  (0x00C0 <= n && n <= 0x00D6) ||
  (0x00D8 <= n && n <= 0x00F6) ||
  (0x00F8 <= n && n <= 0x02FF) ||
  (0x0370 <= n && n <= 0x037D) ||
  (0x037F <= n && n <= 0x1FFF) ||
  (0x200C <= n && n <= 0x200D) ||
  (0x2070 <= n && n <= 0x218F) ||
  (0x2C00 <= n && n <= 0x2FEF) ||
  (0x3001 <= n && n <= 0xD7FF) ||
  (0xF900 <= n && n <= 0xFDCF) ||
  (0xFDF0 <= n && n <= 0xFFFD) ||
  (0x10000 <= n && n <= 0xEFFFF)

/-- SPARQL (2008) `[96] PN_CHARS_U`. -/
def isPNCharsU (c : Char) : Bool :=
  isPNCharsBase c || c == '_'

/-- SPARQL (2008) `[98] PN_CHARS`. -/
def isPNChars (c : Char) : Bool :=
  let n := c.toNat
  isPNCharsU c || c == '-' || isAsciiDigit c ||
  n == 0x00B7 || (0x0300 <= n && n <= 0x036F) || (0x203F <= n && n <= 0x2040)

/-- Helper scanning `((PN_CHARS | '.')* PN_CHARS)?` for `isPNPrefixChars`. -/
def isPNPrefixTail : List Char → Bool
  | [] => true
  | [last] => isPNChars last
  | c :: rest => (isPNChars c || c == '.') && isPNPrefixTail rest

/-- SPARQL (2008) `[99] PN_PREFIX`. -/
def isPNPrefixChars : List Char → Bool
  | [] => false
  | c0 :: rest => isPNCharsBase c0 && isPNPrefixTail rest

/-- String wrapper for `isPNPrefixChars`. -/
def isPNPrefix (s : String) : Bool :=
  isPNPrefixChars s.toList

/-- Extension E2 local-name character: XML `Char`, not WS, not delimiter, not `"`, not `#`. -/
def isE2LocalChar (c : Char) : Bool :=
  isXMLChar c && !isWSChar c && !isDelimiterChar c && c != '"' && c != '#'

/-! #### 1.1 BCP 47 `langtag` Validator (RFC 5646 §2.1) -/

/-- Split a character list on `'-'`. -/
def splitHyphen : List Char → List (List Char)
  | [] => [[]]
  | '-' :: rest => [] :: splitHyphen rest
  | c :: rest =>
    match splitHyphen rest with
    | [] => [[c]]
    | p :: ps => (c :: p) :: ps

/-- Check subtag length `lo ≤ len ≤ hi` and character predicate `p`. -/
def isSubtag (p : Char → Bool) (lo hi : Nat) (cs : List Char) : Bool :=
  lo <= cs.length && cs.length <= hi && cs.all p

def isBCP47Script (s : List Char) : Bool := isSubtag isAsciiAlpha 4 4 s

def isBCP47Region (s : List Char) : Bool :=
  isSubtag isAsciiAlpha 2 2 s || isSubtag isAsciiDigit 3 3 s

def isBCP47Variant : List Char → Bool
  | [d, a, b, c] =>
    isAsciiDigit d && isAsciiAlphanum a && isAsciiAlphanum b && isAsciiAlphanum c
  | s => isSubtag isAsciiAlphanum 5 8 s

def isBCP47Singleton : List Char → Bool
  | [c] => isAsciiAlphanum c && c != 'x' && c != 'X'
  | _ => false

def parseBCP47Extlangs : Nat → List (List Char) → List (List Char)
  | 0, parts => parts
  | n + 1, p :: rest =>
    if isSubtag isAsciiAlpha 3 3 p then parseBCP47Extlangs n rest else p :: rest
  | _, [] => []

def parseBCP47Variants : List (List Char) → List (List Char)
  | p :: rest => if isBCP47Variant p then parseBCP47Variants rest else p :: rest
  | [] => []

def parseBCP47ExtBody : List (List Char) → List (List Char)
  | p :: rest =>
    if isSubtag isAsciiAlphanum 2 8 p then parseBCP47ExtBody rest else p :: rest
  | [] => []

private theorem parseBCP47ExtBody_length_le (ps : List (List Char)) :
    (parseBCP47ExtBody ps).length ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    simp only [parseBCP47ExtBody]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

def parseBCP47Extensions : List (List Char) → Option (List (List Char))
  | p :: rest =>
    if isBCP47Singleton p then
      match rest with
      | q :: rest' =>
        if isSubtag isAsciiAlphanum 2 8 q then
          have : (parseBCP47ExtBody rest').length < (p :: q :: rest').length := by
            have h := parseBCP47ExtBody_length_le rest'
            simp only [List.length_cons]; omega
          parseBCP47Extensions (parseBCP47ExtBody rest')
        else none
      | [] => none
    else some (p :: rest)
  | [] => some []
termination_by ps => ps.length

def isBCP47PrivateUse : List (List Char) → Bool
  | [] => true
  | x :: q :: rest =>
    (x == ['x'] || x == ['X']) &&
    isSubtag isAsciiAlphanum 1 8 q &&
    rest.all (isSubtag isAsciiAlphanum 1 8)
  | [_] => false

/-- RFC 5646 §2.1 `langtag` validator (W3C §2.3 `languageTag` after `'@'`). -/
def isBCP47LangTagChars (cs : List Char) : Bool :=
  match splitHyphen cs with
  | [] => false
  | primary :: rest =>
    let afterLang? : Option (List (List Char)) :=
      if isSubtag isAsciiAlpha 2 3 primary then
        some (parseBCP47Extlangs 3 rest)
      else if isSubtag isAsciiAlpha 4 8 primary then
        some rest
      else none
    match afterLang? with
    | none => false
    | some r1 =>
      let r2 := match r1 with
        | p :: rest' => if isBCP47Script p then rest' else r1
        | [] => []
      let r3 := match r2 with
        | p :: rest' => if isBCP47Region p then rest' else r2
        | [] => []
      let r4 := parseBCP47Variants r3
      match parseBCP47Extensions r4 with
      | none => false
      | some r5 => isBCP47PrivateUse r5

/-- String wrapper for `isBCP47LangTagChars`. -/
def isBCP47LangTag (s : String) : Bool :=
  isBCP47LangTagChars s.toList

/-- ASCII lowercase conversion for case-insensitive BCP 47 grandfathered matching. -/
def toAsciiLowerChar (c : Char) : Char :=
  if 'A' <= c && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

/-- RFC 5646 §2.1 `grandfathered = irregular / regular` tags (ASCII lowercase). -/
def bcp47Grandfathered : List String :=
  [ "en-gb-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon",
    "i-lux", "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu",
    "sgn-be-fr", "sgn-be-nl", "sgn-ch-de",
    "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka",
    "zh-min", "zh-min-nan", "zh-xiang" ]

/-- RFC 5646 §2.1 `grandfathered` validator (case-insensitive). -/
def isBCP47GrandfatheredChars (cs : List Char) : Bool :=
  let low := cs.map toAsciiLowerChar
  bcp47Grandfathered.any (fun g => low == g.toList)

/-- RFC 5646 §2.1 standalone `privateuse` validator (`x-1*8alphanum...`). -/
def isBCP47StandalonePrivateUse (cs : List Char) : Bool :=
  match splitHyphen cs with
  | x :: q :: rest =>
    (x == ['x'] || x == ['X']) &&
    isSubtag isAsciiAlphanum 1 8 q &&
    rest.all (isSubtag isAsciiAlphanum 1 8)
  | _ => false

/-- Extension E5: RFC 5646 §2.1 full `Language-Tag` (`langtag / privateuse / grandfathered`). -/
def isBCP47LanguageTagChars (cs : List Char) : Bool :=
  isBCP47LangTagChars cs || isBCP47StandalonePrivateUse cs || isBCP47GrandfatheredChars cs

/-- String wrapper for `isBCP47LanguageTagChars`. -/
def isBCP47LanguageTag (s : String) : Bool :=
  isBCP47LanguageTagChars s.toList

/-! ### 2. Tokens and Total Lexer (W3C §2.2 + E2) -/

/-- Exact keyword set of W3C OWL 2 §13.1–§13.2 plus SABRINA's DL-Safe SWRL keywords. -/
def isKeyword : String → Bool
  | "Prefix" | "Ontology" | "Import"
  | "Declaration" | "Class" | "Datatype" | "ObjectProperty" | "DataProperty"
  | "AnnotationProperty" | "NamedIndividual"
  | "Annotation" | "AnnotationAssertion" | "SubAnnotationPropertyOf"
  | "AnnotationPropertyDomain" | "AnnotationPropertyRange"
  | "ObjectInverseOf"
  | "DataIntersectionOf" | "DataUnionOf" | "DataComplementOf" | "DataOneOf"
  | "DatatypeRestriction"
  | "ObjectIntersectionOf" | "ObjectUnionOf" | "ObjectComplementOf" | "ObjectOneOf"
  | "ObjectSomeValuesFrom" | "ObjectAllValuesFrom" | "ObjectHasValue" | "ObjectHasSelf"
  | "ObjectMinCardinality" | "ObjectMaxCardinality" | "ObjectExactCardinality"
  | "DataSomeValuesFrom" | "DataAllValuesFrom" | "DataHasValue"
  | "DataMinCardinality" | "DataMaxCardinality" | "DataExactCardinality"
  | "SubClassOf" | "EquivalentClasses" | "DisjointClasses" | "DisjointUnion"
  | "SubObjectPropertyOf" | "ObjectPropertyChain"
  | "EquivalentObjectProperties" | "DisjointObjectProperties" | "InverseObjectProperties"
  | "ObjectPropertyDomain" | "ObjectPropertyRange"
  | "FunctionalObjectProperty" | "InverseFunctionalObjectProperty"
  | "ReflexiveObjectProperty" | "IrreflexiveObjectProperty"
  | "SymmetricObjectProperty" | "AsymmetricObjectProperty" | "TransitiveObjectProperty"
  | "SubDataPropertyOf" | "EquivalentDataProperties" | "DisjointDataProperties"
  | "DataPropertyDomain" | "DataPropertyRange" | "FunctionalDataProperty"
  | "DatatypeDefinition" | "HasKey"
  | "SameIndividual" | "DifferentIndividuals" | "ClassAssertion"
  | "ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion"
  | "DataPropertyAssertion" | "NegativeDataPropertyAssertion"
  | "DLSafeRule" | "Body" | "Head" | "Variable"
  | "ClassAtom" | "DataRangeAtom" | "ObjectPropertyAtom" | "DataPropertyAtom"
  | "SameIndividualAtom" | "DifferentIndividualsAtom" | "BuiltInAtom" => true
  | _ => false

/-- Regular terminal tokens emitted by `tokenize` (1-to-1 with `FunctionalSyntaxSpec.Terminal`). -/
inductive Token where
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

/-- Convert a list of ASCII digit characters to a `Nat` (base 10). -/
def digitsToNatGo (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: rest => digitsToNatGo (acc * 10 + (c.toNat - '0'.toNat)) rest

def digitsToNat (cs : List Char) : Nat := digitsToNatGo 0 cs

def dropWhileWS : List Char → List Char
  | [] => []
  | c :: rest => if isWSChar c then dropWhileWS rest else c :: rest

private theorem dropWhileWS_length_le (cs : List Char) : (dropWhileWS cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
    simp only [dropWhileWS]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

/-- Skip a `# ...` comment body stopping before `\n`, `\r`, or EOF; rejects non-XML chars. -/
def skipCommentChars : List Char → Except String (List Char)
  | [] => .ok []
  | c :: rest =>
    if c == '\n' || c == '\r' then .ok (c :: rest)
    else if isXMLChar c then skipCommentChars rest
    else
      .error s!"invalid non-XML character U+{Nat.toDigits 16 c.toNat |> String.ofList} in comment"

private theorem skipCommentChars_length_le {cs rem : List Char}
    (h : skipCommentChars cs = .ok rem) : rem.length ≤ cs.length := by
  induction cs with
  | nil => simp [skipCommentChars] at h; subst h; exact Nat.le_refl 0
  | cons c rest ih =>
    simp only [skipCommentChars] at h
    split at h
    · injection h with heq; subst heq; exact Nat.le_refl _
    · split at h
      · exact Nat.le_succ_of_le (ih h)
      · cases h

/-- Scan `<IRI>` body after `<` until `>`, returning `(iriChars, restAfterGt)`. -/
def scanIRIChars (acc : List Char) : List Char → Except String (List Char × List Char)
  | [] => .error "unterminated <IRI>"
  | c :: rest =>
    if c == '>' then .ok (acc.reverse, rest)
    else scanIRIChars (c :: acc) rest

private theorem scanIRIChars_length_lt {acc cs iri rest : List Char}
    (h : scanIRIChars acc cs = .ok (iri, rest)) : rest.length < cs.length := by
  induction cs generalizing acc with
  | nil => simp [scanIRIChars] at h
  | cons c tl ih =>
    simp only [scanIRIChars] at h
    split at h
    · injection h with h'; injection h' with _ hr; subst hr; simp
    · exact Nat.lt_trans (ih h) (Nat.lt_succ_self _)

/-- Scan `"..."` body after `"` until closing `"`. Only `\"` and `\\` escapes are allowed,
    and every unescaped character must be an XML `Char` (W3C §2.3). -/
def scanQuotedChars (acc : List Char) : List Char → Except String (List Char × List Char)
  | [] => .error "unterminated string literal"
  | c :: rest =>
    if c == '"' then .ok (acc.reverse, rest)
    else if c == '\\' then
      match rest with
      | d :: rest' =>
        if d == '"' then scanQuotedChars ('"' :: acc) rest'
        else if d == '\\' then scanQuotedChars ('\\' :: acc) rest'
        else .error "invalid escape sequence in string literal (only \\\" and \\\\ are permitted)"
      | [] => .error "invalid escape sequence in string literal (only \\\" and \\\\ are permitted)"
    else if isXMLChar c then scanQuotedChars (c :: acc) rest
    else .error "invalid non-XML character in string literal"

private theorem scanQuotedChars_length_lt_aux (n : Nat) :
    ∀ {acc cs val rest : List Char}, cs.length ≤ n →
      scanQuotedChars acc cs = .ok (val, rest) → rest.length < cs.length := by
  induction n with
  | zero =>
    intro acc cs val rest hlen h
    cases cs with
    | nil => simp [scanQuotedChars] at h
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc cs val rest hlen h
    cases cs with
    | nil => simp [scanQuotedChars] at h
    | cons c tl =>
      unfold scanQuotedChars at h
      split at h
      · injection h with h'; injection h' with _ hr; subst hr; simp
      · split at h
        · cases tl with
          | nil => simp only at h; cases h
          | cons d tl2 =>
            dsimp only at h
            split at h
            · have := ih (by simp only [List.length_cons] at hlen; omega) h
              simp only [List.length_cons]; omega
            · split at h
              · have := ih (by simp only [List.length_cons] at hlen; omega) h
                simp only [List.length_cons]; omega
              · cases h
        · split at h
          · exact Nat.lt_trans (ih (by simp only [List.length_cons] at hlen; omega) h)
              (Nat.lt_succ_self _)
          · cases h

private theorem scanQuotedChars_length_lt {acc cs val rest : List Char}
    (h : scanQuotedChars acc cs = .ok (val, rest)) : rest.length < cs.length :=
  scanQuotedChars_length_lt_aux cs.length (Nat.le_refl _) h

/-- Character permitted in a BCP 47 language tag (after `'@'`). -/
def isLangTagChar (c : Char) : Bool :=
  isAsciiAlphanum c || c == '-'

/-- Span maximal run of `[A-Za-z0-9-]` characters. -/
def spanLangChars (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: rest => if isLangTagChar c then spanLangChars (c :: acc) rest else (acc.reverse, c :: rest)

private theorem spanLangChars_length_le (acc cs : List Char) :
    (spanLangChars acc cs).2.length ≤ cs.length := by
  induction cs generalizing acc with
  | nil => simp [spanLangChars]
  | cons c rest ih =>
    simp only [spanLangChars]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.le_refl _

/-- Span maximal run of Extension E2 local-name characters. -/
def spanE2Chars (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: rest => if isE2LocalChar c then spanE2Chars (c :: acc) rest else (acc.reverse, c :: rest)

private theorem spanE2Chars_length_le (acc cs : List Char) :
    (spanE2Chars acc cs).2.length ≤ cs.length := by
  induction cs generalizing acc with
  | nil => simp [spanE2Chars]
  | cons c rest ih =>
    simp only [spanE2Chars]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.le_refl _

/-- W3C §2.2 Step 6 boundary check after any token not ending with a delimiter. -/
def isBoundaryHead : List Char → Bool
  | [] => true
  | c :: _ => isDelimiterChar c || isWSChar c || c == '#'

/-- Split a word at its first `':'`, returning `(before, after)`. -/
def splitFirstColon (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: rest => some (acc.reverse, rest)
  | c :: rest => splitFirstColon (c :: acc) rest

/-- Classify a nonempty maximal run of `isE2LocalChar` characters into a single `Token`. -/
def classifyWord (w : List Char) : Except String Token :=
  match splitFirstColon [] w with
  | some (before, after) =>
    if before == ['_'] then
      if after.isEmpty then
        .error "empty blank node label '_:' is not permitted"
      else
        .ok (.nodeID (String.ofList after))
    else if before.isEmpty || isPNPrefixChars before then
      if after.isEmpty then
        .ok (.prefixName (String.ofList before))
      else
        .ok (.abbrevIRI (String.ofList before) (String.ofList after))
    else
      .error s!"invalid prefix name '{String.ofList before}:'"
  | none =>
    if w.all isAsciiDigit then
      .ok (.nat (digitsToNat w))
    else
      let s := String.ofList w
      if isKeyword s then .ok (.keyword s)
      else .error s!"unexpected token '{s}' in Functional Syntax"

/-- Total tail-recursive W3C §2.2 + E2 tokenizer over `List Char`. -/
def tokenizeCharsGo (cs : List Char) (acc : List Token) : Except String (List Token) :=
  match cs with
  | [] => .ok acc.reverse
  | c :: rest =>
    if isWSChar c then
      have : (dropWhileWS rest).length < (c :: rest).length := by
        have h := dropWhileWS_length_le rest; simp only [List.length_cons]; omega
      tokenizeCharsGo (dropWhileWS rest) acc
    else if c == '#' then
      match hc : skipCommentChars rest with
      | .error e => .error e
      | .ok rest' =>
        have : rest'.length < (c :: rest).length := by
          have h := skipCommentChars_length_le hc; simp only [List.length_cons]; omega
        tokenizeCharsGo rest' acc
    else if c == '(' then tokenizeCharsGo rest (.lparen :: acc)
    else if c == ')' then tokenizeCharsGo rest (.rparen :: acc)
    else if c == '=' then tokenizeCharsGo rest (.eq :: acc)
    else if c == '^' then
      match rest with
      | '^' :: rest' => tokenizeCharsGo rest' (.caret2 :: acc)
      | _ => .error "unexpected single '^' in Functional Syntax"
    else if c == '<' then
      match hiri : scanIRIChars [] rest with
      | .error e => .error e
      | .ok (iriChars, rest') =>
        if isAbsoluteIRIChars iriChars then
          have : rest'.length < (c :: rest).length := by
            have h := scanIRIChars_length_lt hiri; simp only [List.length_cons]; omega
          tokenizeCharsGo rest' (.fullIRI (String.ofList iriChars) :: acc)
        else
          .error s!"invalid or relative <IRI>: <{String.ofList iriChars}>"
    else if c == '"' then
      match hq : scanQuotedChars [] rest with
      | .error e => .error e
      | .ok (valChars, rest') =>
        if isBoundaryHead rest' then
          have : rest'.length < (c :: rest).length := by
            have h := scanQuotedChars_length_lt hq; simp only [List.length_cons]; omega
          tokenizeCharsGo rest' (.quotedStr (String.ofList valChars) :: acc)
        else
          .error "missing whitespace or delimiter after string literal"
    else if c == '@' then
      let pair := spanLangChars [] rest
      if pair.1.isEmpty then
        .error "invalid language tag after '@' (no whitespace allowed after '@')"
      else if !isBCP47LanguageTagChars pair.1 then
        .error s!"invalid BCP 47 language tag '@{String.ofList pair.1}'"
      else if !isBoundaryHead pair.2 then
        .error s!"missing whitespace or delimiter after language tag '@{String.ofList pair.1}'"
      else
        have : (spanLangChars [] rest).2.length < (c :: rest).length := by
          have h := spanLangChars_length_le [] rest; simp only [List.length_cons]; omega
        tokenizeCharsGo pair.2 (.langTag (String.ofList pair.1) :: acc)
    else if isE2LocalChar c then
      let pair := spanE2Chars [c] rest
      if !isBoundaryHead pair.2 then
        .error s!"missing whitespace or delimiter after '{String.ofList pair.1}'"
      else
        match classifyWord pair.1 with
        | .error e => .error e
        | .ok tok =>
          have : (spanE2Chars [c] rest).2.length < (c :: rest).length := by
            have h := spanE2Chars_length_le [c] rest; simp only [List.length_cons]; omega
          tokenizeCharsGo pair.2 (tok :: acc)
    else
      .error s!"unexpected character '{c}' in Functional Syntax"
termination_by cs.length

/-- Tokenize a Functional-Style Syntax string under W3C §2.2 + E2. -/
def tokenize (input : String) : Except String (List Token) :=
  tokenizeCharsGo input.toList []

/-! ### 3. Prefix State and Expansion Budget -/

abbrev PrefixMap := List (String × String)

/-- W3C §2.4 Table 2 standard prefix bindings. -/
def defaultPrefixes : PrefixMap := [
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#")
]

/-- How many bytes of expanded names a document may produce, counting each expansion a reader
    computes (a prefixed name, an XML qualified name or a relative IRI written out in full, once
    per prefix or namespace scope): ten times its size, and at least 10 MB. A long prefix used
    by many distinct names expands a small document to gigabytes (a 2 MB RDF/XML document with a
    1 MB namespace and 100,000 attributes needs 100 GB); real ontologies stay far below the
    bound, so a document that passes it is refused, like `entityExpansionBudget`. -/
def iriExpansionBudget (docSize : Nat) : Nat := max (10 * docSize) 10000000

/-- The error for a document that exceeds `iriExpansionBudget`. -/
def iriExpansionError : String :=
  "IRI expansion exceeds the limit (10 times the document, at least 10 MB): refusing a likely expansion attack (a long prefix, namespace or base used by many names)"

/-- Prefix-expansion state threaded through the total recursive-descent parser.
    When `iriBudget = none` (`parseDocumentUnbounded`), expansion is completely unbounded. -/
structure ExpandState where
  prefixes : PrefixMap := defaultPrefixes
  prefixIndex : Std.HashMap String IRI := Std.HashMap.ofList defaultPrefixes.reverse
  expanded : Std.HashMap String IRI := {}
  iriBudget : Option Nat := none

def ExpandState.ofPrefixes (prefixes : PrefixMap) (budget : Option Nat) : ExpandState :=
  { prefixes := prefixes
    prefixIndex := Std.HashMap.ofList prefixes.reverse
    expanded := {}
    iriBudget := budget }

def ExpandState.lookupPrefix (st : ExpandState) (pfx : String) : Option IRI :=
  st.prefixIndex.get? pfx <|> st.prefixes.lookup pfx

/-- Extension E1: add `pfx := iri`, permitting an exact redeclaration of a standard or
    already-declared prefix with the same IRI and rejecting any conflicting binding. -/
def ExpandState.addPrefix (st : ExpandState) (pfx : String) (iri : IRI) :
    Except String ExpandState :=
  match st.lookupPrefix pfx with
  | some old =>
    if old == iri then
      .ok { st with
        prefixes := (pfx, iri) :: st.prefixes
        prefixIndex := st.prefixIndex.insert pfx iri
        expanded := {} }
    else
      .error
        s!"conflicting Prefix declaration for '{pfx}:': already bound to <{old}>, cannot rebind to <{iri}>"
  | none =>
    .ok { st with
      prefixes := (pfx, iri) :: st.prefixes
      prefixIndex := st.prefixIndex.insert pfx iri
      expanded := {} }

def expandIRI (pfx loc : String) (st : ExpandState) : Except String (IRI × ExpandState) :=
  let key := pfx ++ ":" ++ loc
  if let some iri := st.expanded.get? key then .ok (iri, st)
  else
    match st.lookupPrefix pfx with
    | some base =>
      let iri := base ++ loc
      match st.iriBudget with
      | none => .ok (iri, { st with expanded := st.expanded.insert key iri })
      | some budget =>
        let k := iri.utf8ByteSize
        if k > budget then .error iriExpansionError
        else .ok (iri, { st with
          expanded := st.expanded.insert key iri
          iriBudget := some (budget - k) })
    | none => .error s!"undeclared prefix '{pfx}:' in '{key}'"

/-! ### 4. Total Phrase-Structure Parser (W3C §§3–10, §13 + E1–E4) -/

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β}
    {y : β} (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- W3C §2.4 + E2: `IRI := fullIRI | abbreviatedIRI | prefixName` (empty local name). -/
def parseIRI (ts : List Token) (st : ExpandState) :
    Except String (IRI × List Token × ExpandState) :=
  match ts with
  | .fullIRI s :: rest => .ok (s, rest, st)
  | .abbrevIRI pfx loc :: rest => do
    let (iri, st') ← expandIRI pfx loc st
    .ok (iri, rest, st')
  | .prefixName pfx :: rest => do
    let (iri, st') ← expandIRI pfx "" st
    .ok (iri, rest, st')
  | t :: _ => .error s!"expected IRI, got {repr t}"
  | [] => .error "unexpected end of Functional Syntax input (expected IRI)"

private theorem parseIRI_length_lt {ts rem : List Token} {st st' : ExpandState} {iri : IRI}
    (h : parseIRI ts st = .ok (iri, rem, st')) : rem.length < ts.length := by
  cases ts with
  | nil => simp [parseIRI] at h
  | cons t rest =>
    cases t <;> simp only [parseIRI] at h
    all_goals try cases h
    · simp
    · obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    · obtain ⟨⟨_, _⟩, _, h⟩ := except_bind_ok h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp

def parseIndividual (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (Individual × List Token × ExpandState) :=
  match ts with
  | .nodeID lid :: rest => .ok (.anonymous docId lid, rest, st)
  | _ => do
    let (iri, rest, st') ← parseIRI ts st
    .ok (.named iri, rest, st')

private theorem parseIndividual_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {ind : Individual}
    (h : parseIndividual docId ts st = .ok (ind, rem, st')) : rem.length < ts.length := by
  unfold parseIndividual at h
  split at h
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIRI_length_lt hp

def parseLiteral (ts : List Token) (st : ExpandState) :
    Except String (Literal × List Token × ExpandState) :=
  match ts with
  | .quotedStr raw :: .caret2 :: rest => do
    let (dt, rem, st') ← parseIRI rest st
    .ok (⟨raw, dt⟩, rem, st')
  | .quotedStr raw :: .langTag tag :: rest =>
    .ok (⟨raw ++ "@" ++ tag, "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"⟩, rest, st)
  | .quotedStr raw :: rest =>
    .ok (⟨raw, "http://www.w3.org/2001/XMLSchema#string"⟩, rest, st)
  | t :: _ => .error s!"expected string literal, got {repr t}"
  | [] => .error "unexpected end of Functional Syntax input (expected literal)"

private theorem parseLiteral_length_lt {ts rem : List Token} {st st' : ExpandState} {l : Literal}
    (h : parseLiteral ts st = .ok (l, rem, st')) : rem.length < ts.length := by
  unfold parseLiteral at h
  split at h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := parseIRI_length_lt hp; simp only [List.length_cons]; omega
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    simp only [List.length_cons]; omega
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · cases h
  · cases h

def parseObjProp (ts : List Token) (st : ExpandState) :
    Except String (ObjectProperty × List Token × ExpandState) :=
  match ts with
  | .keyword "ObjectInverseOf" :: .lparen :: rest => do
    let (r, rem, st') ← parseIRI rest st
    match rem with
    | .rparen :: rem' => .ok (.inverse r, rem', st')
    | t :: _ => .error s!"expected ')' after ObjectInverseOf, got {repr t}"
    | [] => .error "unexpected end of input (expected ')' after ObjectInverseOf)"
  | .keyword "ObjectInverseOf" :: _ => .error "expected '(' after ObjectInverseOf"
  | _ => do
    let (r, rem, st') ← parseIRI ts st
    .ok (.named r, rem, st')

private theorem parseObjProp_length_lt {ts rem : List Token} {st st' : ExpandState}
    {r : ObjectProperty} (h : parseObjProp ts st = .ok (r, rem, st')) : rem.length < ts.length := by
  unfold parseObjProp at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
    cases rem1 with
    | nil => cases h
    | cons t rem' =>
      cases t <;> simp only at h
      all_goals try cases h
      have hlt := parseIRI_length_lt hp
      simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIRI_length_lt hp

/-- Extension E3: skip a balanced sequence of terminals until the matching `')'` at `depth = 0`,
    leaving that closing `')'` at the head of the returned stream. -/
def skipBalancedLoop (depth : Nat) : List Token → Except String (List Token)
  | [] => .error "unterminated Annotation(...)"
  | .rparen :: rest =>
    if depth == 0 then .ok (.rparen :: rest)
    else skipBalancedLoop (depth - 1) rest
  | .lparen :: rest => skipBalancedLoop (depth + 1) rest
  | _ :: rest => skipBalancedLoop depth rest

private theorem skipBalancedLoop_length_le {depth : Nat} {ts rem : List Token}
    (h : skipBalancedLoop depth ts = .ok rem) : rem.length ≤ ts.length := by
  induction ts generalizing depth with
  | nil => simp [skipBalancedLoop] at h
  | cons t rest ih =>
    cases t <;> simp only [skipBalancedLoop] at h
    · exact Nat.le_succ_of_le (ih h)
    · split at h
      · injection h with heq; subst heq; exact Nat.le_refl _
      · exact Nat.le_succ_of_le (ih h)
    all_goals exact Nat.le_succ_of_le (ih h)

/-- Skip one `Annotation '(' <balanced> ')'` block (expecting `'('` at head). -/
def skipBalanced (ts : List Token) : Except String (List Token) :=
  match ts with
  | .lparen :: rest =>
    match skipBalancedLoop 0 rest with
    | .ok (.rparen :: rem) => .ok rem
    | .ok _ => .error "unterminated Annotation(...)"
    | .error e => .error e
  | t :: _ => .error s!"expected '(' after Annotation, got {repr t}"
  | [] => .error "unexpected end of input (expected '(' after Annotation)"

private theorem skipBalanced_length_lt {ts rem : List Token}
    (h : skipBalanced ts = .ok rem) : rem.length < ts.length := by
  cases ts with
  | nil => simp [skipBalanced] at h
  | cons t rest =>
    cases t <;> simp only [skipBalanced] at h
    · cases hs : skipBalancedLoop 0 rest with
      | error e => simp [hs] at h
      | ok r =>
        cases r with
        | nil => simp [hs] at h
        | cons t2 rem' =>
          cases t2 <;> simp [hs] at h
          subst h
          have hle := skipBalancedLoop_length_le hs
          simp only [List.length_cons] at hle ⊢; omega
    all_goals cases h

/-- Extension E3: skip zero or more `Annotation(...)` blocks (tail-recursive). -/
def skipAnnotations (ts : List Token) : Except String (List Token) :=
  match ts with
  | .keyword "Annotation" :: rest =>
    match hs : skipBalanced rest with
    | .error e => .error e
    | .ok rem =>
      have : rem.length < (Token.keyword "Annotation" :: rest).length := by
        have hlt := skipBalanced_length_lt hs
        simp only [List.length_cons]; omega
      skipAnnotations rem
  | _ => .ok ts
termination_by ts.length

private theorem skipAnnotations_length_le_aux (n : Nat) :
    ∀ {ts rem : List Token},
      ts.length ≤ n → skipAnnotations ts = .ok rem → rem.length ≤ ts.length := by
  induction n with
  | zero =>
    intro ts rem hlen h
    cases ts with
    | nil => simp [skipAnnotations] at h; subst h; exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ts rem hlen h
    unfold skipAnnotations at h
    split at h
    · rename_i rest
      split at h
      · cases h
      · rename_i rem1 hs
        have hlt := skipBalanced_length_lt hs
        have hle := ih (by simp only [List.length_cons] at hlen; omega) h
        simp only [List.length_cons]; omega
    · injection h with heq; subst heq; exact Nat.le_refl _

private theorem skipAnnotations_length_le {ts rem : List Token}
    (h : skipAnnotations ts = .ok rem) : rem.length ≤ ts.length :=
  skipAnnotations_length_le_aux ts.length (Nat.le_refl _) h

/-- Generic tail-recursive combinator parsing zero or more items until `')'`, consuming `')'`. -/
def parseManyUntilRParen {α : Type}
    (p : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length)
    (acc : List α) (ts : List Token) (st : ExpandState) :
    Except String (List α × List Token × ExpandState) :=
  match ts with
  | .rparen :: rest => .ok (acc.reverse, rest, st)
  | ts' =>
    match hp : p ts' st with
    | .error e => .error e
    | .ok (x, rem, st') =>
      have : rem.length < ts'.length := hdec ts' st x rem st' hp
      parseManyUntilRParen p hdec (x :: acc) rem st'
termination_by ts.length

private theorem parseManyUntilRParen_length_lt_aux {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    (n : Nat) :
    ∀ {acc xs : List α} {ts rem : List Token} {st st' : ExpandState},
      ts.length ≤ n → parseManyUntilRParen p hdec acc ts st = .ok (xs, rem, st') →
      rem.length < ts.length := by
  induction n with
  | zero =>
    intro acc xs ts rem st st' hlen h
    cases ts with
    | nil =>
      unfold parseManyUntilRParen at h
      split at h
      · cases h
      · rename_i x rem1 st1 hp
        have := hdec [] st x rem1 st1 hp; simp at this
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc xs ts rem st st' hlen h
    unfold parseManyUntilRParen at h
    split at h
    · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
    · split at h
      · cases h
      · rename_i x rem1 st1 hp
        have hlt := hdec _ st x rem1 st1 hp
        exact Nat.lt_trans (ih (by omega) h) hlt

private theorem parseManyUntilRParen_length_lt {α : Type}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {acc xs : List α} {ts rem : List Token} {st st' : ExpandState}
    (h : parseManyUntilRParen p hdec acc ts st = .ok (xs, rem, st')) : rem.length < ts.length :=
  parseManyUntilRParen_length_lt_aux ts.length (Nat.le_refl _) h

/-- Fold n-ary `DataIntersectionOf` (n ≥ 2) right-associatively into binary AST nodes. -/
def foldDataIntersection (d1 d2 : DataRange) : List DataRange → DataRange
  | [] => .intersection d1 d2
  | d3 :: rest => .intersection d1 (foldDataIntersection d2 d3 rest)

/-- Fold n-ary `DataUnionOf` (n ≥ 2) right-associatively into binary AST nodes. -/
def foldDataUnion (d1 d2 : DataRange) : List DataRange → DataRange
  | [] => .union d1 d2
  | d3 :: rest => .union d1 (foldDataUnion d2 d3 rest)

/-- Fold n-ary `ObjectIntersectionOf` (n ≥ 2) right-associatively into binary AST nodes. -/
def foldClassIntersection (c1 c2 : ClassExpr) : List ClassExpr → ClassExpr
  | [] => .intersection c1 c2
  | c3 :: rest => .intersection c1 (foldClassIntersection c2 c3 rest)

/-- Fold n-ary `ObjectUnionOf` (n ≥ 2) right-associatively into binary AST nodes. -/
def foldClassUnion (c1 c2 : ClassExpr) : List ClassExpr → ClassExpr
  | [] => .union c1 c2
  | c3 :: rest => .union c1 (foldClassUnion c2 c3 rest)

def parseFacetPair (ts : List Token) (st : ExpandState) :
    Except String (Facet × List Token × ExpandState) := do
  let (f, rem1, st1) ← parseIRI ts st
  let (b, rem2, st2) ← parseLiteral rem1 st1
  .ok (⟨f, b⟩, rem2, st2)

private theorem parseFacetPair_length_lt {ts rem : List Token} {st st' : ExpandState} {f : Facet}
    (h : parseFacetPair ts st = .ok (f, rem, st')) : rem.length < ts.length := by
  obtain ⟨⟨_, rem1, st1⟩, h1, h⟩ := except_bind_ok h
  obtain ⟨⟨_, rem2, st2⟩, h2, h⟩ := except_bind_ok h
  injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
  exact Nat.lt_trans (parseLiteral_length_lt h2) (parseIRI_length_lt h1)

mutual
  /-- Total W3C §7 `DataRange` parser enforcing minimum arities (Item D #10). -/
  def parseDataRangeCore (ts : List Token) (st : ExpandState) :
      Except String (DataRange × { rem : List Token // rem.length < ts.length } × ExpandState) :=
    match ts with
    | .keyword "DataIntersectionOf" :: .lparen :: rest =>
      match parseDataRangeCore rest st with
      | .error e => .error e
      | .ok (d1, ⟨rem1, h1⟩, st1) =>
        match parseDataRangeCore rem1 st1 with
        | .error e => .error e
        | .ok (d2, ⟨rem2, h2⟩, st2) =>
          match parseDataRangesLoop (rest.length + 2) [] rem2 (by omega) st2 with
          | .error e => .error e
          | .ok (ds, ⟨rem3, h3⟩, st3) =>
            .ok (foldDataIntersection d1 d2 ds, ⟨rem3, by simp only [List.length_cons]; omega⟩, st3)
    | .keyword "DataIntersectionOf" :: _ => .error "expected '(' after DataIntersectionOf"
    | .keyword "DataUnionOf" :: .lparen :: rest =>
      match parseDataRangeCore rest st with
      | .error e => .error e
      | .ok (d1, ⟨rem1, h1⟩, st1) =>
        match parseDataRangeCore rem1 st1 with
        | .error e => .error e
        | .ok (d2, ⟨rem2, h2⟩, st2) =>
          match parseDataRangesLoop (rest.length + 2) [] rem2 (by omega) st2 with
          | .error e => .error e
          | .ok (ds, ⟨rem3, h3⟩, st3) =>
            .ok (foldDataUnion d1 d2 ds, ⟨rem3, by simp only [List.length_cons]; omega⟩, st3)
    | .keyword "DataUnionOf" :: _ => .error "expected '(' after DataUnionOf"
    | .keyword "DataComplementOf" :: .lparen :: rest =>
      match parseDataRangeCore rest st with
      | .error e => .error e
      | .ok (d, ⟨rem1, h1⟩, st1) =>
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.complement d, ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | t :: _, _ => .error s!"expected ')' after DataComplementOf, got {repr t}"
        | [], _ => .error "unexpected end of input (expected ')' after DataComplementOf)"
    | .keyword "DataComplementOf" :: _ => .error "expected '(' after DataComplementOf"
    | .keyword "DataOneOf" :: .lparen :: rest =>
      match hl1 : parseLiteral rest st with
      | .error e => .error e
      | .ok (l1, rem1, st1) =>
        match hm : parseManyUntilRParen parseLiteral (fun _ _ _ _ _ => parseLiteral_length_lt)
            [] rem1 st1 with
        | .error e => .error e
        | .ok (ls, rem2, st2) =>
          have hlt : rem2.length < (Token.keyword "DataOneOf" :: .lparen :: rest).length := by
            have h1 := parseLiteral_length_lt hl1
            have h2 := parseManyUntilRParen_length_lt hm
            simp only [List.length_cons]; omega
          .ok (.oneOf (l1 :: ls), ⟨rem2, hlt⟩, st2)
    | .keyword "DataOneOf" :: _ => .error "expected '(' after DataOneOf"
    | .keyword "DatatypeRestriction" :: .lparen :: rest =>
      match hdt : parseIRI rest st with
      | .error e => .error e
      | .ok (dt, rem1, st1) =>
        match hf1 : parseFacetPair rem1 st1 with
        | .error e => .error e
        | .ok (f1, rem2, st2) =>
          match hm : parseManyUntilRParen parseFacetPair (fun _ _ _ _ _ => parseFacetPair_length_lt)
              [] rem2 st2 with
          | .error e => .error e
          | .ok (fs, rem3, st3) =>
            have hlt : rem3.length <
                (Token.keyword "DatatypeRestriction" :: .lparen :: rest).length := by
              have h1 := parseIRI_length_lt hdt
              have h2 := parseFacetPair_length_lt hf1
              have h3 := parseManyUntilRParen_length_lt hm
              simp only [List.length_cons]; omega
            .ok (.restriction dt (f1 :: fs), ⟨rem3, hlt⟩, st3)
    | .keyword "DatatypeRestriction" :: _ => .error "expected '(' after DatatypeRestriction"
    | ts' =>
      match hi : parseIRI ts' st with
      | .error e => .error e
      | .ok (dt, rem, st') => .ok (.datatype dt, ⟨rem, parseIRI_length_lt hi⟩, st')
  termination_by (ts.length, 0)

  /-- Tail-recursive loop reading zero or more `DataRange`s until `')'` (consuming `')'`). -/
  def parseDataRangesLoop (bound : Nat) (acc : List DataRange) (ts : List Token)
      (hb : ts.length ≤ bound) (st : ExpandState) :
      Except String (List DataRange × { rem : List Token // rem.length < bound } × ExpandState) :=
    match ts, hb with
    | .rparen :: rest, hb =>
      .ok (acc.reverse, ⟨rest, by simp only [List.length_cons] at hb; omega⟩, st)
    | ts, hb =>
      match parseDataRangeCore ts st with
      | .error e => .error e
      | .ok (d, ⟨rem, hlt⟩, st') =>
        parseDataRangesLoop bound (d :: acc) rem (by omega) st'
  termination_by (ts.length, 1)
end

def parseDataRange (ts : List Token) (st : ExpandState) :
    Except String (DataRange × List Token × ExpandState) :=
  match parseDataRangeCore ts st with
  | .error e => .error e
  | .ok (d, ⟨rem, _⟩, st') => .ok (d, rem, st')

private theorem parseDataRange_length_lt {ts rem : List Token} {st st' : ExpandState}
    {d : DataRange} (h : parseDataRange ts st = .ok (d, rem, st')) : rem.length < ts.length := by
  simp only [parseDataRange] at h
  cases hc : parseDataRangeCore ts st with
  | error e => simp [hc] at h
  | ok res =>
    obtain ⟨d', ⟨rem', hlt⟩, st1⟩ := res
    simp [hc] at h
    rcases h with ⟨_, rfl, _⟩
    exact hlt

mutual
  /-- Total W3C §8 `ClassExpression` parser enforcing minimum arities (Item D #10). -/
  def parseClassExprCore (docId : String) (ts : List Token) (st : ExpandState) :
      Except String (ClassExpr × { rem : List Token // rem.length < ts.length } × ExpandState) :=
    match ts with
    | .keyword "ObjectIntersectionOf" :: .lparen :: rest =>
      match parseClassExprCore docId rest st with
      | .error e => .error e
      | .ok (c1, ⟨rem1, h1⟩, st1) =>
        match parseClassExprCore docId rem1 st1 with
        | .error e => .error e
        | .ok (c2, ⟨rem2, h2⟩, st2) =>
          match parseClassExprsLoop docId (rest.length + 2) [] rem2 (by omega) st2 with
          | .error e => .error e
          | .ok (cs, ⟨rem3, h3⟩, st3) =>
            .ok (foldClassIntersection c1 c2 cs,
              ⟨rem3, by simp only [List.length_cons]; omega⟩, st3)
    | .keyword "ObjectIntersectionOf" :: _ => .error "expected '(' after ObjectIntersectionOf"
    | .keyword "ObjectUnionOf" :: .lparen :: rest =>
      match parseClassExprCore docId rest st with
      | .error e => .error e
      | .ok (c1, ⟨rem1, h1⟩, st1) =>
        match parseClassExprCore docId rem1 st1 with
        | .error e => .error e
        | .ok (c2, ⟨rem2, h2⟩, st2) =>
          match parseClassExprsLoop docId (rest.length + 2) [] rem2 (by omega) st2 with
          | .error e => .error e
          | .ok (cs, ⟨rem3, h3⟩, st3) =>
            .ok (foldClassUnion c1 c2 cs, ⟨rem3, by simp only [List.length_cons]; omega⟩, st3)
    | .keyword "ObjectUnionOf" :: _ => .error "expected '(' after ObjectUnionOf"
    | .keyword "ObjectComplementOf" :: .lparen :: rest =>
      match parseClassExprCore docId rest st with
      | .error e => .error e
      | .ok (c, ⟨rem1, h1⟩, st1) =>
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.complement c, ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | t :: _, _ => .error s!"expected ')' after ObjectComplementOf, got {repr t}"
        | [], _ => .error "unexpected end of input (expected ')' after ObjectComplementOf)"
    | .keyword "ObjectComplementOf" :: _ => .error "expected '(' after ObjectComplementOf"
    | .keyword "ObjectOneOf" :: .lparen :: rest =>
      match ha1 : parseIndividual docId rest st with
      | .error e => .error e
      | .ok (a1, rem1, st1) =>
        match hm : parseManyUntilRParen (parseIndividual docId)
            (fun _ _ _ _ _ => parseIndividual_length_lt) [] rem1 st1 with
        | .error e => .error e
        | .ok (inds, rem2, st2) =>
          have hlt : rem2.length < (Token.keyword "ObjectOneOf" :: .lparen :: rest).length := by
            have h1 := parseIndividual_length_lt ha1
            have h2 := parseManyUntilRParen_length_lt hm
            simp only [List.length_cons]; omega
          .ok (.oneOf (a1 :: inds), ⟨rem2, hlt⟩, st2)
    | .keyword "ObjectOneOf" :: _ => .error "expected '(' after ObjectOneOf"
    | .keyword "ObjectSomeValuesFrom" :: .lparen :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseObjProp_length_lt hr
        match parseClassExprCore docId rem1 st1 with
        | .error e => .error e
        | .ok (c, ⟨rem2, h2⟩, st2) =>
          match rem2, h2 with
          | .rparen :: rem3, h2 =>
            .ok (.objectSome r c, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
          | t :: _, _ => .error s!"expected ')' after ObjectSomeValuesFrom, got {repr t}"
          | [], _ => .error "unexpected end of input (expected ')' after ObjectSomeValuesFrom)"
    | .keyword "ObjectSomeValuesFrom" :: _ => .error "expected '(' after ObjectSomeValuesFrom"
    | .keyword "ObjectAllValuesFrom" :: .lparen :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseObjProp_length_lt hr
        match parseClassExprCore docId rem1 st1 with
        | .error e => .error e
        | .ok (c, ⟨rem2, h2⟩, st2) =>
          match rem2, h2 with
          | .rparen :: rem3, h2 =>
            .ok (.objectAll r c, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
          | t :: _, _ => .error s!"expected ')' after ObjectAllValuesFrom, got {repr t}"
          | [], _ => .error "unexpected end of input (expected ')' after ObjectAllValuesFrom)"
    | .keyword "ObjectAllValuesFrom" :: _ => .error "expected '(' after ObjectAllValuesFrom"
    | .keyword "ObjectHasValue" :: .lparen :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        match ha : parseIndividual docId rem1 st1 with
        | .error e => .error e
        | .ok (a, rem2, st2) =>
          have h1 := parseObjProp_length_lt hr
          have h2 := parseIndividual_length_lt ha
          match rem2, h2 with
          | .rparen :: rem3, h2 =>
            .ok (.objectValue r a, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
          | t :: _, _ => .error s!"expected ')' after ObjectHasValue, got {repr t}"
          | [], _ => .error "unexpected end of input (expected ')' after ObjectHasValue)"
    | .keyword "ObjectHasValue" :: _ => .error "expected '(' after ObjectHasValue"
    | .keyword "ObjectHasSelf" :: .lparen :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        have h1 := parseObjProp_length_lt hr
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.objectSelf r, ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | t :: _, _ => .error s!"expected ')' after ObjectHasSelf, got {repr t}"
        | [], _ => .error "unexpected end of input (expected ')' after ObjectHasSelf)"
    | .keyword "ObjectHasSelf" :: _ => .error "expected '(' after ObjectHasSelf"
    | .keyword "ObjectMinCardinality" :: .lparen :: .nat n :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseObjProp_length_lt hr
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.objectMin n r (.named thing),
            ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | rem1, h1 =>
          match parseClassExprCore docId rem1 st1 with
          | .error e => .error e
          | .ok (c, ⟨rem2, h2⟩, st2) =>
            match rem2, h2 with
            | .rparen :: rem3, h2 =>
              .ok (.objectMin n r c, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
            | t :: _, _ => .error s!"expected ')' after ObjectMinCardinality, got {repr t}"
            | [], _ => .error "unexpected end of input (expected ')' after ObjectMinCardinality)"
    | .keyword "ObjectMinCardinality" :: _ =>
      .error "expected '( <nonNegativeInteger>' after ObjectMinCardinality"
    | .keyword "ObjectMaxCardinality" :: .lparen :: .nat n :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseObjProp_length_lt hr
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.objectMax n r (.named thing),
            ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | rem1, h1 =>
          match parseClassExprCore docId rem1 st1 with
          | .error e => .error e
          | .ok (c, ⟨rem2, h2⟩, st2) =>
            match rem2, h2 with
            | .rparen :: rem3, h2 =>
              .ok (.objectMax n r c, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
            | t :: _, _ => .error s!"expected ')' after ObjectMaxCardinality, got {repr t}"
            | [], _ => .error "unexpected end of input (expected ')' after ObjectMaxCardinality)"
    | .keyword "ObjectMaxCardinality" :: _ =>
      .error "expected '( <nonNegativeInteger>' after ObjectMaxCardinality"
    | .keyword "ObjectExactCardinality" :: .lparen :: .nat n :: rest =>
      match hr : parseObjProp rest st with
      | .error e => .error e
      | .ok (r, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseObjProp_length_lt hr
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.objectExact n r (.named thing),
            ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | rem1, h1 =>
          match parseClassExprCore docId rem1 st1 with
          | .error e => .error e
          | .ok (c, ⟨rem2, h2⟩, st2) =>
            match rem2, h2 with
            | .rparen :: rem3, h2 =>
              .ok (.objectExact n r c, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
            | t :: _, _ => .error s!"expected ')' after ObjectExactCardinality, got {repr t}"
            | [], _ => .error "unexpected end of input (expected ')' after ObjectExactCardinality)"
    | .keyword "ObjectExactCardinality" :: _ =>
      .error "expected '( <nonNegativeInteger>' after ObjectExactCardinality"
    | .keyword "DataSomeValuesFrom" :: .lparen :: rest =>
      match hp : parseIRI rest st with
      | .error e => .error e
      | .ok (dp, rem1, st1) =>
        match hd : parseDataRange rem1 st1 with
        | .error e => .error e
        | .ok (d, rem2, st2) =>
          have h1 := parseIRI_length_lt hp
          have h2 := parseDataRange_length_lt hd
          match rem2, h2 with
          | .rparen :: rem3, h2 =>
            .ok (.dataSome dp d, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
          | t :: _, _ => .error s!"expected ')' after DataSomeValuesFrom, got {repr t}"
          | [], _ => .error "unexpected end of input (expected ')' after DataSomeValuesFrom)"
    | .keyword "DataSomeValuesFrom" :: _ => .error "expected '(' after DataSomeValuesFrom"
    | .keyword "DataAllValuesFrom" :: .lparen :: rest =>
      match hp : parseIRI rest st with
      | .error e => .error e
      | .ok (dp, rem1, st1) =>
        match hd : parseDataRange rem1 st1 with
        | .error e => .error e
        | .ok (d, rem2, st2) =>
          have h1 := parseIRI_length_lt hp
          have h2 := parseDataRange_length_lt hd
          match rem2, h2 with
          | .rparen :: rem3, h2 =>
            .ok (.dataAll dp d, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
          | t :: _, _ => .error s!"expected ')' after DataAllValuesFrom, got {repr t}"
          | [], _ => .error "unexpected end of input (expected ')' after DataAllValuesFrom)"
    | .keyword "DataAllValuesFrom" :: _ => .error "expected '(' after DataAllValuesFrom"
    | .keyword "DataHasValue" :: .lparen :: rest =>
      match hp : parseIRI rest st with
      | .error e => .error e
      | .ok (dp, rem1, st1) =>
        match hl : parseLiteral rem1 st1 with
        | .error e => .error e
        | .ok (l, rem2, st2) =>
          have h1 := parseIRI_length_lt hp
          have h2 := parseLiteral_length_lt hl
          match rem2, h2 with
          | .rparen :: rem3, h2 =>
            .ok (.dataValue dp l, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
          | t :: _, _ => .error s!"expected ')' after DataHasValue, got {repr t}"
          | [], _ => .error "unexpected end of input (expected ')' after DataHasValue)"
    | .keyword "DataHasValue" :: _ => .error "expected '(' after DataHasValue"
    | .keyword "DataMinCardinality" :: .lparen :: .nat n :: rest =>
      match hp : parseIRI rest st with
      | .error e => .error e
      | .ok (dp, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseIRI_length_lt hp
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.dataMin n dp (.datatype literalDatatype),
            ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | rem1, h1 =>
          match hd : parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d, rem2, st2) =>
            have h2 := parseDataRange_length_lt hd
            match rem2, h2 with
            | .rparen :: rem3, h2 =>
              .ok (.dataMin n dp d, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
            | t :: _, _ => .error s!"expected ')' after DataMinCardinality, got {repr t}"
            | [], _ => .error "unexpected end of input (expected ')' after DataMinCardinality)"
    | .keyword "DataMinCardinality" :: _ =>
      .error "expected '( <nonNegativeInteger>' after DataMinCardinality"
    | .keyword "DataMaxCardinality" :: .lparen :: .nat n :: rest =>
      match hp : parseIRI rest st with
      | .error e => .error e
      | .ok (dp, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseIRI_length_lt hp
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.dataMax n dp (.datatype literalDatatype),
            ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | rem1, h1 =>
          match hd : parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d, rem2, st2) =>
            have h2 := parseDataRange_length_lt hd
            match rem2, h2 with
            | .rparen :: rem3, h2 =>
              .ok (.dataMax n dp d, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
            | t :: _, _ => .error s!"expected ')' after DataMaxCardinality, got {repr t}"
            | [], _ => .error "unexpected end of input (expected ')' after DataMaxCardinality)"
    | .keyword "DataMaxCardinality" :: _ =>
      .error "expected '( <nonNegativeInteger>' after DataMaxCardinality"
    | .keyword "DataExactCardinality" :: .lparen :: .nat n :: rest =>
      match hp : parseIRI rest st with
      | .error e => .error e
      | .ok (dp, rem1, st1) =>
        have h1 : rem1.length < rest.length := parseIRI_length_lt hp
        match rem1, h1 with
        | .rparen :: rem2, h1 =>
          .ok (.dataExact n dp (.datatype literalDatatype),
            ⟨rem2, by simp only [List.length_cons] at h1 ⊢; omega⟩, st1)
        | rem1, h1 =>
          match hd : parseDataRange rem1 st1 with
          | .error e => .error e
          | .ok (d, rem2, st2) =>
            have h2 := parseDataRange_length_lt hd
            match rem2, h2 with
            | .rparen :: rem3, h2 =>
              .ok (.dataExact n dp d, ⟨rem3, by simp only [List.length_cons] at h2 ⊢; omega⟩, st2)
            | t :: _, _ => .error s!"expected ')' after DataExactCardinality, got {repr t}"
            | [], _ => .error "unexpected end of input (expected ')' after DataExactCardinality)"
    | .keyword "DataExactCardinality" :: _ =>
      .error "expected '( <nonNegativeInteger>' after DataExactCardinality"
    | ts' =>
      match hi : parseIRI ts' st with
      | .error e => .error e
      | .ok (c, rem, st') => .ok (.named c, ⟨rem, parseIRI_length_lt hi⟩, st')
  termination_by (ts.length, 0)

  /-- Tail-recursive loop reading zero or more `ClassExpr`s until `')'` (consuming `')'`). -/
  def parseClassExprsLoop (docId : String) (bound : Nat) (acc : List ClassExpr) (ts : List Token)
      (hb : ts.length ≤ bound) (st : ExpandState) :
      Except String (List ClassExpr × { rem : List Token // rem.length < bound } × ExpandState) :=
    match ts, hb with
    | .rparen :: rest, hb =>
      .ok (acc.reverse, ⟨rest, by simp only [List.length_cons] at hb; omega⟩, st)
    | ts, hb =>
      match parseClassExprCore docId ts st with
      | .error e => .error e
      | .ok (c, ⟨rem, hlt⟩, st') =>
        parseClassExprsLoop docId bound (c :: acc) rem (by omega) st'
  termination_by (ts.length, 1)
end

def parseClassExpr (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (ClassExpr × List Token × ExpandState) :=
  match parseClassExprCore docId ts st with
  | .error e => .error e
  | .ok (c, ⟨rem, _⟩, st') => .ok (c, rem, st')

private theorem parseClassExpr_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {c : ClassExpr}
    (h : parseClassExpr docId ts st = .ok (c, rem, st')) : rem.length < ts.length := by
  simp only [parseClassExpr] at h
  cases hc : parseClassExprCore docId ts st with
  | error e => simp [hc] at h
  | ok res =>
    obtain ⟨c', ⟨rem', hlt⟩, st1⟩ := res
    simp [hc] at h
    rcases h with ⟨_, rfl, _⟩
    exact hlt

/-- W3C OWL 2 §5 entity declaration kinds. -/
inductive EntityKind where
  | cls
  | datatype
  | objectProperty
  | dataProperty
  | annotationProperty
  | namedIndividual
  deriving DecidableEq, Repr

/-- W3C OWL 2 §5.8 `Declaration(Entity)` axiom. -/
structure EntityDecl where
  kind : EntityKind
  iri : IRI
  deriving DecidableEq, Repr

/-- W3C OWL 2 §10.2.1 annotation subject (IRI or document-scoped anonymous individual). -/
inductive AnnotationSubject where
  | iri (v : IRI)
  | anonymous (docId localId : String)
  deriving DecidableEq, Repr

/-- W3C OWL 2 §10.2.1 annotation value (IRI, anonymous individual, or literal). -/
inductive AnnotationValue where
  | iri (v : IRI)
  | anonymous (docId localId : String)
  | literal (l : Literal)
  deriving DecidableEq, Repr

/-- W3C OWL 2 §10.2 annotation axioms (semantically inert under Direct Semantics,
    retained in `ParsedDocument` for §5.8.2 typing and punning validation). -/
inductive AnnotationAxiom where
  | assertion (prop : IRI) (subj : AnnotationSubject) (val : AnnotationValue)
  | subProperty (sub sup : IRI)
  | domain (prop dom : IRI)
  | range (prop rng : IRI)
  deriving DecidableEq, Repr

def parseAnnotationSubject (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (AnnotationSubject × List Token × ExpandState) :=
  match ts with
  | .nodeID lid :: rest => .ok (.anonymous docId lid, rest, st)
  | _ => do
    let (v, rem, st') ← parseIRI ts st
    .ok (.iri v, rem, st')

private theorem parseAnnotationSubject_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {s : AnnotationSubject}
    (h : parseAnnotationSubject docId ts st = .ok (s, rem, st')) : rem.length < ts.length := by
  unfold parseAnnotationSubject at h
  split at h
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIRI_length_lt hp

def parseAnnotationValue (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (AnnotationValue × List Token × ExpandState) :=
  match ts with
  | .nodeID lid :: rest => .ok (.anonymous docId lid, rest, st)
  | .quotedStr _ :: _ => do
    let (l, rem, st') ← parseLiteral ts st
    .ok (.literal l, rem, st')
  | _ => do
    let (v, rem, st') ← parseIRI ts st
    .ok (.iri v, rem, st')

private theorem parseAnnotationValue_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {v : AnnotationValue}
    (h : parseAnnotationValue docId ts st = .ok (v, rem, st')) : rem.length < ts.length := by
  unfold parseAnnotationValue at h
  split at h
  · injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr; simp
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseLiteral_length_lt hp
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIRI_length_lt hp

def entityKindOfKeyword : String → Option EntityKind
  | "Class" => some .cls
  | "Datatype" => some .datatype
  | "ObjectProperty" => some .objectProperty
  | "DataProperty" => some .dataProperty
  | "AnnotationProperty" => some .annotationProperty
  | "NamedIndividual" => some .namedIndividual
  | _ => none

def parseEntity (ts : List Token) (st : ExpandState) :
    Except String (EntityDecl × List Token × ExpandState) :=
  match ts with
  | .keyword k :: .lparen :: rest =>
    match entityKindOfKeyword k with
    | none => .error s!"expected entity kind in Declaration, got '{k}'"
    | some kind => do
      let (iri, rem1, st1) ← parseIRI rest st
      match rem1 with
      | .rparen :: rem2 => .ok (⟨kind, iri⟩, rem2, st1)
      | t :: _ => .error s!"expected ')' after {k}(...), got {repr t}"
      | [] => .error s!"unexpected end of input (expected ')' after {k})"
  | t :: _ => .error s!"expected entity declaration kind, got {repr t}"
  | [] => .error "unexpected end of input (expected entity declaration kind)"

private theorem parseEntity_length_lt {ts rem : List Token} {st st' : ExpandState}
    {d : EntityDecl} (h : parseEntity ts st = .ok (d, rem, st')) : rem.length < ts.length := by
  unfold parseEntity at h
  split at h
  · split at h
    · cases h
    · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
      cases rem1 with
      | nil => cases h
      | cons t rem2 =>
        cases t <;> simp only at h
        all_goals try cases h
        have hlt := parseIRI_length_lt hp
        simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · cases h

def parseSWRLIArg (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (SWRL.IArg × List Token × ExpandState) :=
  match ts with
  | .keyword "Variable" :: .lparen :: rest => do
    let (v, rem1, st1) ← parseIRI rest st
    match rem1 with
    | .rparen :: rem2 => .ok (.var v, rem2, st1)
    | t :: _ => .error s!"expected ')' after Variable, got {repr t}"
    | [] => .error "unexpected end of input (expected ')' after Variable)"
  | .keyword "Variable" :: _ => .error "expected '(' after Variable"
  | _ => do
    let (a, rem, st') ← parseIndividual docId ts st
    .ok (.ind a, rem, st')

private theorem parseSWRLIArg_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.IArg}
    (h : parseSWRLIArg docId ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold parseSWRLIArg at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
    cases rem1 with
    | nil => cases h
    | cons t rem2 =>
      cases t <;> simp at h
      rcases h with ⟨_, rfl, _⟩
      have hlt := parseIRI_length_lt hp
      simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseIndividual_length_lt hp

def parseSWRLDArg (ts : List Token) (st : ExpandState) :
    Except String (SWRL.DArg × List Token × ExpandState) :=
  match ts with
  | .keyword "Variable" :: .lparen :: rest => do
    let (v, rem1, st1) ← parseIRI rest st
    match rem1 with
    | .rparen :: rem2 => .ok (.var v, rem2, st1)
    | t :: _ => .error s!"expected ')' after Variable, got {repr t}"
    | [] => .error "unexpected end of input (expected ')' after Variable)"
  | .keyword "Variable" :: _ => .error "expected '(' after Variable"
  | _ => do
    let (l, rem, st') ← parseLiteral ts st
    .ok (.lit l, rem, st')

private theorem parseSWRLDArg_length_lt {ts rem : List Token} {st st' : ExpandState}
    {a : SWRL.DArg} (h : parseSWRLDArg ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold parseSWRLDArg at h
  split at h
  · obtain ⟨⟨_, rem1, _⟩, hp, h⟩ := except_bind_ok h
    cases rem1 with
    | nil => cases h
    | cons t rem2 =>
      cases t <;> simp at h
      rcases h with ⟨_, rfl, _⟩
      have hlt := parseIRI_length_lt hp
      simp only [List.length_cons] at hlt ⊢; omega
  · cases h
  · obtain ⟨⟨_, _, _⟩, hp, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    exact parseLiteral_length_lt hp

def expectRParenTok (ctx : String) : List Token → Except String (List Token)
  | .rparen :: rest => .ok rest
  | t :: _ => .error s!"expected ')' after {ctx}, got {repr t}"
  | [] => .error s!"unexpected end of input (expected ')' after {ctx})"

private theorem expectRParenTok_length_lt {ctx : String} {ts rem : List Token}
    (h : expectRParenTok ctx ts = .ok rem) : rem.length < ts.length := by
  cases ts with
  | nil => simp [expectRParenTok] at h
  | cons t rest =>
    cases t <;> simp [expectRParenTok] at h
    subst h; simp

def parseSWRLAtom (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (SWRL.SWRLAtom × List Token × ExpandState) :=
  match ts with
  | .keyword "ClassAtom" :: .lparen :: rest => do
    let (c, rem1, st1) ← parseClassExpr docId rest st
    let (a, rem2, st2) ← parseSWRLIArg docId rem1 st1
    let rem3 ← expectRParenTok "ClassAtom" rem2
    .ok (.classAtom c a, rem3, st2)
  | .keyword "DataRangeAtom" :: .lparen :: rest => do
    let (dr, rem1, st1) ← parseDataRange rest st
    let (a, rem2, st2) ← parseSWRLDArg rem1 st1
    let rem3 ← expectRParenTok "DataRangeAtom" rem2
    .ok (.dataRangeAtom dr a, rem3, st2)
  | .keyword "ObjectPropertyAtom" :: .lparen :: rest => do
    let (r, rem1, st1) ← parseObjProp rest st
    let (a1, rem2, st2) ← parseSWRLIArg docId rem1 st1
    let (a2, rem3, st3) ← parseSWRLIArg docId rem2 st2
    let rem4 ← expectRParenTok "ObjectPropertyAtom" rem3
    .ok (.objectPropertyAtom r a1 a2, rem4, st3)
  | .keyword "DataPropertyAtom" :: .lparen :: rest => do
    let (p, rem1, st1) ← parseIRI rest st
    let (a1, rem2, st2) ← parseSWRLIArg docId rem1 st1
    let (a2, rem3, st3) ← parseSWRLDArg rem2 st2
    let rem4 ← expectRParenTok "DataPropertyAtom" rem3
    .ok (.dataPropertyAtom p a1 a2, rem4, st3)
  | .keyword "SameIndividualAtom" :: .lparen :: rest => do
    let (a1, rem1, st1) ← parseSWRLIArg docId rest st
    let (a2, rem2, st2) ← parseSWRLIArg docId rem1 st1
    let rem3 ← expectRParenTok "SameIndividualAtom" rem2
    .ok (.sameIndividualAtom a1 a2, rem3, st2)
  | .keyword "DifferentIndividualsAtom" :: .lparen :: rest => do
    let (a1, rem1, st1) ← parseSWRLIArg docId rest st
    let (a2, rem2, st2) ← parseSWRLIArg docId rem1 st1
    let rem3 ← expectRParenTok "DifferentIndividualsAtom" rem2
    .ok (.differentIndividualsAtom a1 a2, rem3, st2)
  | .keyword "BuiltInAtom" :: .lparen :: rest => do
    let (b, rem1, st1) ← parseIRI rest st
    let (args, rem2, st2) ←
      parseManyUntilRParen parseSWRLDArg (fun _ _ _ _ _ => parseSWRLDArg_length_lt) [] rem1 st1
    .ok (.builtinAtom b args, rem2, st2)
  | .keyword kw :: _ => .error s!"unsupported SWRL atom keyword: {kw}"
  | t :: _ => .error s!"expected SWRL atom keyword, got {repr t}"
  | [] => .error "unexpected end of input (expected SWRL atom)"

private theorem parseSWRLAtom_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {a : SWRL.SWRLAtom}
    (h : parseSWRLAtom docId ts st = .ok (a, rem, st')) : rem.length < ts.length := by
  unfold parseSWRLAtom at h
  split at h
  all_goals try cases h
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h; simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseClassExpr_length_lt h1; have := parseSWRLIArg_length_lt h2
    have := expectRParenTok_length_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h; simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseDataRange_length_lt h1; have := parseSWRLDArg_length_lt h2
    have := expectRParenTok_length_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
    simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseObjProp_length_lt h1; have := parseSWRLIArg_length_lt h2
    have := parseSWRLIArg_length_lt h3; have := expectRParenTok_length_lt h4
    simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
    simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseIRI_length_lt h1; have := parseSWRLIArg_length_lt h2
    have := parseSWRLDArg_length_lt h3; have := expectRParenTok_length_lt h4
    simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h; simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseSWRLIArg_length_lt h1; have := parseSWRLIArg_length_lt h2
    have := expectRParenTok_length_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    obtain ⟨_, h3, h⟩ := except_bind_ok h; simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseSWRLIArg_length_lt h1; have := parseSWRLIArg_length_lt h2
    have := expectRParenTok_length_lt h3; simp only [List.length_cons]; omega
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
    simp at h; rcases h with ⟨_, rfl, _⟩
    have := parseIRI_length_lt h1; have := parseManyUntilRParen_length_lt h2
    simp only [List.length_cons]; omega

def expectKwLParen (kw : String) : List Token → Except String (List Token)
  | .keyword k :: .lparen :: rest =>
    if k == kw then .ok rest else .error s!"expected '{kw}(' in Functional Syntax"
  | _ => .error s!"expected '{kw}(' in Functional Syntax"

private theorem expectKwLParen_length_lt {kw : String} {ts rem : List Token}
    (h : expectKwLParen kw ts = .ok rem) : rem.length < ts.length := by
  cases ts with
  | nil => simp [expectKwLParen] at h
  | cons t1 rest1 =>
    cases rest1 with
    | nil => cases t1 <;> simp [expectKwLParen] at h
    | cons t2 rest2 =>
      cases t1 <;> cases t2 <;> simp only [expectKwLParen] at h
      all_goals try cases h
      split at h
      · injection h with hr; subst hr; simp only [List.length_cons]; omega
      · cases h

def parseSWRLRuleBody (docId : String) (rest : List Token) (st : ExpandState) :
    Except String (SWRL.SWRLRule × List Token × ExpandState) := do
  let rem0 ← skipAnnotations rest
  let rem1 ← expectKwLParen "Body" rem0
  let (body, rem2, st1) ← parseManyUntilRParen (parseSWRLAtom docId)
    (fun _ _ _ _ _ => parseSWRLAtom_length_lt) [] rem1 st
  let rem3 ← expectKwLParen "Head" rem2
  let (head, rem4, st2) ← parseManyUntilRParen (parseSWRLAtom docId)
    (fun _ _ _ _ _ => parseSWRLAtom_length_lt) [] rem3 st1
  let rem5 ← expectRParenTok "DLSafeRule" rem4
  .ok ({ body, head }, rem5, st2)

private theorem parseSWRLRuleBody_length_lt {docId : String} {rest rem : List Token}
    {st st' : ExpandState} {r : SWRL.SWRLRule}
    (h : parseSWRLRuleBody docId rest st = .ok (r, rem, st')) : rem.length < rest.length := by
  obtain ⟨rem0, h0, h⟩ := except_bind_ok h
  obtain ⟨rem1, h1, h⟩ := except_bind_ok h
  obtain ⟨⟨_, rem2, _⟩, h2, h⟩ := except_bind_ok h
  obtain ⟨rem3, h3, h⟩ := except_bind_ok h
  obtain ⟨⟨_, rem4, _⟩, h4, h⟩ := except_bind_ok h
  obtain ⟨rem5, h5, h⟩ := except_bind_ok h
  injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
  have := skipAnnotations_length_le h0
  have := expectKwLParen_length_lt h1
  have := parseManyUntilRParen_length_lt h2
  have := expectKwLParen_length_lt h3
  have := parseManyUntilRParen_length_lt h4
  have := expectRParenTok_length_lt h5
  omega

/-- Parse at least two `p` items until `')'` (consuming `')'`), enforcing W3C §13.2 arity ≥ 2. -/
def parseAtLeastTwo {α : Type} (ctx : String)
    (p : List Token → ExpandState → Except String (α × List Token × ExpandState))
    (hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length)
    (ts : List Token) (st : ExpandState) :
    Except String (List α × List Token × ExpandState) :=
  match ts with
  | .rparen :: _ => .error s!"{ctx} requires at least 2 arguments"
  | _ => do
    let (x1, rem1, st1) ← p ts st
    match rem1 with
    | .rparen :: _ => .error s!"{ctx} requires at least 2 arguments"
    | _ =>
      let (x2, rem2, st2) ← p rem1 st1
      let (xs, rem3, st3) ← parseManyUntilRParen p hdec [] rem2 st2
      .ok (x1 :: x2 :: xs, rem3, st3)

private theorem parseAtLeastTwo_length_lt {α : Type} {ctx : String}
    {p : List Token → ExpandState → Except String (α × List Token × ExpandState)}
    {hdec : ∀ ts st a rem st', p ts st = .ok (a, rem, st') → rem.length < ts.length}
    {ts rem : List Token} {st st' : ExpandState} {xs : List α}
    (h : parseAtLeastTwo ctx p hdec ts st = .ok (xs, rem, st')) : rem.length < ts.length := by
  unfold parseAtLeastTwo at h
  split at h
  · cases h
  · obtain ⟨⟨x1, rem1, st1⟩, h1, h⟩ := except_bind_ok h
    have hlt1 := hdec _ st x1 rem1 st1 h1
    cases rem1 with
    | nil =>
      obtain ⟨⟨x2, rem2, st2⟩, h2, _⟩ := except_bind_ok h
      have := hdec [] st1 x2 rem2 st2 h2; simp at this
    | cons t1 rem1' =>
      cases t1 with
      | rparen => cases h
      | _ =>
        obtain ⟨⟨x2, rem2, st2⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := hdec _ st1 x2 rem2 st2 h2
        have := parseManyUntilRParen_length_lt h3
        omega

/-- Single top-level item inside `Ontology(...)` (Extension E4). -/
inductive ParsedBodyItem where
  | imp (iri : IRI)
  | ontAnnot
  | decl (d : EntityDecl)
  | annot (a : AnnotationAxiom)
  | logical (ax : Axiom)
  | rule (r : SWRL.SWRLRule)
  deriving Repr

/-- Helper dispatching all `Keyword '(' ... ')'` body items by keyword name. -/
def parseBodyItemParen (docId : String) (k : String) (rest : List Token) (st : ExpandState) :
    Except String (ParsedBodyItem × List Token × ExpandState) :=
  if k == "Import" then do
    let (target, rem1, st1) ← parseIRI rest st
    let rem2 ← expectRParenTok "Import" rem1
    .ok (.imp target, rem2, st1)
  else if k == "DLSafeRule" then do
    let (r, rem1, st1) ← parseSWRLRuleBody docId rest st
    .ok (.rule r, rem1, st1)
  else do
    let rem0 ← skipAnnotations rest
    match k with
    | "Declaration" =>
      let (d, rem1, st1) ← parseEntity rem0 st
      let rem2 ← expectRParenTok "Declaration" rem1
      .ok (.decl d, rem2, st1)
    | "AnnotationAssertion" =>
      let (prop, rem1, st1) ← parseIRI rem0 st
      let (subj, rem2, st2) ← parseAnnotationSubject docId rem1 st1
      let (val, rem3, st3) ← parseAnnotationValue docId rem2 st2
      let rem4 ← expectRParenTok "AnnotationAssertion" rem3
      .ok (.annot (.assertion prop subj val), rem4, st3)
    | "SubAnnotationPropertyOf" =>
      let (sub, rem1, st1) ← parseIRI rem0 st
      let (sup, rem2, st2) ← parseIRI rem1 st1
      let rem3 ← expectRParenTok "SubAnnotationPropertyOf" rem2
      .ok (.annot (.subProperty sub sup), rem3, st2)
    | "AnnotationPropertyDomain" =>
      let (prop, rem1, st1) ← parseIRI rem0 st
      let (dom, rem2, st2) ← parseIRI rem1 st1
      let rem3 ← expectRParenTok "AnnotationPropertyDomain" rem2
      .ok (.annot (.domain prop dom), rem3, st2)
    | "AnnotationPropertyRange" =>
      let (prop, rem1, st1) ← parseIRI rem0 st
      let (rng, rem2, st2) ← parseIRI rem1 st1
      let rem3 ← expectRParenTok "AnnotationPropertyRange" rem2
      .ok (.annot (.range prop rng), rem3, st2)
    | "SubClassOf" =>
      let (a, rem1, st1) ← parseClassExpr docId rem0 st
      let (b, rem2, st2) ← parseClassExpr docId rem1 st1
      let rem3 ← expectRParenTok "SubClassOf" rem2
      .ok (.logical (.subClassOf a b), rem3, st2)
    | "EquivalentClasses" =>
      let (cs, rem1, st1) ← parseAtLeastTwo "EquivalentClasses" (parseClassExpr docId)
        (fun _ _ _ _ _ => parseClassExpr_length_lt) rem0 st
      .ok (.logical (.equivalentClasses cs), rem1, st1)
    | "DisjointClasses" =>
      let (cs, rem1, st1) ← parseAtLeastTwo "DisjointClasses" (parseClassExpr docId)
        (fun _ _ _ _ _ => parseClassExpr_length_lt) rem0 st
      .ok (.logical (.disjointClasses cs), rem1, st1)
    | "DisjointUnion" =>
      let (h, rem1, st1) ← parseIRI rem0 st
      let (cs, rem2, st2) ← parseAtLeastTwo "DisjointUnion" (parseClassExpr docId)
        (fun _ _ _ _ _ => parseClassExpr_length_lt) rem1 st1
      .ok (.logical (.disjointUnion h cs), rem2, st2)
    | "SubObjectPropertyOf" =>
      match rem0 with
      | .keyword "ObjectPropertyChain" :: .lparen :: rem1 =>
        let (rs, rem2, st1) ← parseAtLeastTwo "ObjectPropertyChain" parseObjProp
          (fun _ _ _ _ _ => parseObjProp_length_lt) rem1 st
        let (sup, rem3, st2) ← parseObjProp rem2 st1
        let rem4 ← expectRParenTok "SubObjectPropertyOf" rem3
        .ok (.logical (.subObjectPropertyChain rs sup), rem4, st2)
      | .keyword "ObjectPropertyChain" :: _ =>
        .error "expected '(' after ObjectPropertyChain"
      | _ =>
        let (r, rem1, st1) ← parseObjProp rem0 st
        let (s, rem2, st2) ← parseObjProp rem1 st1
        let rem3 ← expectRParenTok "SubObjectPropertyOf" rem2
        .ok (.logical (.subObjectProperty r s), rem3, st2)
    | "EquivalentObjectProperties" =>
      let (rs, rem1, st1) ← parseAtLeastTwo "EquivalentObjectProperties" parseObjProp
        (fun _ _ _ _ _ => parseObjProp_length_lt) rem0 st
      .ok (.logical (.equivalentObjectProperties rs), rem1, st1)
    | "DisjointObjectProperties" =>
      let (rs, rem1, st1) ← parseAtLeastTwo "DisjointObjectProperties" parseObjProp
        (fun _ _ _ _ _ => parseObjProp_length_lt) rem0 st
      .ok (.logical (.disjointObjectProperties rs), rem1, st1)
    | "InverseObjectProperties" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let (s, rem2, st2) ← parseObjProp rem1 st1
      let rem3 ← expectRParenTok "InverseObjectProperties" rem2
      .ok (.logical (.inverseObjectProperties r s), rem3, st2)
    | "ObjectPropertyDomain" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let (c, rem2, st2) ← parseClassExpr docId rem1 st1
      let rem3 ← expectRParenTok "ObjectPropertyDomain" rem2
      .ok (.logical (.objectPropertyDomain r c), rem3, st2)
    | "ObjectPropertyRange" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let (c, rem2, st2) ← parseClassExpr docId rem1 st1
      let rem3 ← expectRParenTok "ObjectPropertyRange" rem2
      .ok (.logical (.objectPropertyRange r c), rem3, st2)
    | "FunctionalObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "FunctionalObjectProperty" rem1
      .ok (.logical (.functionalObjectProperty r), rem2, st1)
    | "InverseFunctionalObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "InverseFunctionalObjectProperty" rem1
      .ok (.logical (.inverseFunctionalObjectProperty r), rem2, st1)
    | "ReflexiveObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "ReflexiveObjectProperty" rem1
      .ok (.logical (.reflexiveObjectProperty r), rem2, st1)
    | "IrreflexiveObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "IrreflexiveObjectProperty" rem1
      .ok (.logical (.irreflexiveObjectProperty r), rem2, st1)
    | "SymmetricObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "SymmetricObjectProperty" rem1
      .ok (.logical (.symmetricObjectProperty r), rem2, st1)
    | "AsymmetricObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "AsymmetricObjectProperty" rem1
      .ok (.logical (.asymmetricObjectProperty r), rem2, st1)
    | "TransitiveObjectProperty" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let rem2 ← expectRParenTok "TransitiveObjectProperty" rem1
      .ok (.logical (.transitiveObjectProperty r), rem2, st1)
    | "SubDataPropertyOf" =>
      let (r, rem1, st1) ← parseIRI rem0 st
      let (s, rem2, st2) ← parseIRI rem1 st1
      let rem3 ← expectRParenTok "SubDataPropertyOf" rem2
      .ok (.logical (.subDataProperty r s), rem3, st2)
    | "EquivalentDataProperties" =>
      let (ds, rem1, st1) ← parseAtLeastTwo "EquivalentDataProperties" parseIRI
        (fun _ _ _ _ _ => parseIRI_length_lt) rem0 st
      .ok (.logical (.equivalentDataProperties ds), rem1, st1)
    | "DisjointDataProperties" =>
      let (ds, rem1, st1) ← parseAtLeastTwo "DisjointDataProperties" parseIRI
        (fun _ _ _ _ _ => parseIRI_length_lt) rem0 st
      .ok (.logical (.disjointDataProperties ds), rem1, st1)
    | "DataPropertyDomain" =>
      let (dp, rem1, st1) ← parseIRI rem0 st
      let (c, rem2, st2) ← parseClassExpr docId rem1 st1
      let rem3 ← expectRParenTok "DataPropertyDomain" rem2
      .ok (.logical (.dataPropertyDomain dp c), rem3, st2)
    | "DataPropertyRange" =>
      let (dp, rem1, st1) ← parseIRI rem0 st
      let (d, rem2, st2) ← parseDataRange rem1 st1
      let rem3 ← expectRParenTok "DataPropertyRange" rem2
      .ok (.logical (.dataPropertyRange dp d), rem3, st2)
    | "FunctionalDataProperty" =>
      let (dp, rem1, st1) ← parseIRI rem0 st
      let rem2 ← expectRParenTok "FunctionalDataProperty" rem1
      .ok (.logical (.functionalDataProperty dp), rem2, st1)
    | "DatatypeDefinition" =>
      let (dt, rem1, st1) ← parseIRI rem0 st
      let (d, rem2, st2) ← parseDataRange rem1 st1
      let rem3 ← expectRParenTok "DatatypeDefinition" rem2
      .ok (.logical (.datatypeDefinition dt d), rem3, st2)
    | "HasKey" =>
      let (c, rem1, st1) ← parseClassExpr docId rem0 st
      match rem1 with
      | .lparen :: rem2 =>
        let (os, rem3, st2) ← parseManyUntilRParen parseObjProp
          (fun _ _ _ _ _ => parseObjProp_length_lt) [] rem2 st1
        match rem3 with
        | .lparen :: rem4 =>
          let (ds, rem5, st3) ← parseManyUntilRParen parseIRI
            (fun _ _ _ _ _ => parseIRI_length_lt) [] rem4 st2
          let rem6 ← expectRParenTok "HasKey" rem5
          .ok (.logical (.hasKey c os ds), rem6, st3)
        | _ => .error "expected '(' for data property list in HasKey"
      | _ => .error "expected '(' for object property list in HasKey"
    | "SameIndividual" =>
      let (inds, rem1, st1) ← parseAtLeastTwo "SameIndividual" (parseIndividual docId)
        (fun _ _ _ _ _ => parseIndividual_length_lt) rem0 st
      .ok (.logical (.sameIndividuals inds), rem1, st1)
    | "DifferentIndividuals" =>
      let (inds, rem1, st1) ← parseAtLeastTwo "DifferentIndividuals" (parseIndividual docId)
        (fun _ _ _ _ _ => parseIndividual_length_lt) rem0 st
      .ok (.logical (.differentIndividuals inds), rem1, st1)
    | "ClassAssertion" =>
      let (c, rem1, st1) ← parseClassExpr docId rem0 st
      let (a, rem2, st2) ← parseIndividual docId rem1 st1
      let rem3 ← expectRParenTok "ClassAssertion" rem2
      .ok (.logical (.classAssertion c a), rem3, st2)
    | "ObjectPropertyAssertion" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let (a, rem2, st2) ← parseIndividual docId rem1 st1
      let (b, rem3, st3) ← parseIndividual docId rem2 st2
      let rem4 ← expectRParenTok "ObjectPropertyAssertion" rem3
      .ok (.logical (.objectAssertion r a b), rem4, st3)
    | "NegativeObjectPropertyAssertion" =>
      let (r, rem1, st1) ← parseObjProp rem0 st
      let (a, rem2, st2) ← parseIndividual docId rem1 st1
      let (b, rem3, st3) ← parseIndividual docId rem2 st2
      let rem4 ← expectRParenTok "NegativeObjectPropertyAssertion" rem3
      .ok (.logical (.negativeObjectAssertion r a b), rem4, st3)
    | "DataPropertyAssertion" =>
      let (dp, rem1, st1) ← parseIRI rem0 st
      let (a, rem2, st2) ← parseIndividual docId rem1 st1
      let (l, rem3, st3) ← parseLiteral rem2 st2
      let rem4 ← expectRParenTok "DataPropertyAssertion" rem3
      .ok (.logical (.dataAssertion dp a l), rem4, st3)
    | "NegativeDataPropertyAssertion" =>
      let (dp, rem1, st1) ← parseIRI rem0 st
      let (a, rem2, st2) ← parseIndividual docId rem1 st1
      let (l, rem3, st3) ← parseLiteral rem2 st2
      let rem4 ← expectRParenTok "NegativeDataPropertyAssertion" rem3
      .ok (.logical (.negativeDataAssertion dp a l), rem4, st3)
    | kw => .error s!"unsupported Functional Syntax axiom: {kw}"

/-- Total parser for one top-level item inside `Ontology(...)` (W3C §§5.8, 9, 10.2, E3, E4). -/
def parseBodyItem (docId : String) (ts : List Token) (st : ExpandState) :
    Except String (ParsedBodyItem × List Token × ExpandState) :=
  match ts with
  | .keyword "Annotation" :: rest => do
    let rem ← skipBalanced rest
    .ok (.ontAnnot, rem, st)
  | .keyword k :: .lparen :: rest => parseBodyItemParen docId k rest st
  | .keyword kw :: _ => .error s!"expected '(' after {kw}"
  | t :: _ => .error s!"expected axiom keyword, got {repr t}"
  | [] => .error "unexpected end of Functional Syntax input"

private theorem parseBodyItemParen_length_le {docId k : String} {rest rem : List Token}
    {st st' : ExpandState} {it : ParsedBodyItem}
    (h : parseBodyItemParen docId k rest st = .ok (it, rem, st')) : rem.length ≤ rest.length := by
  unfold parseBodyItemParen at h
  split at h
  · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := parseIRI_length_lt h1; have := expectRParenTok_length_lt h2; omega
  · split at h
    · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
      injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
      have := parseSWRLRuleBody_length_lt h1; omega
    · obtain ⟨rem0, h0, h⟩ := except_bind_ok h
      have hle0 := skipAnnotations_length_le h0
      split at h
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseEntity_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseAnnotationSubject_length_lt h2
        have := parseAnnotationValue_length_lt h3; have := expectRParenTok_length_lt h4; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseIRI_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseIRI_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseIRI_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseClassExpr_length_lt h1; have := parseClassExpr_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseAtLeastTwo_length_lt h2; omega
      · split at h
        · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
          obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
          obtain ⟨_, h3, h⟩ := except_bind_ok h
          injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
          have := parseAtLeastTwo_length_lt h1; have := parseObjProp_length_lt h2
          have := expectRParenTok_length_lt h3; simp only [List.length_cons] at hle0; omega
        · cases h
        · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
          obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
          obtain ⟨_, h3, h⟩ := except_bind_ok h
          injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
          have := parseObjProp_length_lt h1; have := parseObjProp_length_lt h2
          have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := parseObjProp_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := parseClassExpr_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := parseClassExpr_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseIRI_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseClassExpr_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseDataRange_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨_, h2, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := expectRParenTok_length_lt h2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseDataRange_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, rem1, _⟩, h1, h⟩ := except_bind_ok h
        have hlt1 := parseClassExpr_length_lt h1
        cases rem1 with
        | nil => cases h
        | cons t1 rem2 =>
          cases t1 <;> simp only at h
          all_goals try cases h
          obtain ⟨⟨_, rem3, _⟩, h2, h⟩ := except_bind_ok h
          have hlt2 := parseManyUntilRParen_length_lt h2
          cases rem3 with
          | nil => cases h
          | cons t2 rem4 =>
            cases t2 <;> simp only at h
            all_goals try cases h
            obtain ⟨⟨_, rem5, _⟩, h3, h⟩ := except_bind_ok h
            obtain ⟨rem6, h4, h⟩ := except_bind_ok h
            injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
            have hlt3 := parseManyUntilRParen_length_lt h3
            dsimp only at h4
            have hlt4 := expectRParenTok_length_lt h4
            simp only [List.length_cons] at hlt1 hlt2; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseAtLeastTwo_length_lt h1; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨_, h3, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseClassExpr_length_lt h1; have := parseIndividual_length_lt h2
        have := expectRParenTok_length_lt h3; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := parseIndividual_length_lt h2
        have := parseIndividual_length_lt h3; have := expectRParenTok_length_lt h4; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseObjProp_length_lt h1; have := parseIndividual_length_lt h2
        have := parseIndividual_length_lt h3; have := expectRParenTok_length_lt h4; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseIndividual_length_lt h2
        have := parseLiteral_length_lt h3; have := expectRParenTok_length_lt h4; omega
      · obtain ⟨⟨_, _, _⟩, h1, h⟩ := except_bind_ok h; obtain ⟨⟨_, _, _⟩, h2, h⟩ := except_bind_ok h
        obtain ⟨⟨_, _, _⟩, h3, h⟩ := except_bind_ok h; obtain ⟨_, h4, h⟩ := except_bind_ok h
        injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
        have := parseIRI_length_lt h1; have := parseIndividual_length_lt h2
        have := parseLiteral_length_lt h3; have := expectRParenTok_length_lt h4; omega
      · cases h

private theorem parseBodyItem_length_lt {docId : String} {ts rem : List Token}
    {st st' : ExpandState} {it : ParsedBodyItem}
    (h : parseBodyItem docId ts st = .ok (it, rem, st')) : rem.length < ts.length := by
  unfold parseBodyItem at h
  split at h
  · obtain ⟨_, h1, h⟩ := except_bind_ok h
    injection h with h'; injection h' with _ h''; injection h'' with hr _; subst hr
    have := skipBalanced_length_lt h1; simp only [List.length_cons]; omega
  · have := parseBodyItemParen_length_le h; simp only [List.length_cons]; omega
  · cases h
  · cases h
  · cases h

/-- Extension E1: parse zero or more `Prefix(pfx:=<fullIRI>)` declarations (tail-recursive). -/
def parsePrefixDecls (ts : List Token) (st : ExpandState) :
    Except String (List Token × ExpandState) :=
  match ts with
  | .keyword "Prefix" :: .lparen :: .prefixName pfx :: .eq :: .fullIRI iri :: .rparen :: rest =>
    match st.addPrefix pfx iri with
    | .error e => .error e
    | .ok st' => parsePrefixDecls rest st'
  | .keyword "Prefix" :: _ =>
    .error "malformed Prefix declaration (expected Prefix(prefixName = <absoluteIRI>))"
  | _ => .ok (ts, st)

/-- Parse optional `ontologyIRI` or `versionIRI` (matches `IRIR` / `NotIRIStartR`). -/
def parseOptionalHeaderIRI (ts : List Token) (st : ExpandState) :
    Except String (Option IRI × List Token × ExpandState) :=
  match ts with
  | .fullIRI s :: rest => .ok (some s, rest, st)
  | .abbrevIRI pfx loc :: rest => do
    let (iri, st') ← expandIRI pfx loc st
    .ok (some iri, rest, st')
  | .prefixName pfx :: rest => do
    let (iri, st') ← expandIRI pfx "" st
    .ok (some iri, rest, st')
  | _ => .ok (none, ts, st)

structure ParsedDocument where
  prefixes : PrefixMap
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  imports : List IRI := []
  declarations : List EntityDecl := []
  annotationAxioms : List AnnotationAxiom := []
  ontology : Ontology
  rules : List SWRL.SWRLRule := []
  /-- RDF triples the lenient RDF mapping could not map (0 for Functional-Style Syntax).
      The ontology then holds only part of what the document says. -/
  unmappedTriples : Nat := 0
  deriving Repr

/-- Tail-recursive loop reading all body items inside `Ontology(...)` until `')'`. -/
def parseBodyItems (docId : String) (ts : List Token) (st : ExpandState)
    (imps : List IRI) (decls : List EntityDecl) (annots : List AnnotationAxiom)
    (axioms : List Axiom) (rules : List SWRL.SWRLRule) :
    Except String (List IRI × List EntityDecl × List AnnotationAxiom ×
      List Axiom × List SWRL.SWRLRule × List Token × ExpandState) :=
  match ts with
  | .rparen :: rest =>
    .ok (imps.reverse, decls.reverse, annots.reverse, axioms.reverse, rules.reverse, rest, st)
  | ts' =>
    match hi : parseBodyItem docId ts' st with
    | .error e => .error e
    | .ok (item, rem, st') =>
      have : rem.length < ts'.length := parseBodyItem_length_lt hi
      match item with
      | .imp iri => parseBodyItems docId rem st' (iri :: imps) decls annots axioms rules
      | .ontAnnot => parseBodyItems docId rem st' imps decls annots axioms rules
      | .decl d => parseBodyItems docId rem st' imps (d :: decls) annots axioms rules
      | .annot a => parseBodyItems docId rem st' imps decls (a :: annots) axioms rules
      | .logical ax => parseBodyItems docId rem st' imps decls annots (ax :: axioms) rules
      | .rule r => parseBodyItems docId rem st' imps decls annots axioms (r :: rules)
termination_by ts.length

/-- Parse a Functional-Style Syntax document from a token stream with optional IRI budget. -/
def parseDocumentTokens (docId : String) (toks : List Token) (budget : Option Nat) :
    Except String ParsedDocument := do
  let (rem0, st0) ← parsePrefixDecls toks (ExpandState.ofPrefixes defaultPrefixes budget)
  match rem0 with
  | .keyword "Ontology" :: .lparen :: rem1 =>
    let (ontIRI, rem2, st1) ← parseOptionalHeaderIRI rem1 st0
    let (verIRI, rem3, st2) ←
      if ontIRI.isSome then parseOptionalHeaderIRI rem2 st1 else .ok (none, rem2, st1)
    let (imps, decls, annots, axioms, rules, rem4, st3) ←
      parseBodyItems docId rem3 st2 [] [] [] [] []
    if !rem4.isEmpty then
      .error "trailing tokens after Ontology(...)"
    else
      .ok {
        prefixes := st3.prefixes
        ontologyIRI := ontIRI
        versionIRI := verIRI
        imports := imps
        declarations := decls
        annotationAxioms := annots
        ontology := axioms
        rules := rules
        unmappedTriples := 0
      }
  | t :: _ => .error s!"expected 'Ontology(', got {repr t}"
  | [] => .error "expected 'Ontology(', got end of input"

/-- Unbounded total reference parser (no IRI expansion budget): exact decision procedure for
    `FunctionalSyntaxSpec.Reads`. -/
def parseDocumentUnbounded (docId : String) (input : String) : Except String ParsedDocument := do
  let toks ← tokenize input
  parseDocumentTokens docId toks none

/-- Parse a W3C OWL 2 Functional-Style Syntax document (`Prefix(...) Ontology(...)`)
    scoping anonymous individuals `_:x` to `docId` and retaining entity declarations,
    annotation axioms, and DL-Safe SWRL rules (with the `iriExpansionBudget` guard). -/
def parseDocumentWithId (docId : String) (input : String) : Except String ParsedDocument := do
  let toks ← tokenize input
  parseDocumentTokens docId toks (some (iriExpansionBudget input.utf8ByteSize))

/-- Parse a single W3C OWL 2 Functional-Style Syntax document (`Prefix(...) Ontology(...)`). -/
def parseDocument (input : String) : Except String ParsedDocument :=
  parseDocumentWithId "doc:0" input

/-- Full resolved import closure retaining declarations, annotation axioms, and
    DL-Safe SWRL rules across every reachable document. -/
structure ResolvedOFNClosure where
  prefixes : PrefixMap
  declarations : List EntityDecl
  annotationAxioms : List AnnotationAxiom
  ontology : Ontology
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  rules : List SWRL.SWRLRule := []
  /-- RDF triples of the closure left out by the lenient RDF mapping. -/
  unmappedTriples : Nat := 0
  deriving Repr

/-- Resolve the transitive `Import(...)` closure of `rootOFN` against a library
    of `(keyIRI, ofnText)` documents, retaining all declarations, annotation
    axioms, and DL-Safe SWRL rules across the closure. -/
def resolveImportClosure (rootOFN : String) (library : List (IRI × String)) :
    Except String ResolvedOFNClosure := do
  let rootDoc ← parseDocumentWithId "doc:0" rootOFN
  let mut parsedLib : List (IRI × ParsedDocument) := []
  let mut idx := 1
  for (key, text) in library do
    let doc ← parseDocumentWithId s!"doc:{idx}" text
    parsedLib := (key, doc) :: parsedLib
    idx := idx + 1
  parsedLib := parsedLib.reverse
  let findDoc (target : IRI) : Option ParsedDocument :=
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
  if let some iri := rootDoc.ontologyIRI then visited := iri :: visited
  if let some iri := rootDoc.versionIRI then visited := iri :: visited
  let mut queue : List IRI := rootDoc.imports
  let mut allDecls : List EntityDecl := rootDoc.declarations
  let mut allAnnots : List AnnotationAxiom := rootDoc.annotationAxioms
  let mut allAxioms : Ontology := rootDoc.ontology
  let mut allRules : List SWRL.SWRLRule := rootDoc.rules
  let mut fuel := (parsedLib.length + 1) * (parsedLib.length + 2) + 64
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match queue with
    | [] => break
    | imp :: rest =>
      queue := rest
      if visited.contains imp then continue
      match findDoc imp with
      | none => throw s!"missing imported ontology: {imp}"
      | some doc =>
        visited := imp :: visited
        if let some iri := doc.ontologyIRI then visited := iri :: visited
        if let some iri := doc.versionIRI then visited := iri :: visited
        allDecls := allDecls ++ doc.declarations
        allAnnots := allAnnots ++ doc.annotationAxioms
        allAxioms := allAxioms ++ doc.ontology
        allRules := allRules ++ doc.rules
        queue := queue ++ doc.imports
  return {
    prefixes := rootDoc.prefixes
    declarations := allDecls
    annotationAxioms := allAnnots
    ontology := allAxioms
    ontologyIRI := rootDoc.ontologyIRI
    versionIRI := rootDoc.versionIRI
    rules := allRules
  }

/-- Resolve the transitive `Import(...)` closure of `rootOFN` against a library
    of `(keyIRI, ofnText)` documents. Matches imports by map key, declared
    `versionIRI`, or declared `ontologyIRI`, handles import cycles cleanly,
    rejects missing imports, and scopes anonymous individuals (`_:x`) to their
    originating document per W3C OWL 2 Section 5.6.2. -/
def resolveImports (rootOFN : String) (library : List (IRI × String)) :
    Except String (PrefixMap × Ontology) := do
  let res ← resolveImportClosure rootOFN library
  return (res.prefixes, res.ontology)

/-- Parse a standalone OWL 2 Functional-Style Syntax query axiom using the
    document's declared prefixes (plus standard `owl:`, `rdf:`, `rdfs:`, `xsd:`). -/
def parseQueryAxiom (prefixes : PrefixMap) (input : String) : Except String Axiom := do
  let toks ← tokenize input
  let (rem0, st0) ← parsePrefixDecls toks (ExpandState.ofPrefixes prefixes none)
  let (item, rem1, _) ← parseBodyItem "query" rem0 st0
  if !rem1.isEmpty then
    throw "trailing tokens in Functional Syntax query"
  match item with
  | .logical ax => return ax
  | _ => throw "query must be a logical axiom, not a declaration or annotation"

/-! ### Canonical Functional-Style Rendering & Certified Structural Round-Trip -/

/-- Render an `IRI` as a full bracketed `<IRI>`. -/
def renderIRI (iri : IRI) : String := s!"<{iri}>"

/-- Render an `Individual` in W3C Functional-Style Syntax. -/
def renderIndividual : Individual → String
  | .named iri => renderIRI iri
  | .anonymous _ localId => s!"_:{localId}"

/-- Render an `ObjectProperty` in W3C Functional-Style Syntax. -/
def renderObjectProperty : ObjectProperty → String
  | .named iri => renderIRI iri
  | .inverse iri => s!"ObjectInverseOf({renderIRI iri})"

/-- A quoted string of Functional-Style Syntax: `"` and `\` escaped with `\` (OWL 2 Structural
    Specification §2.3); the reader removes them. -/
def quoteOFN (s : String) : String :=
  "\"" ++ s.foldl (fun acc c => if c == '"' || c == '\\' then acc.push '\\' |>.push c else acc.push c) "" ++ "\""

/-- Render a `Literal` in W3C Functional-Style Syntax. -/
def renderLiteral (l : Literal) : String :=
  s!"{quoteOFN l.lexical}^^{renderIRI l.datatype}"

/-- Render a `Facet` constraint in W3C Functional-Style Syntax. -/
def renderFacet (f : Facet) : String :=
  s!"{renderIRI f.name} {renderLiteral f.bound}"

/-- Render a `DataRange` in W3C Functional-Style Syntax. -/
def renderDataRange : DataRange → String
  | .datatype iri => renderIRI iri
  | .complement d => s!"DataComplementOf({renderDataRange d})"
  | .intersection a b => s!"DataIntersectionOf({renderDataRange a} {renderDataRange b})"
  | .union a b => s!"DataUnionOf({renderDataRange a} {renderDataRange b})"
  | .oneOf ls => s!"DataOneOf({" ".intercalate (ls.map renderLiteral)})"
  | .restriction dt fs => s!"DatatypeRestriction({renderIRI dt} {" ".intercalate (fs.map renderFacet)})"

/-- Render a `ClassExpr` in W3C Functional-Style Syntax. -/
def renderClassExpr : ClassExpr → String
  | .named iri => renderIRI iri
  | .complement c => s!"ObjectComplementOf({renderClassExpr c})"
  | .intersection a b => s!"ObjectIntersectionOf({renderClassExpr a} {renderClassExpr b})"
  | .union a b => s!"ObjectUnionOf({renderClassExpr a} {renderClassExpr b})"
  | .oneOf inds => s!"ObjectOneOf({" ".intercalate (inds.map renderIndividual)})"
  | .objectSome r c => s!"ObjectSomeValuesFrom({renderObjectProperty r} {renderClassExpr c})"
  | .objectAll r c => s!"ObjectAllValuesFrom({renderObjectProperty r} {renderClassExpr c})"
  | .objectValue r a => s!"ObjectHasValue({renderObjectProperty r} {renderIndividual a})"
  | .objectSelf r => s!"ObjectHasSelf({renderObjectProperty r})"
  | .objectMin n r c => s!"ObjectMinCardinality({n} {renderObjectProperty r} {renderClassExpr c})"
  | .objectMax n r c => s!"ObjectMaxCardinality({n} {renderObjectProperty r} {renderClassExpr c})"
  | .objectExact n r c => s!"ObjectExactCardinality({n} {renderObjectProperty r} {renderClassExpr c})"
  | .dataSome dp d => s!"DataSomeValuesFrom({renderIRI dp} {renderDataRange d})"
  | .dataAll dp d => s!"DataAllValuesFrom({renderIRI dp} {renderDataRange d})"
  | .dataValue dp l => s!"DataHasValue({renderIRI dp} {renderLiteral l})"
  | .dataMin n dp d => s!"DataMinCardinality({n} {renderIRI dp} {renderDataRange d})"
  | .dataMax n dp d => s!"DataMaxCardinality({n} {renderIRI dp} {renderDataRange d})"
  | .dataExact n dp d => s!"DataExactCardinality({n} {renderIRI dp} {renderDataRange d})"

/-! #### Linear-time rendering

The `s!` definitions above copy a subexpression once per enclosing constructor, so rendering
is quadratic in the nesting depth, and a binary `ObjectUnionOf` / `ObjectIntersectionOf` of n
members is n levels deep. The versions below write into an accumulator; `@[csimp]` makes the
compiled code use them, and the definitions above stay what proofs and readers refer to. -/

private theorem toString_string (s : String) : toString s = s := rfl

/-- `acc ++ renderDataRange d`, appending in place. -/
def renderDataRangeTo (acc : String) : DataRange → String
  | .datatype iri => acc ++ renderIRI iri
  | .complement d => renderDataRangeTo (acc ++ "DataComplementOf(") d ++ ")"
  | .intersection a b => renderDataRangeTo (renderDataRangeTo (acc ++ "DataIntersectionOf(") a ++ " ") b ++ ")"
  | .union a b => renderDataRangeTo (renderDataRangeTo (acc ++ "DataUnionOf(") a ++ " ") b ++ ")"
  | d@(.oneOf _) => acc ++ renderDataRange d
  | d@(.restriction _ _) => acc ++ renderDataRange d

theorem renderDataRangeTo_eq (acc : String) (d : DataRange) :
    renderDataRangeTo acc d = acc ++ renderDataRange d := by
  induction d generalizing acc <;> simp [renderDataRangeTo, renderDataRange, String.append_assoc, toString_string, *]

/-- `renderDataRange`, in linear time (see `renderDataRangeTo`). -/
def renderDataRangeFast (d : DataRange) : String := renderDataRangeTo "" d

@[csimp] theorem renderDataRange_eq_fast : @renderDataRange = @renderDataRangeFast := by
  funext d; simp [renderDataRangeFast, renderDataRangeTo_eq]

/-- `acc ++ renderClassExpr c`, appending in place. -/
def renderClassExprTo (acc : String) : ClassExpr → String
  | .named iri => acc ++ renderIRI iri
  | .complement c => renderClassExprTo (acc ++ "ObjectComplementOf(") c ++ ")"
  | .intersection a b => renderClassExprTo (renderClassExprTo (acc ++ "ObjectIntersectionOf(") a ++ " ") b ++ ")"
  | .union a b => renderClassExprTo (renderClassExprTo (acc ++ "ObjectUnionOf(") a ++ " ") b ++ ")"
  | .objectSome r c => renderClassExprTo (acc ++ "ObjectSomeValuesFrom(" ++ renderObjectProperty r ++ " ") c ++ ")"
  | .objectAll r c => renderClassExprTo (acc ++ "ObjectAllValuesFrom(" ++ renderObjectProperty r ++ " ") c ++ ")"
  | .objectMin n r c => renderClassExprTo (acc ++ s!"ObjectMinCardinality({n} " ++ renderObjectProperty r ++ " ") c ++ ")"
  | .objectMax n r c => renderClassExprTo (acc ++ s!"ObjectMaxCardinality({n} " ++ renderObjectProperty r ++ " ") c ++ ")"
  | .objectExact n r c => renderClassExprTo (acc ++ s!"ObjectExactCardinality({n} " ++ renderObjectProperty r ++ " ") c ++ ")"
  | .dataSome dp d => renderDataRangeTo (acc ++ "DataSomeValuesFrom(" ++ renderIRI dp ++ " ") d ++ ")"
  | .dataAll dp d => renderDataRangeTo (acc ++ "DataAllValuesFrom(" ++ renderIRI dp ++ " ") d ++ ")"
  | .dataMin n dp d => renderDataRangeTo (acc ++ s!"DataMinCardinality({n} " ++ renderIRI dp ++ " ") d ++ ")"
  | .dataMax n dp d => renderDataRangeTo (acc ++ s!"DataMaxCardinality({n} " ++ renderIRI dp ++ " ") d ++ ")"
  | .dataExact n dp d => renderDataRangeTo (acc ++ s!"DataExactCardinality({n} " ++ renderIRI dp ++ " ") d ++ ")"
  | c@(.oneOf _) => acc ++ renderClassExpr c
  | c@(.objectValue _ _) => acc ++ renderClassExpr c
  | c@(.objectSelf _) => acc ++ renderClassExpr c
  | c@(.dataValue _ _) => acc ++ renderClassExpr c

theorem renderClassExprTo_eq (acc : String) (c : ClassExpr) :
    renderClassExprTo acc c = acc ++ renderClassExpr c := by
  induction c generalizing acc <;>
    simp [renderClassExprTo, renderClassExpr, renderDataRangeTo_eq, String.append_assoc, toString_string, *]

/-- `renderClassExpr`, in linear time (see `renderClassExprTo`). -/
def renderClassExprFast (c : ClassExpr) : String := renderClassExprTo "" c

@[csimp] theorem renderClassExpr_eq_fast : @renderClassExpr = @renderClassExprFast := by
  funext c; simp [renderClassExprFast, renderClassExprTo_eq]

/-- Render an `Axiom` in W3C Functional-Style Syntax. -/
def renderAxiom : Axiom → String
  | .subClassOf a b => s!"SubClassOf({renderClassExpr a} {renderClassExpr b})"
  | .equivalentClasses cs => s!"EquivalentClasses({" ".intercalate (cs.map renderClassExpr)})"
  | .disjointClasses cs => s!"DisjointClasses({" ".intercalate (cs.map renderClassExpr)})"
  | .disjointUnion h cs => s!"DisjointUnion({renderIRI h} {" ".intercalate (cs.map renderClassExpr)})"
  | .subObjectProperty r s => s!"SubObjectPropertyOf({renderObjectProperty r} {renderObjectProperty s})"
  | .subObjectPropertyChain rs s =>
    s!"SubObjectPropertyOf(ObjectPropertyChain({" ".intercalate (rs.map renderObjectProperty)}) {renderObjectProperty s})"
  | .equivalentObjectProperties rs =>
    s!"EquivalentObjectProperties({" ".intercalate (rs.map renderObjectProperty)})"
  | .disjointObjectProperties rs =>
    s!"DisjointObjectProperties({" ".intercalate (rs.map renderObjectProperty)})"
  | .inverseObjectProperties r s =>
    s!"InverseObjectProperties({renderObjectProperty r} {renderObjectProperty s})"
  | .objectPropertyDomain r c => s!"ObjectPropertyDomain({renderObjectProperty r} {renderClassExpr c})"
  | .objectPropertyRange r c => s!"ObjectPropertyRange({renderObjectProperty r} {renderClassExpr c})"
  | .functionalObjectProperty r => s!"FunctionalObjectProperty({renderObjectProperty r})"
  | .inverseFunctionalObjectProperty r => s!"InverseFunctionalObjectProperty({renderObjectProperty r})"
  | .reflexiveObjectProperty r => s!"ReflexiveObjectProperty({renderObjectProperty r})"
  | .irreflexiveObjectProperty r => s!"IrreflexiveObjectProperty({renderObjectProperty r})"
  | .symmetricObjectProperty r => s!"SymmetricObjectProperty({renderObjectProperty r})"
  | .asymmetricObjectProperty r => s!"AsymmetricObjectProperty({renderObjectProperty r})"
  | .transitiveObjectProperty r => s!"TransitiveObjectProperty({renderObjectProperty r})"
  | .subDataProperty r s => s!"SubDataPropertyOf({renderIRI r} {renderIRI s})"
  | .equivalentDataProperties ds => s!"EquivalentDataProperties({" ".intercalate (ds.map renderIRI)})"
  | .disjointDataProperties ds => s!"DisjointDataProperties({" ".intercalate (ds.map renderIRI)})"
  | .dataPropertyDomain dp c => s!"DataPropertyDomain({renderIRI dp} {renderClassExpr c})"
  | .dataPropertyRange dp d => s!"DataPropertyRange({renderIRI dp} {renderDataRange d})"
  | .functionalDataProperty dp => s!"FunctionalDataProperty({renderIRI dp})"
  | .datatypeDefinition dt d => s!"DatatypeDefinition({renderIRI dt} {renderDataRange d})"
  | .hasKey c os ds =>
    s!"HasKey({renderClassExpr c} ({" ".intercalate (os.map renderObjectProperty)}) ({" ".intercalate (ds.map renderIRI)}))"
  | .sameIndividuals inds => s!"SameIndividual({" ".intercalate (inds.map renderIndividual)})"
  | .differentIndividuals inds => s!"DifferentIndividuals({" ".intercalate (inds.map renderIndividual)})"
  | .classAssertion c a => s!"ClassAssertion({renderClassExpr c} {renderIndividual a})"
  | .objectAssertion r a b =>
    s!"ObjectPropertyAssertion({renderObjectProperty r} {renderIndividual a} {renderIndividual b})"
  | .negativeObjectAssertion r a b =>
    s!"NegativeObjectPropertyAssertion({renderObjectProperty r} {renderIndividual a} {renderIndividual b})"
  | .dataAssertion dp a l =>
    s!"DataPropertyAssertion({renderIRI dp} {renderIndividual a} {renderLiteral l})"
  | .negativeDataAssertion dp a l =>
    s!"NegativeDataPropertyAssertion({renderIRI dp} {renderIndividual a} {renderLiteral l})"

/-- Render an `EntityDecl` as a W3C Functional-Style Syntax `Declaration(...)` axiom. -/
def renderEntityDecl (d : EntityDecl) : String :=
  match d.kind with
  | .cls => s!"Declaration(Class({renderIRI d.iri}))"
  | .datatype => s!"Declaration(Datatype({renderIRI d.iri}))"
  | .objectProperty => s!"Declaration(ObjectProperty({renderIRI d.iri}))"
  | .dataProperty => s!"Declaration(DataProperty({renderIRI d.iri}))"
  | .annotationProperty => s!"Declaration(AnnotationProperty({renderIRI d.iri}))"
  | .namedIndividual => s!"Declaration(NamedIndividual({renderIRI d.iri}))"

/-- Render an `AnnotationSubject` in W3C Functional-Style Syntax. -/
def renderAnnotationSubject : AnnotationSubject → String
  | .iri v => renderIRI v
  | .anonymous _ loc => s!"_:{loc}"

/-- Render an `AnnotationValue` in W3C Functional-Style Syntax. -/
def renderAnnotationValue : AnnotationValue → String
  | .iri v => renderIRI v
  | .anonymous _ loc => s!"_:{loc}"
  | .literal l => renderLiteral l

/-- Render an `AnnotationAxiom` in W3C Functional-Style Syntax. -/
def renderAnnotationAxiom : AnnotationAxiom → String
  | .assertion p s v =>
    s!"AnnotationAssertion({renderIRI p} {renderAnnotationSubject s} {renderAnnotationValue v})"
  | .subProperty sub sup =>
    s!"SubAnnotationPropertyOf({renderIRI sub} {renderIRI sup})"
  | .domain p dom =>
    s!"AnnotationPropertyDomain({renderIRI p} {renderIRI dom})"
  | .range p rng =>
    s!"AnnotationPropertyRange({renderIRI p} {renderIRI rng})"

/-- Render an `Ontology` as a complete W3C Functional-Style Syntax document. -/
def renderOntology (ont : Ontology) (ontIRI : Option IRI := none) (verIRI : Option IRI := none)
    (imports : List IRI := []) : String :=
  let header := match ontIRI, verIRI with
    | some o, some v => s!" {renderIRI o} {renderIRI v}"
    | some o, none => s!" {renderIRI o}"
    | none, _ => ""
  let impLines := imports.map fun imp => s!"  Import({renderIRI imp})\n"
  let axLines := ont.map fun ax => s!"  {renderAxiom ax}\n"
  s!"Ontology({header}\n{"".intercalate impLines}{"".intercalate axLines})"

/-- Render a SWRL individual argument in W3C Functional-Style Syntax. -/
def renderSWRLIArg : SWRL.IArg → String
  | .var v => s!"Variable({renderIRI v})"
  | .ind a => renderIndividual a

/-- Render a SWRL data argument in W3C Functional-Style Syntax. -/
def renderSWRLDArg : SWRL.DArg → String
  | .var v => s!"Variable({renderIRI v})"
  | .lit l => renderLiteral l

/-- Render a SWRL atom in W3C Functional-Style Syntax. -/
def renderSWRLAtom : SWRL.SWRLAtom → String
  | .classAtom c a => s!"ClassAtom({renderClassExpr c} {renderSWRLIArg a})"
  | .dataRangeAtom dr a => s!"DataRangeAtom({renderDataRange dr} {renderSWRLDArg a})"
  | .objectPropertyAtom r a1 a2 =>
    s!"ObjectPropertyAtom({renderObjectProperty r} {renderSWRLIArg a1} {renderSWRLIArg a2})"
  | .dataPropertyAtom p a1 a2 =>
    s!"DataPropertyAtom({renderIRI p} {renderSWRLIArg a1} {renderSWRLDArg a2})"
  | .sameIndividualAtom a1 a2 =>
    s!"SameIndividualAtom({renderSWRLIArg a1} {renderSWRLIArg a2})"
  | .differentIndividualsAtom a1 a2 =>
    s!"DifferentIndividualsAtom({renderSWRLIArg a1} {renderSWRLIArg a2})"
  | .builtinAtom b args =>
    s!"BuiltInAtom({renderIRI b} {" ".intercalate (args.map renderSWRLDArg)})"

/-- Render a DL-Safe SWRL rule in W3C Functional-Style Syntax. -/
def renderSWRLRule (r : SWRL.SWRLRule) : String :=
  s!"DLSafeRule(Body({" ".intercalate (r.body.map renderSWRLAtom)}) Head({" ".intercalate (r.head.map renderSWRLAtom)}))"

/-- Render a full W3C Functional-Style Syntax document including `Prefix(...)`
    declarations, `Declaration(...)` entity axioms, annotation axioms, logical axioms,
    and optional DL-Safe SWRL rules. -/
def renderDocumentOFN (decls : List EntityDecl) (annots : List AnnotationAxiom) (ont : Ontology)
    (prefixes : PrefixMap := []) (ontIRI : Option IRI := none) (verIRI : Option IRI := none)
    (imports : List IRI := []) (rules : List SWRL.SWRLRule := []) : String :=
  let pfxLines := prefixes.map fun (p, ns) => s!"Prefix({p}:={renderIRI ns})\n"
  let header := match ontIRI, verIRI with
    | some o, some v => s!" {renderIRI o} {renderIRI v}"
    | some o, none => s!" {renderIRI o}"
    | none, _ => ""
  let impLines := imports.map fun imp => s!"  Import({renderIRI imp})\n"
  let declLines := decls.map fun d => s!"  {renderEntityDecl d}\n"
  let annotLines := annots.map fun a => s!"  {renderAnnotationAxiom a}\n"
  let axLines := ont.map fun ax => s!"  {renderAxiom ax}\n"
  let ruleLines := rules.map fun r => s!"  {renderSWRLRule r}\n"
  s!"{"".intercalate pfxLines}Ontology({header}\n{"".intercalate impLines}{"".intercalate declLines}{"".intercalate annotLines}{"".intercalate axLines}{"".intercalate ruleLines})\n"

/-- Explicit tag for every OWL 2 DL AST constructor in canonical S-expression form. -/
inductive ASTTag where
  | namedIndividual | anonymousIndividual
  | objectProperty | objectInverseOf
  | literal | facet
  | datatype | dataComplementOf | dataIntersectionOf | dataUnionOf | dataOneOf | datatypeRestriction
  | classIRI | objectComplementOf | objectIntersectionOf | objectUnionOf | objectOneOf
  | objectSomeValuesFrom | objectAllValuesFrom | objectHasValue | objectHasSelf
  | objectMinCardinality | objectMaxCardinality | objectExactCardinality
  | dataSomeValuesFrom | dataAllValuesFrom | dataHasValue
  | dataMinCardinality | dataMaxCardinality | dataExactCardinality
  | subClassOf | equivalentClasses | disjointClasses | disjointUnion
  | subObjectPropertyOf | subObjectPropertyChain | equivalentObjectProperties
  | disjointObjectProperties | inverseObjectProperties
  | objectPropertyDomain | objectPropertyRange
  | functionalObjectProperty | inverseFunctionalObjectProperty
  | reflexiveObjectProperty | irreflexiveObjectProperty
  | symmetricObjectProperty | asymmetricObjectProperty | transitiveObjectProperty
  | subDataPropertyOf | equivalentDataProperties | disjointDataProperties
  | dataPropertyDomain | dataPropertyRange | functionalDataProperty
  | datatypeDefinition | hasKey
  | sameIndividual | differentIndividuals
  | classAssertion | objectPropertyAssertion | negativeObjectPropertyAssertion
  | dataPropertyAssertion | negativeDataPropertyAssertion
  | ontology
  deriving DecidableEq, Repr, BEq

/-- Canonical structural S-expression representation for the full OWL 2 DL AST,
    providing total, proved-unambiguous structural encoding and decoding. -/
inductive SExpr where
  | tag (t : ASTTag)
  | atom (val : String)
  | nat (val : Nat)
  | list (items : List SExpr)
  deriving Repr, BEq

def encodeIRI (s : IRI) : SExpr := .atom s

def decodeIRI : SExpr → Option IRI
  | .atom s => some s
  | _ => none

def encodeIndividual : Individual → SExpr
  | .named iri => .list [.tag .namedIndividual, .atom iri]
  | .anonymous doc loc => .list [.tag .anonymousIndividual, .atom doc, .atom loc]

def decodeIndividual : SExpr → Option Individual
  | .list [.tag .namedIndividual, .atom iri] => some (.named iri)
  | .list [.tag .anonymousIndividual, .atom doc, .atom loc] => some (.anonymous doc loc)
  | _ => none

def encodeObjectProperty : ObjectProperty → SExpr
  | .named iri => .list [.tag .objectProperty, .atom iri]
  | .inverse iri => .list [.tag .objectInverseOf, .atom iri]

def decodeObjectProperty : SExpr → Option ObjectProperty
  | .list [.tag .objectProperty, .atom iri] => some (.named iri)
  | .list [.tag .objectInverseOf, .atom iri] => some (.inverse iri)
  | _ => none

def encodeLiteral : Literal → SExpr
  | ⟨lex, dt⟩ => .list [.tag .literal, .atom lex, .atom dt]

def decodeLiteral : SExpr → Option Literal
  | .list [.tag .literal, .atom lex, .atom dt] => some ⟨lex, dt⟩
  | _ => none

def encodeFacet : Facet → SExpr
  | ⟨f, b⟩ => .list [.tag .facet, .atom f, encodeLiteral b]

def decodeFacet : SExpr → Option Facet
  | .list [.tag .facet, .atom f, b] => (decodeLiteral b).map (Facet.mk f)
  | _ => none

def encodeDataRange : DataRange → SExpr
  | .datatype iri => .list [.tag .datatype, .atom iri]
  | .complement d => .list [.tag .dataComplementOf, encodeDataRange d]
  | .intersection a b => .list [.tag .dataIntersectionOf, encodeDataRange a, encodeDataRange b]
  | .union a b => .list [.tag .dataUnionOf, encodeDataRange a, encodeDataRange b]
  | .oneOf ls => .list [.tag .dataOneOf, .list (ls.map encodeLiteral)]
  | .restriction dt fs => .list [.tag .datatypeRestriction, .atom dt, .list (fs.map encodeFacet)]

def decodeDataRange : SExpr → Option DataRange
  | .list [.tag .datatype, .atom iri] => some (.datatype iri)
  | .list [.tag .dataComplementOf, d] => (decodeDataRange d).map .complement
  | .list [.tag .dataIntersectionOf, a, b] => do
    return .intersection (← decodeDataRange a) (← decodeDataRange b)
  | .list [.tag .dataUnionOf, a, b] => do
    return .union (← decodeDataRange a) (← decodeDataRange b)
  | .list [.tag .dataOneOf, .list ls] => (ls.mapM decodeLiteral).map .oneOf
  | .list [.tag .datatypeRestriction, .atom dt, .list fs] =>
    (fs.mapM decodeFacet).map (.restriction dt)
  | _ => none

def encodeClassExpr : ClassExpr → SExpr
  | .named iri => .list [.tag .classIRI, .atom iri]
  | .complement c => .list [.tag .objectComplementOf, encodeClassExpr c]
  | .intersection a b => .list [.tag .objectIntersectionOf, encodeClassExpr a, encodeClassExpr b]
  | .union a b => .list [.tag .objectUnionOf, encodeClassExpr a, encodeClassExpr b]
  | .oneOf inds => .list [.tag .objectOneOf, .list (inds.map encodeIndividual)]
  | .objectSome r c => .list [.tag .objectSomeValuesFrom, encodeObjectProperty r, encodeClassExpr c]
  | .objectAll r c => .list [.tag .objectAllValuesFrom, encodeObjectProperty r, encodeClassExpr c]
  | .objectValue r a => .list [.tag .objectHasValue, encodeObjectProperty r, encodeIndividual a]
  | .objectSelf r => .list [.tag .objectHasSelf, encodeObjectProperty r]
  | .objectMin n r c => .list [.tag .objectMinCardinality, .nat n, encodeObjectProperty r, encodeClassExpr c]
  | .objectMax n r c => .list [.tag .objectMaxCardinality, .nat n, encodeObjectProperty r, encodeClassExpr c]
  | .objectExact n r c => .list [.tag .objectExactCardinality, .nat n, encodeObjectProperty r, encodeClassExpr c]
  | .dataSome dp d => .list [.tag .dataSomeValuesFrom, .atom dp, encodeDataRange d]
  | .dataAll dp d => .list [.tag .dataAllValuesFrom, .atom dp, encodeDataRange d]
  | .dataValue dp l => .list [.tag .dataHasValue, .atom dp, encodeLiteral l]
  | .dataMin n dp d => .list [.tag .dataMinCardinality, .nat n, .atom dp, encodeDataRange d]
  | .dataMax n dp d => .list [.tag .dataMaxCardinality, .nat n, .atom dp, encodeDataRange d]
  | .dataExact n dp d => .list [.tag .dataExactCardinality, .nat n, .atom dp, encodeDataRange d]

def decodeClassExpr : SExpr → Option ClassExpr
  | .list [.tag .classIRI, .atom iri] => some (.named iri)
  | .list [.tag .objectComplementOf, c] => (decodeClassExpr c).map .complement
  | .list [.tag .objectIntersectionOf, a, b] => do
    return .intersection (← decodeClassExpr a) (← decodeClassExpr b)
  | .list [.tag .objectUnionOf, a, b] => do
    return .union (← decodeClassExpr a) (← decodeClassExpr b)
  | .list [.tag .objectOneOf, .list inds] => (inds.mapM decodeIndividual).map .oneOf
  | .list [.tag .objectSomeValuesFrom, r, c] => do
    return .objectSome (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .objectAllValuesFrom, r, c] => do
    return .objectAll (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .objectHasValue, r, a] => do
    return .objectValue (← decodeObjectProperty r) (← decodeIndividual a)
  | .list [.tag .objectHasSelf, r] => (decodeObjectProperty r).map .objectSelf
  | .list [.tag .objectMinCardinality, .nat n, r, c] => do
    return .objectMin n (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .objectMaxCardinality, .nat n, r, c] => do
    return .objectMax n (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .objectExactCardinality, .nat n, r, c] => do
    return .objectExact n (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .dataSomeValuesFrom, .atom dp, d] => (decodeDataRange d).map (.dataSome dp)
  | .list [.tag .dataAllValuesFrom, .atom dp, d] => (decodeDataRange d).map (.dataAll dp)
  | .list [.tag .dataHasValue, .atom dp, l] => (decodeLiteral l).map (.dataValue dp)
  | .list [.tag .dataMinCardinality, .nat n, .atom dp, d] => (decodeDataRange d).map (.dataMin n dp)
  | .list [.tag .dataMaxCardinality, .nat n, .atom dp, d] => (decodeDataRange d).map (.dataMax n dp)
  | .list [.tag .dataExactCardinality, .nat n, .atom dp, d] => (decodeDataRange d).map (.dataExact n dp)
  | _ => none

def encodeAxiom : Axiom → SExpr
  | .subClassOf a b => .list [.tag .subClassOf, encodeClassExpr a, encodeClassExpr b]
  | .equivalentClasses cs => .list [.tag .equivalentClasses, .list (cs.map encodeClassExpr)]
  | .disjointClasses cs => .list [.tag .disjointClasses, .list (cs.map encodeClassExpr)]
  | .disjointUnion h cs => .list [.tag .disjointUnion, .atom h, .list (cs.map encodeClassExpr)]
  | .subObjectProperty r s => .list [.tag .subObjectPropertyOf, encodeObjectProperty r, encodeObjectProperty s]
  | .subObjectPropertyChain rs s => .list [.tag .subObjectPropertyChain, .list (rs.map encodeObjectProperty), encodeObjectProperty s]
  | .equivalentObjectProperties rs => .list [.tag .equivalentObjectProperties, .list (rs.map encodeObjectProperty)]
  | .disjointObjectProperties rs => .list [.tag .disjointObjectProperties, .list (rs.map encodeObjectProperty)]
  | .inverseObjectProperties r s => .list [.tag .inverseObjectProperties, encodeObjectProperty r, encodeObjectProperty s]
  | .objectPropertyDomain r c => .list [.tag .objectPropertyDomain, encodeObjectProperty r, encodeClassExpr c]
  | .objectPropertyRange r c => .list [.tag .objectPropertyRange, encodeObjectProperty r, encodeClassExpr c]
  | .functionalObjectProperty r => .list [.tag .functionalObjectProperty, encodeObjectProperty r]
  | .inverseFunctionalObjectProperty r => .list [.tag .inverseFunctionalObjectProperty, encodeObjectProperty r]
  | .reflexiveObjectProperty r => .list [.tag .reflexiveObjectProperty, encodeObjectProperty r]
  | .irreflexiveObjectProperty r => .list [.tag .irreflexiveObjectProperty, encodeObjectProperty r]
  | .symmetricObjectProperty r => .list [.tag .symmetricObjectProperty, encodeObjectProperty r]
  | .asymmetricObjectProperty r => .list [.tag .asymmetricObjectProperty, encodeObjectProperty r]
  | .transitiveObjectProperty r => .list [.tag .transitiveObjectProperty, encodeObjectProperty r]
  | .subDataProperty r s => .list [.tag .subDataPropertyOf, .atom r, .atom s]
  | .equivalentDataProperties ds => .list [.tag .equivalentDataProperties, .list (ds.map encodeIRI)]
  | .disjointDataProperties ds => .list [.tag .disjointDataProperties, .list (ds.map encodeIRI)]
  | .dataPropertyDomain dp c => .list [.tag .dataPropertyDomain, .atom dp, encodeClassExpr c]
  | .dataPropertyRange dp d => .list [.tag .dataPropertyRange, .atom dp, encodeDataRange d]
  | .functionalDataProperty dp => .list [.tag .functionalDataProperty, .atom dp]
  | .datatypeDefinition dt d => .list [.tag .datatypeDefinition, .atom dt, encodeDataRange d]
  | .hasKey c os ds => .list [.tag .hasKey, encodeClassExpr c, .list (os.map encodeObjectProperty), .list (ds.map encodeIRI)]
  | .sameIndividuals inds => .list [.tag .sameIndividual, .list (inds.map encodeIndividual)]
  | .differentIndividuals inds => .list [.tag .differentIndividuals, .list (inds.map encodeIndividual)]
  | .classAssertion c a => .list [.tag .classAssertion, encodeClassExpr c, encodeIndividual a]
  | .objectAssertion r a b => .list [.tag .objectPropertyAssertion, encodeObjectProperty r, encodeIndividual a, encodeIndividual b]
  | .negativeObjectAssertion r a b => .list [.tag .negativeObjectPropertyAssertion, encodeObjectProperty r, encodeIndividual a, encodeIndividual b]
  | .dataAssertion dp a l => .list [.tag .dataPropertyAssertion, .atom dp, encodeIndividual a, encodeLiteral l]
  | .negativeDataAssertion dp a l => .list [.tag .negativeDataPropertyAssertion, .atom dp, encodeIndividual a, encodeLiteral l]

def decodeAxiom : SExpr → Option Axiom
  | .list [.tag .subClassOf, a, b] => do
    return .subClassOf (← decodeClassExpr a) (← decodeClassExpr b)
  | .list [.tag .equivalentClasses, .list cs] => (cs.mapM decodeClassExpr).map .equivalentClasses
  | .list [.tag .disjointClasses, .list cs] => (cs.mapM decodeClassExpr).map .disjointClasses
  | .list [.tag .disjointUnion, .atom h, .list cs] => (cs.mapM decodeClassExpr).map (.disjointUnion h)
  | .list [.tag .subObjectPropertyOf, r, s] => do
    return .subObjectProperty (← decodeObjectProperty r) (← decodeObjectProperty s)
  | .list [.tag .subObjectPropertyChain, .list rs, s] => do
    return .subObjectPropertyChain (← rs.mapM decodeObjectProperty) (← decodeObjectProperty s)
  | .list [.tag .equivalentObjectProperties, .list rs] =>
    (rs.mapM decodeObjectProperty).map .equivalentObjectProperties
  | .list [.tag .disjointObjectProperties, .list rs] =>
    (rs.mapM decodeObjectProperty).map .disjointObjectProperties
  | .list [.tag .inverseObjectProperties, r, s] => do
    return .inverseObjectProperties (← decodeObjectProperty r) (← decodeObjectProperty s)
  | .list [.tag .objectPropertyDomain, r, c] => do
    return .objectPropertyDomain (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .objectPropertyRange, r, c] => do
    return .objectPropertyRange (← decodeObjectProperty r) (← decodeClassExpr c)
  | .list [.tag .functionalObjectProperty, r] => (decodeObjectProperty r).map .functionalObjectProperty
  | .list [.tag .inverseFunctionalObjectProperty, r] => (decodeObjectProperty r).map .inverseFunctionalObjectProperty
  | .list [.tag .reflexiveObjectProperty, r] => (decodeObjectProperty r).map .reflexiveObjectProperty
  | .list [.tag .irreflexiveObjectProperty, r] => (decodeObjectProperty r).map .irreflexiveObjectProperty
  | .list [.tag .symmetricObjectProperty, r] => (decodeObjectProperty r).map .symmetricObjectProperty
  | .list [.tag .asymmetricObjectProperty, r] => (decodeObjectProperty r).map .asymmetricObjectProperty
  | .list [.tag .transitiveObjectProperty, r] => (decodeObjectProperty r).map .transitiveObjectProperty
  | .list [.tag .subDataPropertyOf, .atom r, .atom s] => some (.subDataProperty r s)
  | .list [.tag .equivalentDataProperties, .list ds] => (ds.mapM decodeIRI).map .equivalentDataProperties
  | .list [.tag .disjointDataProperties, .list ds] => (ds.mapM decodeIRI).map .disjointDataProperties
  | .list [.tag .dataPropertyDomain, .atom dp, c] => (decodeClassExpr c).map (.dataPropertyDomain dp)
  | .list [.tag .dataPropertyRange, .atom dp, d] => (decodeDataRange d).map (.dataPropertyRange dp)
  | .list [.tag .functionalDataProperty, .atom dp] => some (.functionalDataProperty dp)
  | .list [.tag .datatypeDefinition, .atom dt, d] => (decodeDataRange d).map (.datatypeDefinition dt)
  | .list [.tag .hasKey, c, .list os, .list ds] => do
    return .hasKey (← decodeClassExpr c) (← os.mapM decodeObjectProperty) (← ds.mapM decodeIRI)
  | .list [.tag .sameIndividual, .list inds] => (inds.mapM decodeIndividual).map .sameIndividuals
  | .list [.tag .differentIndividuals, .list inds] => (inds.mapM decodeIndividual).map .differentIndividuals
  | .list [.tag .classAssertion, c, a] => do
    return .classAssertion (← decodeClassExpr c) (← decodeIndividual a)
  | .list [.tag .objectPropertyAssertion, r, a, b] => do
    return .objectAssertion (← decodeObjectProperty r) (← decodeIndividual a) (← decodeIndividual b)
  | .list [.tag .negativeObjectPropertyAssertion, r, a, b] => do
    return .negativeObjectAssertion (← decodeObjectProperty r) (← decodeIndividual a) (← decodeIndividual b)
  | .list [.tag .dataPropertyAssertion, .atom dp, a, l] => do
    return .dataAssertion dp (← decodeIndividual a) (← decodeLiteral l)
  | .list [.tag .negativeDataPropertyAssertion, .atom dp, a, l] => do
    return .negativeDataAssertion dp (← decodeIndividual a) (← decodeLiteral l)
  | _ => none

def encodeOntology (o : Ontology) : SExpr :=
  .list [.tag .ontology, .list (o.map encodeAxiom)]

def decodeOntology : SExpr → Option Ontology
  | .list [.tag .ontology, .list axs] => axs.mapM decodeAxiom
  | _ => none

end Sabrina.OWL2.FunctionalSyntax
