import Sabrina.Calculi.Tableau.SROIQD.Termination.WiderDataCore
import Sabrina.Calculi.Tableau.SROIQD.Termination.StringFacets

/-! Exact Venn-cell sampling for string datatypes (`rdf:PlainLiteral`,
`xsd:string`, `xsd:normalizedString`, `xsd:token`, `xsd:language`,
`xsd:NMTOKEN`, `xsd:Name`, `xsd:NCName`) and `xsd:anyURI` with arbitrary
Boolean combinations of length facets, `xsd:pattern`, `rdf:langRange`, and
`DataOneOf` enumerations. -/

namespace Sabrina.OWL2.SROIQD.Termination.WiderData

open Sabrina.OWL2 Sabrina.OWL2.Datatypes Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.StringLanguage
open Sabrina.OWL2.SROIQD.Termination.TaggedStringSampling
open Sabrina.OWL2.SROIQD.Termination.StringFacets

/-! ### 1. Lexical datatype & facet admission predicates -/

def isStringDatatype (t : IRI) : Bool :=
  t == rdf "PlainLiteral" || t == xsd "string" || t == xsd "normalizedString" ||
  t == xsd "token" || t == xsd "language" || t == xsd "NMTOKEN" ||
  t == xsd "Name" || t == xsd "NCName"

def isLexicalDatatype (t : IRI) : Bool :=
  isStringDatatype t || t == xsd "anyURI"

def isStringFacetSupported (t : IRI) (f : Facet) : Bool :=
  match decodeLiteral f.bound with
  | none => false
  | some bound =>
    checkApplicableFacet t f.name bound &&
    if f.name == xsd "pattern" then
      match bound with
      | .plainLiteral pat "" => (parseCompleteRegex pat).isSome
      | _ => false
    else true

def isStringFacetExactAtom : DataRange → Bool
  | .datatype t => isLexicalDatatype t
  | .restriction t fs => isLexicalDatatype t && fs.all (isStringFacetSupported t)
  | _ => false

/-! ### 2. Exact regular constraints for all 8 string datatypes & exact words -/

def anyCharRegex : Regex := .pred (.neg .empty)

def exactWordRegex : List Char → Regex
  | [] => .eps
  | c :: rest => .seq (.pred (.interval c c)) (exactWordRegex rest)

def startsWithCharRegex (c : Char) : Regex :=
  .seq (.pred (.interval c c)) (.star anyCharRegex)

def endsWithCharRegex (c : Char) : Regex :=
  .seq (.star anyCharRegex) (.pred (.interval c c))

def containsCharRegex (c : Char) : Regex :=
  .seq (.star anyCharRegex) (.seq (.pred (.interval c c)) (.star anyCharRegex))

def containsDoubleCharRegex (c : Char) : Regex :=
  .seq (.star anyCharRegex)
    (.seq (.pred (.interval c c)) (.seq (.pred (.interval c c)) (.star anyCharRegex)))

def normClass : PatternClass :=
  .neg (.union (.interval '\r' '\r') (.union (.interval '\n' '\n') (.interval '\t' '\t')))

def normConstraint : Constraint :=
  .atom (.star (.pred normClass))

def tokenConstraint : Constraint :=
  .and normConstraint
    (.and (.not (.atom (startsWithCharRegex ' ')))
      (.and (.not (.atom (endsWithCharRegex ' ')))
        (.not (.atom (containsDoubleCharRegex ' ')))))

def nmtokenConstraint : Constraint :=
  .atom (.seq (.pred .nameChar) (.star (.pred .nameChar)))

def nameConstraint : Constraint :=
  .atom (.seq (.pred .nameStart) (.star (.pred .nameChar)))

def ncNameConstraint : Constraint :=
  .and nameConstraint (.not (.atom (containsCharRegex ':')))

def alphaClass : PatternClass :=
  .union (.interval 'a' 'z') (.interval 'A' 'Z')

def alnumClass : PatternClass :=
  .union alphaClass (.interval '0' '9')

def upToRegex (r : Regex) : Nat → Regex
  | 0 => .eps
  | n + 1 => .alt .eps (.seq r (upToRegex r n))

def subtagRegex (p : PatternClass) : Regex :=
  .seq (.pred p) (upToRegex (.pred p) 7)

private def languageRegex : Regex :=
  .seq (subtagRegex alphaClass) (.star (.seq (.pred (.interval '-' '-')) (subtagRegex alnumClass)))

def languageConstraint : Constraint :=
  .atom languageRegex

def universalFormula : Formula := .text (.not (.atom .empty))

def emptyFormula : Formula := .text (.atom .empty)

def strDatatypeFormula (t : IRI) : Formula :=
  if t == rdf "PlainLiteral" then universalFormula
  else if t == xsd "string" then .tag (.atom .eps)
  else if t == xsd "normalizedString" then .and (.tag (.atom .eps)) (.text normConstraint)
  else if t == xsd "token" then .and (.tag (.atom .eps)) (.text tokenConstraint)
  else if t == xsd "language" then .and (.tag (.atom .eps)) (.text languageConstraint)
  else if t == xsd "NMTOKEN" then .and (.tag (.atom .eps)) (.text nmtokenConstraint)
  else if t == xsd "Name" then .and (.tag (.atom .eps)) (.text nameConstraint)
  else if t == xsd "NCName" then .and (.tag (.atom .eps)) (.text ncNameConstraint)
  else emptyFormula

/-! ### 3. Compiling atoms and Venn partitions to `Formula` (for `.plainLiteral`) -/

def lengthConstraint (lf : LengthFacet) (n : Nat) : Constraint :=
  match lf with
  | .length => .atom (lengthPatternAux n)
  | .minLength => .atom (.seq (lengthPatternAux n) (.star anyCharRegex))
  | .maxLength => .not (.atom (.seq (lengthPatternAux (n + 1)) (.star anyCharRegex)))
where
  lengthPatternAux : Nat → Regex
    | 0 => .eps
    | k + 1 => .seq anyCharRegex (lengthPatternAux k)

def plainFacetFormula? (f : Facet) : Option Formula :=
  match decodeLiteral f.bound with
  | some (.number n) =>
    match lengthFacet f.name with
    | some lf => if n.den = 1 ∧ 0 ≤ n.num then some (.text (lengthConstraint lf n.num.toNat)) else none
    | none => none
  | some (.plainLiteral pat "") =>
    if f.name == xsd "pattern" then (parseCompleteRegex pat).map fun r => .text (.atom r)
    else if f.name == rdf "langRange" then some (.tag (.atom (langRangeRegex pat)))
    else none
  | _ => none

def foldPlainFacets? (acc : Formula) : List Facet → Option Formula
  | [] => some acc
  | f :: fs => (plainFacetFormula? f).bind fun phi => foldPlainFacets? (.and acc phi) fs

def oneOfPlainFormula : List Value → Formula
  | [] => emptyFormula
  | .plainLiteral s l :: rest =>
    .or (.and (.text (.atom (exactWordRegex s.toList))) (.tag (.atom (exactWordRegex l.toList))))
      (oneOfPlainFormula rest)
  | _ :: rest => oneOfPlainFormula rest

def plainAtomFormula? : DataRange → Option Formula
  | .datatype t =>
    if t == literalDatatype then some universalFormula else some (strDatatypeFormula t)
  | .restriction t fs =>
    if isStringDatatype t then foldPlainFacets? (strDatatypeFormula t) fs
    else some emptyFormula
  | .oneOf ls =>
    match decodeLiteralsList ls with
    | some vs => some (oneOfPlainFormula vs)
    | none => some emptyFormula
  | _ => some emptyFormula

def plainPartitionFormula? (pos neg : List DataRange) : Option Formula := do
  let p ← pos.foldrM (fun a acc => (plainAtomFormula? a).map (.and · acc)) universalFormula
  neg.foldrM (fun a acc => (plainAtomFormula? a).map fun phi => .and (.not phi) acc) p

def stringFacetPlainCandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  match plainPartitionFormula? pos neg with
  | some F => (F.sample K).map fun w => Value.plainLiteral (String.ofList w.1) (String.ofList w.2)
  | none => []

/-! ### 4. Compiling atoms and Venn partitions to `Constraint` (for `.anyURI`) -/

def universalConstraint : Constraint := .not (.atom .empty)

def emptyConstraint : Constraint := .atom .empty

def uriFacetConstraint? (f : Facet) : Option Constraint :=
  match decodeLiteral f.bound with
  | some (.number n) =>
    match lengthFacet f.name with
    | some lf => if n.den = 1 ∧ 0 ≤ n.num then some (lengthConstraint lf n.num.toNat) else none
    | none => none
  | some (.plainLiteral pat "") =>
    if f.name == xsd "pattern" then (parseCompleteRegex pat).map Constraint.atom
    else none
  | _ => none

def foldURIFacets? (acc : Constraint) : List Facet → Option Constraint
  | [] => some acc
  | f :: fs => (uriFacetConstraint? f).bind fun c => foldURIFacets? (.and acc c) fs

def oneOfURIConstraint : List Value → Constraint
  | [] => emptyConstraint
  | .anyURI s :: rest => .or (.atom (exactWordRegex s.toList)) (oneOfURIConstraint rest)
  | _ :: rest => oneOfURIConstraint rest

def uriAtomConstraint? : DataRange → Option Constraint
  | .datatype t =>
    if t == literalDatatype || t == xsd "anyURI" then some universalConstraint
    else some emptyConstraint
  | .restriction t fs =>
    if t == xsd "anyURI" then foldURIFacets? universalConstraint fs
    else some emptyConstraint
  | .oneOf ls =>
    match decodeLiteralsList ls with
    | some vs => some (oneOfURIConstraint vs)
    | none => some emptyConstraint
  | _ => some emptyConstraint

def uriPartitionConstraint? (pos neg : List DataRange) : Option Constraint := do
  let p ← pos.foldrM (fun a acc => (uriAtomConstraint? a).map (.and · acc)) universalConstraint
  neg.foldrM (fun a acc => (uriAtomConstraint? a).map fun c => .and (.not c) acc) p

def stringFacetURICandidates (K : Nat) (pos neg : List DataRange) : List Value :=
  match uriPartitionConstraint? pos neg with
  | some C => (UnicodeStringSampling.sample C K).map fun w => Value.anyURI (String.ofList w)
  | none => []

end Sabrina.OWL2.SROIQD.Termination.WiderData
