import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.Data.Datatypes.Lexical
import Sabrina.Semantics.Data.Datatypes.DecimalSpace
import Sabrina.Semantics.Data.Datatypes.Extended
import Proofs.Semantics.Data.Datatypes.Lexical

/-! The OWL 2 DL datatype map: Boolean, exact numeric (`owl:real`,
`owl:rational`, `xsd:decimal`, `xsd:integer` and its 12 named subtypes),
floating-point (`xsd:float`, `xsd:double`), string family (`rdf:PlainLiteral`,
`xsd:string` and its 6 named subtypes), `xsd:anyURI`, binary (`xsd:hexBinary`,
`xsd:base64Binary`), date/time (`xsd:dateTime`, `xsd:dateTimeStamp`), and
`rdf:XMLLiteral`. -/

namespace Sabrina.OWL2.Datatypes

def xsd (name : String) : IRI := "http://www.w3.org/2001/XMLSchema#" ++ name

def rdf (name : String) : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ name

inductive Value where
  | boolean (v : Bool)
  | number (v : Rat)
  | float (v : FloatVal)
  | double (v : FloatVal)
  | plainLiteral (text : String) (lang : String)
  | anyURI (v : String)
  | hexBinary (bytes : List UInt8)
  | base64Binary (bytes : List UInt8)
  | dateTime (v : DateTimeVal)
  | xmlLiteral (raw : String)
  /-- An irrational witness immediately above the anchor in comparisons with
  rational facet bounds. Realization into an ordered real domain uses the
  finitely many facet bounds of the ontology. -/
  | irrational (anchor : Rat)
  deriving DecidableEq, Repr

/-- Integer values are the denominator-one rationals in the same carrier. -/
abbrev Value.integer (v : Int) : Value := .number (Rat.ofInt v)

/-- `xsd:string` values are `rdf:PlainLiteral` values with an empty language tag. -/
abbrev Value.string (s : String) : Value := .plainLiteral s ""

def owlReal : IRI := "http://www.w3.org/2002/07/owl#real"

def owlRational : IRI := "http://www.w3.org/2002/07/owl#rational"

structure IntegerBounds where
  lower : Option Int := none
  upper : Option Int := none
  deriving DecidableEq, Repr

def IntegerBounds.contains (bounds : IntegerBounds) (n : Int) : Prop :=
  (bounds.lower.elim True (· ≤ n)) ∧ (bounds.upper.elim True (n ≤ ·))

def IntegerBounds.intersect (a b : IntegerBounds) : IntegerBounds :=
  { lower := match a.lower, b.lower with
      | none, y => y
      | x, none => x
      | some x, some y => some (max x y),
    upper := match a.upper, b.upper with
      | none, y => y
      | x, none => x
      | some x, some y => some (min x y) }

instance (bounds : IntegerBounds) (n : Int) : Decidable (bounds.contains n) := by
  rcases bounds with ⟨lower,upper⟩
  cases lower <;> cases upper <;> unfold IntegerBounds.contains <;> dsimp <;> infer_instance

private def signedBounds (bits : Nat) : IntegerBounds :=
  let magnitude : Int := 2 ^ (bits - 1)
  ⟨some (-magnitude),some (magnitude - 1)⟩

private def unsignedBounds (bits : Nat) : IntegerBounds :=
  ⟨some 0,some (2 ^ bits - 1)⟩

private def integerDatatypes : List (IRI × IntegerBounds) :=
  [(xsd "integer", {}),
   (xsd "nonNegativeInteger", { lower := some 0 }),
   (xsd "nonPositiveInteger", { upper := some 0 }),
   (xsd "positiveInteger", { lower := some 1 }),
   (xsd "negativeInteger", { upper := some (-1) }),
   (xsd "long", signedBounds 64),
   (xsd "int", signedBounds 32),
   (xsd "short", signedBounds 16),
   (xsd "byte", signedBounds 8),
   (xsd "unsignedLong", unsignedBounds 64),
   (xsd "unsignedInt", unsignedBounds 32),
   (xsd "unsignedShort", unsignedBounds 16),
   (xsd "unsignedByte", unsignedBounds 8)]

def integerBounds (t : IRI) : Option IntegerBounds := integerDatatypes.lookup t

inductive StringKind where
  | plainLiteral
  | string
  | normalizedString
  | token
  | language
  | nmtoken
  | name
  | ncname

def StringKind.accepts : StringKind → String → String → Bool
  | .plainLiteral, _, _ => true
  | .string, _, lang => lang.isEmpty
  | .normalizedString, s, lang => lang.isEmpty && isNormalizedString s
  | .token, s, lang => lang.isEmpty && isToken s
  | .language, s, lang => lang.isEmpty && isLanguageTag s
  | .nmtoken, s, lang => lang.isEmpty && isNMTOKEN s
  | .name, s, lang => lang.isEmpty && isName s
  | .ncname, s, lang => lang.isEmpty && isNCName s

inductive Datatype where
  | boolean
  | integer (bounds : IntegerBounds)
  | decimal
  | rational
  | real
  | float
  | double
  | str (kind : StringKind)
  | anyURI
  | hexBinary
  | base64Binary
  | dateTime (requireTz : Bool)
  | xmlLiteral

def findDatatype (t : IRI) : Option Datatype :=
  if t = xsd "boolean" then some .boolean
  else if t = xsd "decimal" then some .decimal
  else if t = owlRational then some .rational
  else if t = owlReal then some .real
  else if t = xsd "float" then some .float
  else if t = xsd "double" then some .double
  else if t = rdf "PlainLiteral" then some (.str .plainLiteral)
  else if t = xsd "string" then some (.str .string)
  else if t = xsd "normalizedString" then some (.str .normalizedString)
  else if t = xsd "token" then some (.str .token)
  else if t = xsd "language" then some (.str .language)
  else if t = xsd "NMTOKEN" then some (.str .nmtoken)
  else if t = xsd "Name" then some (.str .name)
  else if t = xsd "NCName" then some (.str .ncname)
  else if t = xsd "anyURI" then some .anyURI
  else if t = xsd "hexBinary" then some .hexBinary
  else if t = xsd "base64Binary" then some .base64Binary
  else if t = xsd "dateTime" then some (.dateTime false)
  else if t = xsd "dateTimeStamp" then some (.dateTime true)
  else if t = rdf "XMLLiteral" then some .xmlLiteral
  else (integerBounds t).map .integer

def supportedDatatype (t : IRI) : Bool := (findDatatype t).isSome

def Datatype.contains : Datatype → Value → Prop
  | .boolean, .boolean _ => True
  | .integer bounds, .number q => q.den = 1 ∧ bounds.contains q.num
  | .decimal, .number q => DecimalValue q
  | .rational, .number _ => True
  | .real, .number _ => True
  | .real, .irrational q => DecimalValue q ∧ q.den ≠ 1
  | .float, .float v => FloatFormat.binary32.contains v
  | .double, .double v => FloatFormat.binary64.contains v
  | .str kind, .plainLiteral s lang => kind.accepts s lang = true
  | .anyURI, .anyURI _ => True
  | .hexBinary, .hexBinary _ => True
  | .base64Binary, .base64Binary _ => True
  | .dateTime reqTz, .dateTime dt => dt.valid ∧ (reqTz = false ∨ dt.hasTimezone = true)
  | .xmlLiteral, .xmlLiteral s => checkCanonicalXMLLiteral s = true
  | _, _ => False

instance (t : Datatype) (v : Value) : Decidable (t.contains v) := by
  cases t <;> cases v <;> unfold Datatype.contains <;> infer_instance

def valueSpace (t : IRI) (v : Value) : Prop :=
  ∃ datatype, findDatatype t = some datatype ∧ datatype.contains v

def checkValue (t : IRI) (v : Value) : Bool :=
  match findDatatype t with
  | some datatype => decide (datatype.contains v)
  | none => false

/-- Pre-resolve `findDatatype t` once and return a fast value predicate equal to `checkValue t`. -/
def compileCheckValue (t : IRI) : Value → Bool :=
  match findDatatype t with
  | some datatype => fun v => decide (datatype.contains v)
  | none => fun _ => false

def Datatype.parse : Datatype → String → Option Value
  | .boolean, raw => (parseBoolean raw).map .boolean
  | .integer _, raw => (parseInteger raw).map Value.integer
  | .decimal, raw => (parseDecimal raw).map .number
  | .rational, raw => (parseRational raw).map .number
  | .real, _ => none
  | .float, raw => (parseFloatVal raw).map .float
  | .double, raw => (parseFloatVal raw .binary64).map .double
  | .str .plainLiteral, raw => (parsePlainLiteral raw).map fun (s, l) => .plainLiteral s l
  | .str _, raw => some (.plainLiteral raw "")
  | .anyURI, raw => some (.anyURI raw)
  | .hexBinary, raw => (parseHexBinary raw).map .hexBinary
  | .base64Binary, raw => (parseBase64Binary raw).map .base64Binary
  | .dateTime reqTz, raw => (parseDateTime reqTz raw).map .dateTime
  | .xmlLiteral, raw => if checkCanonicalXMLLiteral raw then some (.xmlLiteral raw) else none

def Datatype.lexical : Datatype → String → Value → Prop
  | .boolean, raw, .boolean b => BooleanLexical raw b
  | .integer _, raw, .number q => ∃ z, IntegerLexical raw z ∧ Rat.ofInt z = q
  | .decimal, raw, .number q => DecimalLexical raw q
  | .rational, raw, .number q => RationalLexical raw q
  | .float, raw, .float fv => parseFloatVal raw = some fv
  | .double, raw, .double fv => parseFloatVal raw .binary64 = some fv
  | .str .plainLiteral, raw, .plainLiteral s lang => parsePlainLiteral raw = some (s, lang)
  | .str _, raw, .plainLiteral s lang => raw = s ∧ lang = ""
  | .anyURI, raw, .anyURI s => raw = s
  | .hexBinary, raw, .hexBinary bs => parseHexBinary raw = some bs
  | .base64Binary, raw, .base64Binary bs => parseBase64Binary raw = some bs
  | .dateTime reqTz, raw, .dateTime dt => parseDateTime reqTz raw = some dt
  | .xmlLiteral, raw, .xmlLiteral s => raw = s ∧ checkCanonicalXMLLiteral raw = true
  | _, _, _ => False

private theorem parse_iff (t : Datatype) (raw : String) (v : Value) :
    t.parse raw = some v ↔ t.lexical raw v := by
  cases t with
  | str kind =>
    cases kind <;> cases v <;>
      simp [Datatype.parse, Datatype.lexical, Option.map_eq_some_iff]
  | _ =>
    cases v <;>
      simp [Datatype.parse, Datatype.lexical, Option.map_eq_some_iff, parseBoolean_iff,
        parseInteger_iff, parseDecimal_iff, parseRational_iff, Value.integer, and_comm]

def decodeLiteral (l : Literal) : Option Value := do
  let datatype ← findDatatype l.datatype
  let v ← datatype.parse l.lexical
  if datatype.contains v then some v else none

def LiteralDenotes (l : Literal) (v : Value) : Prop :=
  ∃ datatype, findDatatype l.datatype = some datatype ∧
    datatype.lexical l.lexical v ∧ datatype.contains v

theorem decodeLiteral_iff (l : Literal) (v : Value) :
    decodeLiteral l = some v ↔ LiteralDenotes l v := by
  constructor
  · intro h
    obtain ⟨datatype,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨parsed,hp,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hv
      cases h
      exact ⟨datatype,ht,(parse_iff _ _ _).mp hp,hv⟩
    · cases h
  · rintro ⟨datatype,ht,hp,hv⟩
    simp [decodeLiteral, ht, (parse_iff _ _ _).mpr hp, hv]

/-- The built-in proper subtypes of `xsd:string`. -/
def isStringSubtype (t : IRI) : Bool :=
  match findDatatype t with
  | some (.str .plainLiteral) | some (.str .string) => false
  | some (.str _) => true
  | _ => false

inductive OrderFacet where
  | minInclusive | maxInclusive | minExclusive | maxExclusive
  deriving DecidableEq, Repr

def orderFacet (f : IRI) : Option OrderFacet :=
  ([(xsd "minInclusive",.minInclusive), (xsd "maxInclusive",.maxInclusive),
    (xsd "minExclusive",.minExclusive), (xsd "maxExclusive",.maxExclusive)]
    : List (IRI × OrderFacet)).lookup f

def OrderFacet.holds : OrderFacet → Rat → Rat → Prop
  | .minInclusive, bound, value => bound ≤ value
  | .maxInclusive, bound, value => value ≤ bound
  | .minExclusive, bound, value => bound < value
  | .maxExclusive, bound, value => value < bound

instance (facet : OrderFacet) (bound value : Rat) : Decidable (facet.holds bound value) := by
  cases facet <;> unfold OrderFacet.holds <;> infer_instance

/-- Order tests at an irrational witness with rational anchor `q`. The
  witness has the same side as `q` at unequal bounds and is above `q`. -/
def OrderFacet.holdsAbove : OrderFacet → Rat → Rat → Prop
  | .minInclusive, bound, q | .minExclusive, bound, q => bound ≤ q
  | .maxInclusive, bound, q | .maxExclusive, bound, q => q < bound

instance (facet : OrderFacet) (bound q : Rat) : Decidable (facet.holdsAbove bound q) := by
  cases facet <;> unfold OrderFacet.holdsAbove <;> infer_instance

inductive LengthFacet where
  | length | minLength | maxLength
  deriving DecidableEq, Repr

def lengthFacet (f : IRI) : Option LengthFacet :=
  ([(xsd "length", .length), (xsd "minLength", .minLength), (xsd "maxLength", .maxLength)]
    : List (IRI × LengthFacet)).lookup f

def LengthFacet.holds : LengthFacet → Nat → String → Prop
  | .length, n, s => s.length = n
  | .minLength, n, s => n ≤ s.length
  | .maxLength, n, s => s.length ≤ n

instance (facet : LengthFacet) (n : Nat) (s : String) : Decidable (facet.holds n s) := by
  cases facet <;> unfold LengthFacet.holds <;> infer_instance

def OrderFacet.holdsFloat : OrderFacet → FloatVal → FloatVal → Bool
  | .minInclusive, bound, value => bound.le value
  | .maxInclusive, bound, value => value.le bound
  | .minExclusive, bound, value => bound.lt value
  | .maxExclusive, bound, value => value.lt bound

def OrderFacet.holdsDateTime : OrderFacet → DateTimeVal → DateTimeVal → Bool
  | .minInclusive, bound, value => bound.le value
  | .maxInclusive, bound, value => value.le bound
  | .minExclusive, bound, value => bound.lt value
  | .maxExclusive, bound, value => value.lt bound

def LengthFacet.holdsNat : LengthFacet → Nat → Nat → Prop
  | .length, n, len => len = n
  | .minLength, n, len => n ≤ len
  | .maxLength, n, len => len ≤ n

instance (facet : LengthFacet) (n len : Nat) : Decidable (facet.holdsNat n len) := by
  cases facet <;> unfold LengthFacet.holdsNat <;> infer_instance

def applicableFacet (t f : IRI) (bound : Value) : Prop :=
  match findDatatype t, bound with
  | some (.integer _), .number _ | some .decimal, .number _ | some .rational, .number _ | some .real, .number _ =>
    (orderFacet f).isSome
  | some .float, .float _ | some .double, .double _ =>
    (orderFacet f).isSome
  | some (.dateTime _), .dateTime _ =>
    (orderFacet f).isSome
  | some (.str _), .number q | some .anyURI, .number q | some .hexBinary, .number q | some .base64Binary, .number q =>
    q.den = 1 ∧ 0 ≤ q.num ∧ (lengthFacet f).isSome
  | some (.str .plainLiteral), .plainLiteral pat lang =>
    lang = "" ∧ ((f = xsd "pattern" ∧ (parseCompleteRegex pat).isSome = true) ∨ f = rdf "langRange")
  | some (.str _), .plainLiteral pat lang | some .anyURI, .plainLiteral pat lang =>
    lang = "" ∧ f = xsd "pattern" ∧ (parseCompleteRegex pat).isSome = true
  | _, _ => False

def checkApplicableFacet (t f : IRI) (bound : Value) : Bool :=
  match findDatatype t, bound with
  | some (.integer _), .number _ | some .decimal, .number _ | some .rational, .number _ | some .real, .number _ =>
    (orderFacet f).isSome
  | some .float, .float _ | some .double, .double _ =>
    (orderFacet f).isSome
  | some (.dateTime _), .dateTime _ =>
    (orderFacet f).isSome
  | some (.str _), .number q | some .anyURI, .number q | some .hexBinary, .number q | some .base64Binary, .number q =>
    decide (q.den = 1 ∧ 0 ≤ q.num) && (lengthFacet f).isSome
  | some (.str .plainLiteral), .plainLiteral pat lang =>
    lang == "" && ((f == xsd "pattern" && (parseCompleteRegex pat).isSome) || f == rdf "langRange")
  | some (.str _), .plainLiteral pat lang | some .anyURI, .plainLiteral pat lang =>
    lang == "" && f == xsd "pattern" && (parseCompleteRegex pat).isSome
  | _, _ => false

def facetSpace (t f : IRI) : Value → Value → Prop
  | .number b, .number v =>
    valueSpace t (.number v) ∧ ∃ order, orderFacet f = some order ∧ order.holds b v
  | .number b, .irrational q =>
    valueSpace t (.irrational q) ∧ ∃ order, orderFacet f = some order ∧ order.holdsAbove b q
  | .float b, .float v =>
    valueSpace t (.float v) ∧ ∃ order, orderFacet f = some order ∧ order.holdsFloat b v = true
  | .double b, .double v =>
    valueSpace t (.double v) ∧ ∃ order, orderFacet f = some order ∧ order.holdsFloat b v = true
  | .dateTime b, .dateTime v =>
    valueSpace t (.dateTime v) ∧ ∃ order, orderFacet f = some order ∧ order.holdsDateTime b v = true
  | .number b, .plainLiteral s lang =>
    b.den = 1 ∧ 0 ≤ b.num ∧ valueSpace t (.plainLiteral s lang) ∧
      ∃ lf, lengthFacet f = some lf ∧ lf.holds b.num.toNat s
  | .number b, .anyURI s =>
    b.den = 1 ∧ 0 ≤ b.num ∧ valueSpace t (.anyURI s) ∧
      ∃ lf, lengthFacet f = some lf ∧ lf.holds b.num.toNat s
  | .number b, .hexBinary bs =>
    b.den = 1 ∧ 0 ≤ b.num ∧ valueSpace t (.hexBinary bs) ∧
      ∃ lf, lengthFacet f = some lf ∧ lf.holdsNat b.num.toNat bs.length
  | .number b, .base64Binary bs =>
    b.den = 1 ∧ 0 ≤ b.num ∧ valueSpace t (.base64Binary bs) ∧
      ∃ lf, lengthFacet f = some lf ∧ lf.holdsNat b.num.toNat bs.length
  | .plainLiteral pat langB, .plainLiteral s lang =>
    langB = "" ∧ valueSpace t (.plainLiteral s lang) ∧
      ((f = xsd "pattern" ∧ matchesPattern pat s = true) ∨
       (f = rdf "langRange" ∧ matchesLangRange pat lang = true))
  | .plainLiteral pat langB, .anyURI s =>
    langB = "" ∧ valueSpace t (.anyURI s) ∧ f = xsd "pattern" ∧ matchesPattern pat s = true
  | _, _ => False

def checkFacet (t f : IRI) : Value → Value → Bool
  | .number b, .number v =>
    match orderFacet f with
    | some order => checkValue t (.number v) && decide (order.holds b v)
    | none => false
  | .number b, .irrational q =>
    match orderFacet f with
    | some order => checkValue t (.irrational q) && decide (order.holdsAbove b q)
    | none => false
  | .float b, .float v =>
    match orderFacet f with
    | some order => checkValue t (.float v) && order.holdsFloat b v
    | none => false
  | .double b, .double v =>
    match orderFacet f with
    | some order => checkValue t (.double v) && order.holdsFloat b v
    | none => false
  | .dateTime b, .dateTime v =>
    match orderFacet f with
    | some order => checkValue t (.dateTime v) && order.holdsDateTime b v
    | none => false
  | .number b, .plainLiteral s lang =>
    match lengthFacet f with
    | some lf => decide (b.den = 1 ∧ 0 ≤ b.num) && checkValue t (.plainLiteral s lang) &&
        decide (lf.holds b.num.toNat s)
    | none => false
  | .number b, .anyURI s =>
    match lengthFacet f with
    | some lf => decide (b.den = 1 ∧ 0 ≤ b.num) && checkValue t (.anyURI s) &&
        decide (lf.holds b.num.toNat s)
    | none => false
  | .number b, .hexBinary bs =>
    match lengthFacet f with
    | some lf => decide (b.den = 1 ∧ 0 ≤ b.num) && checkValue t (.hexBinary bs) &&
        decide (lf.holdsNat b.num.toNat bs.length)
    | none => false
  | .number b, .base64Binary bs =>
    match lengthFacet f with
    | some lf => decide (b.den = 1 ∧ 0 ≤ b.num) && checkValue t (.base64Binary bs) &&
        decide (lf.holdsNat b.num.toNat bs.length)
    | none => false
  | .plainLiteral pat langB, .plainLiteral s lang =>
    langB == "" && checkValue t (.plainLiteral s lang) &&
      ((f == xsd "pattern" && matchesPattern pat s) ||
       (f == rdf "langRange" && matchesLangRange pat lang))
  | .plainLiteral pat langB, .anyURI s =>
    langB == "" && checkValue t (.anyURI s) && f == xsd "pattern" && matchesPattern pat s
  | _, _ => false

def datatypeMap : DatatypeMap where
  Value := Value
  builtin t := supportedDatatype t = true
  valueSpace := valueSpace
  lexicalValue := decodeLiteral
  applicableFacet := applicableFacet
  facetSpace := facetSpace
  literal_not_builtin := by decide
  lexical_typed := by
    intro l v hv
    obtain ⟨datatype,ht,_,hc⟩ := (decodeLiteral_iff l v).mp hv
    exact ⟨by simp [supportedDatatype, ht],⟨datatype,ht,hc⟩⟩
  facet_typed := by
    intro _ _ b v _ hv
    cases b <;> cases v
    case number.number => exact hv.1
    case number.irrational => exact hv.1
    case float.float => exact hv.1
    case double.double => exact hv.1
    case dateTime.dateTime => exact hv.1
    case number.plainLiteral => exact hv.2.2.1
    case number.anyURI => exact hv.2.2.1
    case number.hexBinary => exact hv.2.2.1
    case number.base64Binary => exact hv.2.2.1
    case plainLiteral.plainLiteral => exact hv.2.1
    case plainLiteral.anyURI => exact hv.2.1
    all_goals exact False.elim hv

end Sabrina.OWL2.Datatypes
