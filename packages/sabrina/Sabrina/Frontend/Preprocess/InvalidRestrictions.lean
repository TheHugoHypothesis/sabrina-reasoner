import Sabrina.Semantics.Data.Datatypes
import Sabrina.Semantics.Rules.SWRL

/-! # Datatype restrictions that OWL 2 does not allow

OWL 2 gives no meaning to `xsd:string` restricted by the malformed pattern `\~`, or to `xsd:float` with a bound of type
`xsd:double`. Outside the strict profile such a restriction is read as its valid part together with a datatype nobody
knows anything about (`read`), and the answer says so. Whatever follows from this reading follows from the document
itself, whatever the restriction means (`Proofs/Frontend/Preprocess/InvalidRestrictions.lean`). -/

namespace Sabrina.OWL2.InvalidRestrictions

open Sabrina.OWL2 Sabrina.OWL2.SWRL
open Sabrina.OWL2.Datatypes

/-! ## All data ranges of an axiom or a rule -/

def mapClass (f : DataRange → DataRange) : ClassExpr → ClassExpr
  | .complement c => .complement (mapClass f c)
  | .intersection a b => .intersection (mapClass f a) (mapClass f b)
  | .union a b => .union (mapClass f a) (mapClass f b)
  | .objectSome r c => .objectSome r (mapClass f c)
  | .objectAll r c => .objectAll r (mapClass f c)
  | .objectMin n r c => .objectMin n r (mapClass f c)
  | .objectMax n r c => .objectMax n r (mapClass f c)
  | .objectExact n r c => .objectExact n r (mapClass f c)
  | .dataSome r d => .dataSome r (f d)
  | .dataAll r d => .dataAll r (f d)
  | .dataMin n r d => .dataMin n r (f d)
  | .dataMax n r d => .dataMax n r (f d)
  | .dataExact n r d => .dataExact n r (f d)
  | c => c

def mapAxiom (f : DataRange → DataRange) : Axiom → Axiom
  | .subClassOf a b => .subClassOf (mapClass f a) (mapClass f b)
  | .equivalentClasses cs => .equivalentClasses (cs.map (mapClass f))
  | .disjointClasses cs => .disjointClasses (cs.map (mapClass f))
  | .disjointUnion h cs => .disjointUnion h (cs.map (mapClass f))
  | .objectPropertyDomain r c => .objectPropertyDomain r (mapClass f c)
  | .objectPropertyRange r c => .objectPropertyRange r (mapClass f c)
  | .dataPropertyDomain r c => .dataPropertyDomain r (mapClass f c)
  | .dataPropertyRange r d => .dataPropertyRange r (f d)
  | .datatypeDefinition t d => .datatypeDefinition t (f d)
  | .hasKey c rs ds => .hasKey (mapClass f c) rs ds
  | .classAssertion c a => .classAssertion (mapClass f c) a
  | ax => ax

def mapAtom (f : DataRange → DataRange) : SWRLAtom → SWRLAtom
  | .classAtom c x => .classAtom (mapClass f c) x
  | .dataRangeAtom d x => .dataRangeAtom (f d) x
  | a => a

def mapRule (f : DataRange → DataRange) (r : SWRLRule) : SWRLRule :=
  ⟨r.body.map (mapAtom f), r.head.map (mapAtom f)⟩

def classRanges : ClassExpr → List DataRange
  | .complement c | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c
  | .objectExact _ _ c => classRanges c
  | .intersection a b | .union a b => classRanges a ++ classRanges b
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d | .dataExact _ _ d => [d]
  | _ => []

def axiomRanges : Axiom → List DataRange
  | .subClassOf a b => classRanges a ++ classRanges b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classRanges
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c | .hasKey c _ _
  | .classAssertion c _ => classRanges c
  | .dataPropertyRange _ d => [d]
  | .datatypeDefinition t d => [.datatype t, d]
  | _ => []

def atomRanges : SWRLAtom → List DataRange
  | .classAtom c _ => classRanges c
  | .dataRangeAtom d _ => [d]
  | _ => []

def ruleRanges (r : SWRLRule) : List DataRange :=
  r.body.flatMap atomRanges ++ r.head.flatMap atomRanges

/-! ## The reading -/

/-- Whether OWL 2 allows the facet `f` on the datatype `t`: a literal the facet takes, and for `xsd:pattern` a regular
expression. -/
def allowed (t : IRI) (f : Facet) : Bool :=
  match decodeLiteral f.bound with
  | some v => checkApplicableFacet t f.name v
  | none => false

/-- `s` with an end that no other part of it can be taken for, so that different restrictions get different names. -/
def part (s : String) : List Char :=
  s.toList.flatMap (fun c => if c == '|' || c == '\\' then ['\\', c] else [c]) ++ ['|']

def marker : List Char := "urn:sabrina:unknown-restriction:".toList

/-- The name of the datatype that stands for the facets `fs` on `t`. -/
def unknown (t : IRI) (fs : List Facet) : IRI :=
  String.ofList (marker ++ part t ++
    fs.flatMap fun f => part f.name ++ part f.bound.lexical ++ part f.bound.datatype)

def isUnknown (t : IRI) : Bool := marker.isPrefixOf t.toList

/-- `d` with every facet that OWL 2 does not allow read as an unknown datatype. -/
def read : DataRange → DataRange
  | .complement d => .complement (read d)
  | .intersection a b => .intersection (read a) (read b)
  | .union a b => .union (read a) (read b)
  | .restriction t fs =>
    if fs.all (allowed t) then .restriction t fs
    else
      let known := match fs.filter (allowed t) with
        | [] => .datatype t
        | good => .restriction t good
      .intersection known (.datatype (unknown t (fs.filter fun f => !allowed t f)))
  | d => d

/-- The facets of `d` that OWL 2 does not allow, with the datatypes they restrict. -/
def invalid : DataRange → List (IRI × Facet)
  | .complement d => invalid d
  | .intersection a b | .union a b => invalid a ++ invalid b
  | .restriction t fs => (fs.filter fun f => !allowed t f).map (t, ·)
  | _ => []

/-- `d` does not use the names that `read` gives. -/
def avoids : DataRange → Bool
  | .datatype t | .restriction t _ => !isUnknown t
  | .complement d => avoids d
  | .intersection a b | .union a b => avoids a && avoids b
  | .oneOf _ => true

/-- One line for the reader of an answer about a document with the facet `f` on `t`. -/
def warning (t : IRI) (f : Facet) : String :=
  let why := match decodeLiteral f.bound with
    | none => "its value cannot be read"
    | some (.plainLiteral pat "") =>
      if f.name == xsd "pattern" && (parseCompleteRegex pat).isNone &&
          match findDatatype t with | some (.str _) | some .anyURI => true | _ => false then
        "its pattern is malformed"
      else "the datatype does not take it"
    | some _ => "the datatype does not take it"
  s!"facet <{f.name}> \"{f.bound.lexical}\"^^<{f.bound.datatype}> on <{t}> is not allowed in OWL 2 ({why}) \
and was read as an unknown datatype"

end Sabrina.OWL2.InvalidRestrictions
