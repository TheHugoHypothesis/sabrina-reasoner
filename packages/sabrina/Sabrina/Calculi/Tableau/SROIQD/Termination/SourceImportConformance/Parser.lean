import Sabrina.Semantics.OWL2.WellFormed
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision
import Sabrina.Calculi.Tableau.SROIQD.Termination.XMLLiteralValidation

namespace Sabrina.OWL2.SROIQD.Termination.SourceImport

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

/-! ### 1. Total Tokenizer for W3C OWL 2 Functional-Style Syntax -/

inductive SrcToken where
  | lparen
  | rparen
  | eq
  | caret2
  | atSign
  | iri (val : String)
  | str (val : String)
  | ident (val : String)
  deriving Repr, BEq, DecidableEq

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == ':' || c == '.' || c == '#' || c == '/'

def skipComment : List Char → List Char
  | [] => []
  | c :: rest => if c == '\n' then rest else skipComment rest

private theorem skipComment_length_le (cs : List Char) : (skipComment cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [skipComment]
  | cons c rest ih =>
    simp only [skipComment, List.length_cons]
    split
    · exact Nat.le_succ _
    · exact Nat.le_succ_of_le ih

def readUntilGT : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | c :: rest, acc =>
    if c = '>' then some (String.ofList acc.reverse, rest)
    else readUntilGT rest (c :: acc)

private theorem readUntilGT_length_lt {cs acc : List Char} {s : String} {rem : List Char}
    (h : readUntilGT cs acc = some (s, rem)) : rem.length < cs.length := by
  induction cs generalizing acc with
  | nil => simp [readUntilGT] at h
  | cons c rest ih =>
    simp only [readUntilGT] at h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih h)

def readStrLit : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | c :: rest, acc =>
    if c = '"' then some (String.ofList acc.reverse, rest)
    else if c = '\\' then
      if rest.head? = some '"' ∨ rest.head? = some '\\' then
        readStrLit rest.tail (rest.headD '\\' :: acc)
      else none
    else readStrLit rest (c :: acc)
termination_by cs _ => cs.length
decreasing_by all_goals (simp_wf <;> omega)

private theorem readStrLit_length_lt {cs acc : List Char} {s : String} {rem : List Char}
    (h : readStrLit cs acc = some (s, rem)) : rem.length < cs.length := by
  match cs with
  | [] => simp [readStrLit] at h
  | c :: rest =>
    rw [readStrLit] at h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Nat.lt_succ_self _
    · split at h
      · split at h
        · have := readStrLit_length_lt h
          simp only [List.length_tail] at this
          simp only [List.length_cons]
          omega
        · contradiction
      · exact Nat.lt_succ_of_lt (readStrLit_length_lt h)
termination_by cs.length
decreasing_by all_goals (simp_wf <;> omega)

def readIdent (cs : List Char) (acc : List Char) : String × List Char :=
  match cs with
  | [] => (String.ofList acc.reverse, [])
  | c :: rest =>
    if isIdentChar c then readIdent rest (c :: acc)
    else (String.ofList acc.reverse, c :: rest)

private theorem readIdent_length_le (cs acc : List Char) :
    (readIdent cs acc).2.length ≤ cs.length := by
  induction cs generalizing acc with
  | nil => simp [readIdent]
  | cons c rest ih =>
    unfold readIdent
    split
    · exact Nat.le_succ_of_le (ih (c :: acc))
    · exact Nat.le_refl _

/-- Total, structurally terminating lexer for W3C OWL 2 Functional-Style Syntax. -/
def tokenizeChars : List Char → Option (List SrcToken)
  | [] => some []
  | c :: rest =>
    if c.isWhitespace then
      tokenizeChars rest
    else if c == '#' then
      have _ : (skipComment rest).length < (c :: rest).length :=
        Nat.lt_succ_of_le (skipComment_length_le rest)
      tokenizeChars (skipComment rest)
    else if c == '(' then
      (tokenizeChars rest).map (.lparen :: ·)
    else if c == ')' then
      (tokenizeChars rest).map (.rparen :: ·)
    else if c == '=' then
      (tokenizeChars rest).map (.eq :: ·)
    else if c == '@' then
      (tokenizeChars rest).map (.atSign :: ·)
    else if c == '^' then
      if rest.head? == some '^' then (tokenizeChars rest.tail).map (.caret2 :: ·) else none
    else if c == '<' then
      match h : readUntilGT rest [] with
      | none => none
      | some (s, rem) =>
        have _ : rem.length < (c :: rest).length :=
          Nat.lt_trans (readUntilGT_length_lt h) (Nat.lt_succ_self _)
        (tokenizeChars rem).map (.iri s :: ·)
    else if c == '"' then
      match h : readStrLit rest [] with
      | none => none
      | some (s, rem) =>
        have _ : rem.length < (c :: rest).length :=
          Nat.lt_trans (readStrLit_length_lt h) (Nat.lt_succ_self _)
        (tokenizeChars rem).map (.str s :: ·)
    else if isIdentChar c then
      let res := readIdent rest [c]
      have _ : res.2.length < (c :: rest).length :=
        Nat.lt_succ_of_le (readIdent_length_le rest [c])
      (tokenizeChars res.2).map (.ident res.1 :: ·)
    else
      none
termination_by cs => cs.length
decreasing_by all_goals first | assumption | (simp_wf <;> omega)

def tokenizeTotal (input : String) : Option (List SrcToken) :=
  tokenizeChars input.toList

/-! ### 2. Total Recursive-Descent Parser for W3C OWL 2 Functional-Style Syntax -/

abbrev PrefixMap := FunctionalSyntax.PrefixMap

def defaultPrefixes : PrefixMap := [
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#")
]

def splitPrefixChars (acc : List Char) : List Char → Option (String × String)
  | [] => none
  | ':' :: rest => some (String.ofList acc.reverse, String.ofList rest)
  | c :: rest => splitPrefixChars (c :: acc) rest

def splitPrefix (s : String) : Option (String × String) :=
  splitPrefixChars [] s.toList

def expandIRITotal (pfx : PrefixMap) (s : String) : Option IRI :=
  match splitPrefix s with
  | some (p, loc) => (pfx.lookup p).map (· ++ loc)
  | none => none

def parseIRITotal (pfx : PrefixMap) : List SrcToken → Option (IRI × List SrcToken)
  | .iri s :: rest => some (s, rest)
  | .ident s :: rest => (expandIRITotal pfx s).map fun iri => (iri, rest)
  | _ => none

def parseIndividualTotal (docId : String) (pfx : PrefixMap) :
    List SrcToken → Option (Individual × List SrcToken)
  | .iri s :: rest => some (.named s, rest)
  | .ident s :: rest =>
    match s.toList with
    | '_' :: ':' :: lid => some (.anonymous docId (String.ofList lid), rest)
    | _ => (expandIRITotal pfx s).map fun iri => (.named iri, rest)
  | _ => none

def digitVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

def parseNatLoop (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: rest =>
    match digitVal? c with
    | some d => parseNatLoop (acc * 10 + d) rest
    | none => none

def parseNatStr (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | c :: rest =>
    match digitVal? c with
    | some d => parseNatLoop d rest
    | none => none

def parseNatTotal : List SrcToken → Option (Nat × List SrcToken)
  | .ident s :: rest => (parseNatStr s).map fun n => (n, rest)
  | _ => none

def parseLiteralTotal (pfx : PrefixMap) : List SrcToken → Option (Literal × List SrcToken)
  | .str raw :: .caret2 :: rest =>
    (parseIRITotal pfx rest).map fun (dt, rem) => (⟨raw, dt⟩, rem)
  | .str raw :: .atSign :: .ident lang :: rest =>
    some (⟨raw ++ "@" ++ lang, rdf "PlainLiteral"⟩, rest)
  | .str _ :: .atSign :: _ => none
  | .str raw :: rest =>
    some (⟨raw ++ "@", rdf "PlainLiteral"⟩, rest)
  | _ => none

def parseObjPropTotal (pfx : PrefixMap) : List SrcToken → Option (ObjectProperty × List SrcToken)
  | .ident "ObjectInverseOf" :: .lparen :: rest =>
    match parseIRITotal pfx rest with
    | some (r, .rparen :: rem) => some (.inverse r, rem)
    | _ => none
  | toks => (parseIRITotal pfx toks).map fun (r, rem) => (.named r, rem)

def skipBalancedLoop (depth : Nat) : List SrcToken → Option (List SrcToken)
  | [] => none
  | .lparen :: rest => skipBalancedLoop (depth + 1) rest
  | .rparen :: rest =>
    match depth with
    | 0 => none
    | 1 => some rest
    | d + 1 => skipBalancedLoop d rest
  | _ :: rest => skipBalancedLoop depth rest

def skipBalancedTotal : List SrcToken → Option (List SrcToken)
  | .lparen :: rest => skipBalancedLoop 1 rest
  | _ => none

def skipAnnotationsTotal : Nat → List SrcToken → Option (List SrcToken)
  | 0, toks => some toks
  | fuel + 1, toks =>
    if toks.head? = some (.ident "Annotation") then
      (skipBalancedTotal toks.tail).bind (skipAnnotationsTotal fuel)
    else some toks

def parseManySimple {α : Type} (p : List SrcToken → Option (α × List SrcToken)) :
    Nat → List SrcToken → List α → Option (List α × List SrcToken)
  | 0, _, _ => none
  | _ + 1, .rparen :: rest, acc => some (acc.reverse, rest)
  | fuel + 1, toks, acc =>
    (p toks).bind fun (a, rem) => parseManySimple p fuel rem (a :: acc)

def parseFacetTotal (pfx : PrefixMap) (toks : List SrcToken) : Option (Facet × List SrcToken) :=
  (parseIRITotal pfx toks).bind fun (f, rem1) =>
    (parseLiteralTotal pfx rem1).map fun (b, rem2) => (⟨f, b⟩, rem2)

def foldDataIntersect : List DataRange → DataRange
  | [] => .datatype literalDatatype
  | [d] => d
  | d :: ds => .intersection d (foldDataIntersect ds)

def foldDataUnite : List DataRange → DataRange
  | [] => .complement (.datatype literalDatatype)
  | [d] => d
  | d :: ds => .union d (foldDataUnite ds)

def foldClassIntersect : List ClassExpr → ClassExpr
  | [] => .named thing
  | [c] => c
  | c :: cs => .intersection c (foldClassIntersect cs)

def foldClassUnite : List ClassExpr → ClassExpr
  | [] => .named nothing
  | [c] => c
  | c :: cs => .union c (foldClassUnite cs)

mutual
def parseDataRangeTotal (pfx : PrefixMap) : Nat → List SrcToken → Option (DataRange × List SrcToken)
  | 0, _ => none
  | fuel + 1, .ident "DataIntersectionOf" :: .lparen :: rest =>
    (parseDataRangeList pfx fuel rest []).map fun (ds, rem) => (foldDataIntersect ds, rem)
  | fuel + 1, .ident "DataUnionOf" :: .lparen :: rest =>
    (parseDataRangeList pfx fuel rest []).map fun (ds, rem) => (foldDataUnite ds, rem)
  | fuel + 1, .ident "DataComplementOf" :: .lparen :: rest =>
    match parseDataRangeTotal pfx fuel rest with
    | some (d, .rparen :: rem) => some (.complement d, rem)
    | _ => none
  | fuel + 1, .ident "DataOneOf" :: .lparen :: rest =>
    (parseManySimple (parseLiteralTotal pfx) fuel rest []).map fun (ls, rem) => (.oneOf ls, rem)
  | fuel + 1, .ident "DatatypeRestriction" :: .lparen :: rest =>
    (parseIRITotal pfx rest).bind fun (dt, rem1) =>
      (parseManySimple (parseFacetTotal pfx) fuel rem1 []).map fun (fs, rem2) =>
        (.restriction dt fs, rem2)
  | _ + 1, toks =>
    (parseIRITotal pfx toks).map fun (dt, rem) => (.datatype dt, rem)

def parseDataRangeList (pfx : PrefixMap) :
    Nat → List SrcToken → List DataRange → Option (List DataRange × List SrcToken)
  | 0, _, _ => none
  | _ + 1, .rparen :: rest, acc => some (acc.reverse, rest)
  | fuel + 1, toks, acc =>
    (parseDataRangeTotal pfx fuel toks).bind fun (d, rem) =>
      parseDataRangeList pfx fuel rem (d :: acc)
end

mutual
def parseClassExprTotal (docId : String) (pfx : PrefixMap) :
    Nat → List SrcToken → Option (ClassExpr × List SrcToken)
  | 0, _ => none
  | fuel + 1, .ident "ObjectIntersectionOf" :: .lparen :: rest =>
    (parseClassExprList docId pfx fuel rest []).map fun (cs, rem) => (foldClassIntersect cs, rem)
  | fuel + 1, .ident "ObjectUnionOf" :: .lparen :: rest =>
    (parseClassExprList docId pfx fuel rest []).map fun (cs, rem) => (foldClassUnite cs, rem)
  | fuel + 1, .ident "ObjectComplementOf" :: .lparen :: rest =>
    match parseClassExprTotal docId pfx fuel rest with
    | some (c, .rparen :: rem) => some (.complement c, rem)
    | _ => none
  | fuel + 1, .ident "ObjectOneOf" :: .lparen :: rest =>
    (parseManySimple (parseIndividualTotal docId pfx) fuel rest []).map fun (inds, rem) =>
      (.oneOf inds, rem)
  | fuel + 1, .ident "ObjectSomeValuesFrom" :: .lparen :: rest =>
    (parseObjPropTotal pfx rest).bind fun (r, rem1) =>
      match parseClassExprTotal docId pfx fuel rem1 with
      | some (c, .rparen :: rem2) => some (.objectSome r c, rem2)
      | _ => none
  | fuel + 1, .ident "ObjectAllValuesFrom" :: .lparen :: rest =>
    (parseObjPropTotal pfx rest).bind fun (r, rem1) =>
      match parseClassExprTotal docId pfx fuel rem1 with
      | some (c, .rparen :: rem2) => some (.objectAll r c, rem2)
      | _ => none
  | _ + 1, .ident "ObjectHasValue" :: .lparen :: rest =>
    (parseObjPropTotal pfx rest).bind fun (r, rem1) =>
      match parseIndividualTotal docId pfx rem1 with
      | some (a, .rparen :: rem2) => some (.objectValue r a, rem2)
      | _ => none
  | _ + 1, .ident "ObjectHasSelf" :: .lparen :: rest =>
    match parseObjPropTotal pfx rest with
    | some (r, .rparen :: rem) => some (.objectSelf r, rem)
    | _ => none
  | fuel + 1, .ident "ObjectMinCardinality" :: .lparen :: rest =>
    (parseNatTotal rest).bind fun (n, rem1) =>
      (parseObjPropTotal pfx rem1).bind fun (r, rem2) =>
        match rem2 with
        | .rparen :: rem3 => some (.objectMin n r (.named thing), rem3)
        | _ =>
          match parseClassExprTotal docId pfx fuel rem2 with
          | some (c, .rparen :: rem3) => some (.objectMin n r c, rem3)
          | _ => none
  | fuel + 1, .ident "ObjectMaxCardinality" :: .lparen :: rest =>
    (parseNatTotal rest).bind fun (n, rem1) =>
      (parseObjPropTotal pfx rem1).bind fun (r, rem2) =>
        match rem2 with
        | .rparen :: rem3 => some (.objectMax n r (.named thing), rem3)
        | _ =>
          match parseClassExprTotal docId pfx fuel rem2 with
          | some (c, .rparen :: rem3) => some (.objectMax n r c, rem3)
          | _ => none
  | fuel + 1, .ident "ObjectExactCardinality" :: .lparen :: rest =>
    (parseNatTotal rest).bind fun (n, rem1) =>
      (parseObjPropTotal pfx rem1).bind fun (r, rem2) =>
        match rem2 with
        | .rparen :: rem3 => some (.objectExact n r (.named thing), rem3)
        | _ =>
          match parseClassExprTotal docId pfx fuel rem2 with
          | some (c, .rparen :: rem3) => some (.objectExact n r c, rem3)
          | _ => none
  | fuel + 1, .ident "DataSomeValuesFrom" :: .lparen :: rest =>
    (parseIRITotal pfx rest).bind fun (dp, rem1) =>
      match parseDataRangeTotal pfx fuel rem1 with
      | some (d, .rparen :: rem2) => some (.dataSome dp d, rem2)
      | _ => none
  | fuel + 1, .ident "DataAllValuesFrom" :: .lparen :: rest =>
    (parseIRITotal pfx rest).bind fun (dp, rem1) =>
      match parseDataRangeTotal pfx fuel rem1 with
      | some (d, .rparen :: rem2) => some (.dataAll dp d, rem2)
      | _ => none
  | _ + 1, .ident "DataHasValue" :: .lparen :: rest =>
    (parseIRITotal pfx rest).bind fun (dp, rem1) =>
      match parseLiteralTotal pfx rem1 with
      | some (l, .rparen :: rem2) => some (.dataValue dp l, rem2)
      | _ => none
  | fuel + 1, .ident "DataMinCardinality" :: .lparen :: rest =>
    (parseNatTotal rest).bind fun (n, rem1) =>
      (parseIRITotal pfx rem1).bind fun (dp, rem2) =>
        match rem2 with
        | .rparen :: rem3 => some (.dataMin n dp (.datatype literalDatatype), rem3)
        | _ =>
          match parseDataRangeTotal pfx fuel rem2 with
          | some (d, .rparen :: rem3) => some (.dataMin n dp d, rem3)
          | _ => none
  | fuel + 1, .ident "DataMaxCardinality" :: .lparen :: rest =>
    (parseNatTotal rest).bind fun (n, rem1) =>
      (parseIRITotal pfx rem1).bind fun (dp, rem2) =>
        match rem2 with
        | .rparen :: rem3 => some (.dataMax n dp (.datatype literalDatatype), rem3)
        | _ =>
          match parseDataRangeTotal pfx fuel rem2 with
          | some (d, .rparen :: rem3) => some (.dataMax n dp d, rem3)
          | _ => none
  | fuel + 1, .ident "DataExactCardinality" :: .lparen :: rest =>
    (parseNatTotal rest).bind fun (n, rem1) =>
      (parseIRITotal pfx rem1).bind fun (dp, rem2) =>
        match rem2 with
        | .rparen :: rem3 => some (.dataExact n dp (.datatype literalDatatype), rem3)
        | _ =>
          match parseDataRangeTotal pfx fuel rem2 with
          | some (d, .rparen :: rem3) => some (.dataExact n dp d, rem3)
          | _ => none
  | _ + 1, toks =>
    (parseIRITotal pfx toks).map fun (c, rem) => (.named c, rem)

def parseClassExprList (docId : String) (pfx : PrefixMap) :
    Nat → List SrcToken → List ClassExpr → Option (List ClassExpr × List SrcToken)
  | 0, _, _ => none
  | _ + 1, .rparen :: rest, acc => some (acc.reverse, rest)
  | fuel + 1, toks, acc =>
    (parseClassExprTotal docId pfx fuel toks).bind fun (c, rem) =>
      parseClassExprList docId pfx fuel rem (c :: acc)
end

inductive AxiomTag where
  | subClassOf
  | equivalentClasses
  | disjointClasses
  | disjointUnion
  | subObjectPropertyOf
  | equivalentObjectProperties
  | disjointObjectProperties
  | inverseObjectProperties
  | objectPropertyDomain
  | objectPropertyRange
  | functionalObjectProperty
  | inverseFunctionalObjectProperty
  | reflexiveObjectProperty
  | irreflexiveObjectProperty
  | symmetricObjectProperty
  | asymmetricObjectProperty
  | transitiveObjectProperty
  | subDataPropertyOf
  | equivalentDataProperties
  | disjointDataProperties
  | dataPropertyDomain
  | dataPropertyRange
  | functionalDataProperty
  | datatypeDefinition
  | hasKey
  | sameIndividual
  | differentIndividuals
  | classAssertion
  | objectPropertyAssertion
  | negativeObjectPropertyAssertion
  | dataPropertyAssertion
  | negativeDataPropertyAssertion

def readAxiomTag : String → Option AxiomTag
  | "SubClassOf" => some .subClassOf
  | "EquivalentClasses" => some .equivalentClasses
  | "DisjointClasses" => some .disjointClasses
  | "DisjointUnion" => some .disjointUnion
  | "SubObjectPropertyOf" => some .subObjectPropertyOf
  | "EquivalentObjectProperties" => some .equivalentObjectProperties
  | "DisjointObjectProperties" => some .disjointObjectProperties
  | "InverseObjectProperties" => some .inverseObjectProperties
  | "ObjectPropertyDomain" => some .objectPropertyDomain
  | "ObjectPropertyRange" => some .objectPropertyRange
  | "FunctionalObjectProperty" => some .functionalObjectProperty
  | "InverseFunctionalObjectProperty" => some .inverseFunctionalObjectProperty
  | "ReflexiveObjectProperty" => some .reflexiveObjectProperty
  | "IrreflexiveObjectProperty" => some .irreflexiveObjectProperty
  | "SymmetricObjectProperty" => some .symmetricObjectProperty
  | "AsymmetricObjectProperty" => some .asymmetricObjectProperty
  | "TransitiveObjectProperty" => some .transitiveObjectProperty
  | "SubDataPropertyOf" => some .subDataPropertyOf
  | "EquivalentDataProperties" => some .equivalentDataProperties
  | "DisjointDataProperties" => some .disjointDataProperties
  | "DataPropertyDomain" => some .dataPropertyDomain
  | "DataPropertyRange" => some .dataPropertyRange
  | "FunctionalDataProperty" => some .functionalDataProperty
  | "DatatypeDefinition" => some .datatypeDefinition
  | "HasKey" => some .hasKey
  | "SameIndividual" => some .sameIndividual
  | "DifferentIndividuals" => some .differentIndividuals
  | "ClassAssertion" => some .classAssertion
  | "ObjectPropertyAssertion" => some .objectPropertyAssertion
  | "NegativeObjectPropertyAssertion" => some .negativeObjectPropertyAssertion
  | "DataPropertyAssertion" => some .dataPropertyAssertion
  | "NegativeDataPropertyAssertion" => some .negativeDataPropertyAssertion
  | _ => none

def parseAxiomArgs (docId : String) (pfx : PrefixMap) (fuel : Nat)
    (rem0 : List SrcToken) : AxiomTag → Option (Option Axiom × List SrcToken)
  | .subClassOf =>
    (parseClassExprTotal docId pfx fuel rem0).bind fun (a, rem1) =>
      match parseClassExprTotal docId pfx fuel rem1 with
      | some (b, .rparen :: rem2) => some (some (.subClassOf a b), rem2)
      | _ => none
  | .equivalentClasses =>
    (parseClassExprList docId pfx fuel rem0 []).map fun (cs, rem1) =>
      (some (.equivalentClasses cs), rem1)
  | .disjointClasses =>
    (parseClassExprList docId pfx fuel rem0 []).map fun (cs, rem1) =>
      (some (.disjointClasses cs), rem1)
  | .disjointUnion =>
    (parseIRITotal pfx rem0).bind fun (h, rem1) =>
      (parseClassExprList docId pfx fuel rem1 []).map fun (cs, rem2) =>
        (some (.disjointUnion h cs), rem2)
  | .subObjectPropertyOf =>
    match rem0 with
    | .ident "ObjectPropertyChain" :: .lparen :: rem1 =>
      (parseManySimple (parseObjPropTotal pfx) fuel rem1 []).bind fun (rs, rem2) =>
        match parseObjPropTotal pfx rem2 with
        | some (sup, .rparen :: rem3) => some (some (.subObjectPropertyChain rs sup), rem3)
        | _ => none
    | _ =>
      (parseObjPropTotal pfx rem0).bind fun (r, rem1) =>
        match parseObjPropTotal pfx rem1 with
        | some (s, .rparen :: rem2) => some (some (.subObjectProperty r s), rem2)
        | _ => none
  | .equivalentObjectProperties =>
    (parseManySimple (parseObjPropTotal pfx) fuel rem0 []).map fun (rs, rem1) =>
      (some (.equivalentObjectProperties rs), rem1)
  | .disjointObjectProperties =>
    (parseManySimple (parseObjPropTotal pfx) fuel rem0 []).map fun (rs, rem1) =>
      (some (.disjointObjectProperties rs), rem1)
  | .inverseObjectProperties =>
    (parseObjPropTotal pfx rem0).bind fun (r, rem1) =>
      match parseObjPropTotal pfx rem1 with
      | some (s, .rparen :: rem2) => some (some (.inverseObjectProperties r s), rem2)
      | _ => none
  | .objectPropertyDomain =>
    (parseObjPropTotal pfx rem0).bind fun (r, rem1) =>
      match parseClassExprTotal docId pfx fuel rem1 with
      | some (c, .rparen :: rem2) => some (some (.objectPropertyDomain r c), rem2)
      | _ => none
  | .objectPropertyRange =>
    (parseObjPropTotal pfx rem0).bind fun (r, rem1) =>
      match parseClassExprTotal docId pfx fuel rem1 with
      | some (c, .rparen :: rem2) => some (some (.objectPropertyRange r c), rem2)
      | _ => none
  | .functionalObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.functionalObjectProperty r), rem1)
    | _ => none
  | .inverseFunctionalObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.inverseFunctionalObjectProperty r), rem1)
    | _ => none
  | .reflexiveObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.reflexiveObjectProperty r), rem1)
    | _ => none
  | .irreflexiveObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.irreflexiveObjectProperty r), rem1)
    | _ => none
  | .symmetricObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.symmetricObjectProperty r), rem1)
    | _ => none
  | .asymmetricObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.asymmetricObjectProperty r), rem1)
    | _ => none
  | .transitiveObjectProperty =>
    match parseObjPropTotal pfx rem0 with
    | some (r, .rparen :: rem1) => some (some (.transitiveObjectProperty r), rem1)
    | _ => none
  | .subDataPropertyOf =>
    (parseIRITotal pfx rem0).bind fun (r, rem1) =>
      match parseIRITotal pfx rem1 with
      | some (s, .rparen :: rem2) => some (some (.subDataProperty r s), rem2)
      | _ => none
  | .equivalentDataProperties =>
    (parseManySimple (parseIRITotal pfx) fuel rem0 []).map fun (ds, rem1) =>
      (some (.equivalentDataProperties ds), rem1)
  | .disjointDataProperties =>
    (parseManySimple (parseIRITotal pfx) fuel rem0 []).map fun (ds, rem1) =>
      (some (.disjointDataProperties ds), rem1)
  | .dataPropertyDomain =>
    (parseIRITotal pfx rem0).bind fun (dp, rem1) =>
      match parseClassExprTotal docId pfx fuel rem1 with
      | some (c, .rparen :: rem2) => some (some (.dataPropertyDomain dp c), rem2)
      | _ => none
  | .dataPropertyRange =>
    (parseIRITotal pfx rem0).bind fun (dp, rem1) =>
      match parseDataRangeTotal pfx fuel rem1 with
      | some (d, .rparen :: rem2) => some (some (.dataPropertyRange dp d), rem2)
      | _ => none
  | .functionalDataProperty =>
    match parseIRITotal pfx rem0 with
    | some (dp, .rparen :: rem1) => some (some (.functionalDataProperty dp), rem1)
    | _ => none
  | .datatypeDefinition =>
    (parseIRITotal pfx rem0).bind fun (dt, rem1) =>
      match parseDataRangeTotal pfx fuel rem1 with
      | some (d, .rparen :: rem2) => some (some (.datatypeDefinition dt d), rem2)
      | _ => none
  | .hasKey =>
    (parseClassExprTotal docId pfx fuel rem0).bind fun (c, rem1) =>
      match rem1 with
      | .lparen :: rem2 =>
        (parseManySimple (parseObjPropTotal pfx) fuel rem2 []).bind fun (os, rem3) =>
          match rem3 with
          | .lparen :: rem4 =>
            match parseManySimple (parseIRITotal pfx) fuel rem4 [] with
            | some (ds, .rparen :: rem5) => some (some (.hasKey c os ds), rem5)
            | _ => none
          | _ => none
      | _ => none
  | .sameIndividual =>
    (parseManySimple (parseIndividualTotal docId pfx) fuel rem0 []).map fun (inds, rem1) =>
      (some (.sameIndividuals inds), rem1)
  | .differentIndividuals =>
    (parseManySimple (parseIndividualTotal docId pfx) fuel rem0 []).map fun (inds, rem1) =>
      (some (.differentIndividuals inds), rem1)
  | .classAssertion =>
    (parseClassExprTotal docId pfx fuel rem0).bind fun (c, rem1) =>
      match parseIndividualTotal docId pfx rem1 with
      | some (a, .rparen :: rem2) => some (some (.classAssertion c a), rem2)
      | _ => none
  | .objectPropertyAssertion =>
    (parseObjPropTotal pfx rem0).bind fun (r, rem1) =>
      (parseIndividualTotal docId pfx rem1).bind fun (a, rem2) =>
        match parseIndividualTotal docId pfx rem2 with
        | some (b, .rparen :: rem3) => some (some (.objectAssertion r a b), rem3)
        | _ => none
  | .negativeObjectPropertyAssertion =>
    (parseObjPropTotal pfx rem0).bind fun (r, rem1) =>
      (parseIndividualTotal docId pfx rem1).bind fun (a, rem2) =>
        match parseIndividualTotal docId pfx rem2 with
        | some (b, .rparen :: rem3) => some (some (.negativeObjectAssertion r a b), rem3)
        | _ => none
  | .dataPropertyAssertion =>
    (parseIRITotal pfx rem0).bind fun (dp, rem1) =>
      (parseIndividualTotal docId pfx rem1).bind fun (a, rem2) =>
        match parseLiteralTotal pfx rem2 with
        | some (l, .rparen :: rem3) => some (some (.dataAssertion dp a l), rem3)
        | _ => none
  | .negativeDataPropertyAssertion =>
    (parseIRITotal pfx rem0).bind fun (dp, rem1) =>
      (parseIndividualTotal docId pfx rem1).bind fun (a, rem2) =>
        match parseLiteralTotal pfx rem2 with
        | some (l, .rparen :: rem3) => some (some (.negativeDataAssertion dp a l), rem3)
        | _ => none

def parseAxiomTotal (docId : String) (pfx : PrefixMap) (fuel : Nat) :
    List SrcToken → Option (Option Axiom × List SrcToken)
  | .ident tag :: .lparen :: rest =>
    match readAxiomTag tag with
    | some form =>
      (skipAnnotationsTotal fuel rest).bind fun args => parseAxiomArgs docId pfx fuel args form
    | none =>
      if ["Declaration", "AnnotationAssertion", "SubAnnotationPropertyOf",
          "AnnotationPropertyDomain", "AnnotationPropertyRange", "Annotation"].contains tag then
        (skipBalancedTotal (.lparen :: rest)).map fun rem => (none, rem)
      else none
  | _ => none

def parsePrefixDeclsTotal : Nat → PrefixMap → List SrcToken → Option (PrefixMap × List SrcToken)
  | 0, _, _ => none
  | fuel + 1, pfx, .ident "Prefix" :: .lparen :: .ident s :: .eq :: .iri iri :: .rparen :: rest =>
    if s.endsWith ":" then
      let name := String.ofList s.toList.dropLast
      parsePrefixDeclsTotal fuel ((name, iri) :: pfx) rest
    else none
  | _ + 1, pfx, toks => some (pfx, toks)

def parseOntologyBodyTotal (docId : String) (pfx : PrefixMap) :
    Nat → List SrcToken → List IRI → Ontology → Option (List IRI × Ontology × List SrcToken)
  | 0, _, _, _ => none
  | _ + 1, .rparen :: rest, imps, axs => some (imps.reverse, axs.reverse, rest)
  | fuel + 1, .ident "Import" :: .lparen :: rest, imps, axs =>
    match parseIRITotal pfx rest with
    | some (imp, .rparen :: rem) =>
      parseOntologyBodyTotal docId pfx fuel rem (imp :: imps) axs
    | _ => none
  | fuel + 1, toks, imps, axs =>
    (parseAxiomTotal docId pfx fuel toks).bind fun (ax?, rem) =>
      match ax? with
      | some ax => parseOntologyBodyTotal docId pfx fuel rem imps (ax :: axs)
      | none => parseOntologyBodyTotal docId pfx fuel rem imps axs

structure SourceDocument where
  docId : String
  prefixes : PrefixMap
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  imports : List IRI := []
  ontology : Ontology
  deriving Repr, BEq

def parseOntologyHeader : List SrcToken → Option IRI × Option IRI × List SrcToken
  | .iri o :: .iri v :: r => (some o, some v, r)
  | .iri o :: r => (some o, none, r)
  | r => (none, none, r)

def parseDocumentTokens (docId : String) (toks : List SrcToken) : Option SourceDocument :=
  let fuel := toks.length + 1
  (parsePrefixDeclsTotal fuel defaultPrefixes toks).bind fun (pfx, rem0) =>
    match rem0 with
    | .ident "Ontology" :: .lparen :: rem1 =>
      let (ontIRI, verIRI, rem2) := parseOntologyHeader rem1
      match parseOntologyBodyTotal docId pfx fuel rem2 [] [] with
      | some (imps, ont, []) => some ⟨docId, pfx, ontIRI, verIRI, imps, ont⟩
      | _ => none
    | _ => none

/-- Total parser for the supported OWL 2 Functional-Style Syntax,
scoping all anonymous individuals `_:lid` to `docId`. -/
def parseSourceDocument (docId : String) (input : String) : Option SourceDocument :=
  (tokenizeTotal input).bind fun tokens =>
    (parseDocumentTokens docId tokens).bind fun doc =>
      if doc.docId == docId && docInScope docId doc.ontology then some doc else none

/-! ### 3. Universal Document-Scope Invariant for Arbitrary Source Text -/

/-- Successful parsing checks the document identifier and the scope of all
anonymous individuals before exposing the typed document. -/
theorem parseSourceDocument_inScope {docId : String} {input : String} {doc : SourceDocument}
    (h : parseSourceDocument docId input = some doc) :
    doc.docId = docId ∧ docInScope docId doc.ontology = true := by
  simp only [parseSourceDocument, Option.bind_eq_some_iff] at h
  obtain ⟨tokens, _, parsed, _, hresult⟩ := h
  split at hresult
  · rename_i hscope
    cases hresult
    simpa only [Bool.and_eq_true, beq_iff_eq] using hscope
  · contradiction


end Sabrina.OWL2.SROIQD.Termination.SourceImport
