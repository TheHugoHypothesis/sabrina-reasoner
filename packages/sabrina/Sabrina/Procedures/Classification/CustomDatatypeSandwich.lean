import Sabrina.Semantics.SROIQD.Semantics
import Sabrina.Semantics.SROIQD.ConceptHash
import Sabrina.Semantics.Data.Datatypes

/-!
# Soundness-Preserving Sandwich for Non-Builtin (Custom) Datatypes and Literals

Real-world OWL 2 ontologies (e.g. QUDT) often contain literals and property ranges of
non-builtin custom datatypes (such as `qudt:LatexString`, `qudt:UCUMcs`, `rdf:HTML`, `xsd:date`).
Under OWL 2 Direct Semantics (`Interpretation datatypeMap`), non-builtin datatypes (`¬ builtin t`,
`t ≠ rdfs:Literal`) have unconstrained value spaces and their literals (`decodeLiteral l = none`)
have unconstrained denotations.

Given a normalized `SROIQD.Problem` `p` whose non-builtin occurrences are free of custom
restrictions and whose builtin literals are all valid (preserving rejection of malformed builtin
literals such as non-canonical `rdf:XMLLiteral`), we construct two standard-datatype problems:
- `weakenCustomData p`: semantically weaker (`p.Models i → (weakenCustomData p).Models i`),
  so every entailment (inconsistency, unsatisfiable class, subsumption) proved for it holds for `p`.
- `strengthenCustomData g p`: semantically stronger (`(strengthenCustomData g p).Models i' →
  p.Models (strengthenInterp g p i')` with identical object domain and class extensions),
  so every satisfiability and non-subsumption witnessed for it holds for `p`. It reads each custom
  datatype `t` as the range `g t`: all as `rdfs:Literal` (`readAlike`), or, where one of them must
  not be the other, each with all values but a few of its own (`readMost`), or with only these
  (`readOwn`).

When a sound-and-complete classifier agrees on both problems (or refutes `weakenCustomData p`),
the resulting hierarchy is kernel-certified sound and complete for the original problem `p`.
-/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-- A non-builtin datatype IRI (neither `rdfs:Literal` nor one of the 33 OWL 2 DL datatypes). -/
def isCustomDT (t : IRI) : Bool :=
  t != literalDatatype && !supportedDatatype t

/-- An uninterpreted literal whose lexical form does not decode in `datatypeMap`
    (custom-datatype literals or non-standard lexical spellings, excluding `rdf:XMLLiteral`
    so non-canonical XML literals remain rejected). -/
def isCustomLit (l : Literal) : Bool :=
  (decodeLiteral l).isNone && l.datatype != rdf "XMLLiteral"

/-- Choose a valid witness literal matching `dt`'s datatype family so strengthened assertions
    satisfy `DataPropertyRange` axioms on the same datatype. -/
def dummyLitFor (dt : IRI) : Literal :=
  if dt == xsd "decimal" then ⟨"0", xsd "decimal"⟩
  else if dt == xsd "double" then ⟨"0.0", xsd "double"⟩
  else if dt == xsd "float" then ⟨"0.0", xsd "float"⟩
  else if dt == xsd "boolean" then ⟨"false", xsd "boolean"⟩
  else if dt == xsd "anyURI" then ⟨"http://example.org/", xsd "anyURI"⟩
  else if dt == xsd "dateTime" || dt == xsd "dateTimeStamp" then ⟨"2000-01-01T00:00:00Z", xsd "dateTimeStamp"⟩
  else if (integerBounds dt).isSome then ⟨"0", xsd "integer"⟩
  else ⟨"", xsd "string"⟩

def drHasCustom : DataRange → Bool
  | .datatype t => isCustomDT t
  | .complement r => drHasCustom r
  | .intersection a b | .union a b => drHasCustom a || drHasCustom b
  | .oneOf ls => ls.any isCustomLit
  | .restriction t fs => isCustomDT t || fs.any fun f => isCustomLit f.bound

def drNoCustomRestr : DataRange → Bool
  | .datatype _ | .oneOf _ => true
  | .complement r => drNoCustomRestr r
  | .intersection a b | .union a b => drNoCustomRestr a && drNoCustomRestr b
  | .restriction t fs => !isCustomDT t && fs.all fun f => !isCustomLit f.bound

def litBuiltinValid (l : Literal) : Bool :=
  isCustomLit l || (decodeLiteral l).isSome

def drBuiltinLitsValid : DataRange → Bool
  | .datatype _ => true
  | .complement r => drBuiltinLitsValid r
  | .intersection a b | .union a b => drBuiltinLitsValid a && drBuiltinLitsValid b
  | .oneOf ls => ls.all litBuiltinValid
  | .restriction _ fs => fs.all fun f => litBuiltinValid f.bound

def conceptHasCustom : Concept → Bool
  | .top | .bottom | .lit .. | .nom .. | .self .. => false
  | .conj a b | .disj a b => conceptHasCustom a || conceptHasCustom b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => conceptHasCustom c
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => drHasCustom d
  | .dataValue _ l _ => isCustomLit l

def conceptNoCustomRestr : Concept → Bool
  | .top | .bottom | .lit .. | .nom .. | .self .. | .dataValue .. => true
  | .conj a b | .disj a b => conceptNoCustomRestr a && conceptNoCustomRestr b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => conceptNoCustomRestr c
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => drNoCustomRestr d

def conceptBuiltinLitsValid : Concept → Bool
  | .top | .bottom | .lit .. | .nom .. | .self .. => true
  | .conj a b | .disj a b => conceptBuiltinLitsValid a && conceptBuiltinLitsValid b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => conceptBuiltinLitsValid c
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => drBuiltinLitsValid d
  | .dataValue _ l _ => litBuiltinValid l

/-- True when `p` uses at least one non-builtin custom datatype or literal, has no facet
    restrictions on custom datatypes/literals, and has no malformed builtin literals. -/
def problemHasCustomData (p : Problem) : Bool :=
  let anyCustom :=
    p.tbox.any (fun q => conceptHasCustom q.sub || conceptHasCustom q.sup) ||
    p.dataRanges.any (fun rd => drHasCustom rd.2) ||
    p.keys.any (fun k => conceptHasCustom k.cls) ||
    p.classAssertions.any (fun ac => conceptHasCustom ac.2) ||
    p.dataAssertions.any (fun ral => isCustomLit ral.2.2) ||
    p.negDataAssertions.any (fun ral => isCustomLit ral.2.2)
  anyCustom &&
  p.tbox.all (fun q => conceptNoCustomRestr q.sub && conceptNoCustomRestr q.sup) &&
  p.dataRanges.all (fun rd => drNoCustomRestr rd.2) &&
  p.keys.all (fun k => conceptNoCustomRestr k.cls) &&
  p.classAssertions.all (fun ac => conceptNoCustomRestr ac.2) &&
  p.tbox.all (fun q => conceptBuiltinLitsValid q.sub && conceptBuiltinLitsValid q.sup) &&
  p.dataRanges.all (fun rd => drBuiltinLitsValid rd.2) &&
  p.keys.all (fun k => conceptBuiltinLitsValid k.cls) &&
  p.classAssertions.all (fun ac => conceptBuiltinLitsValid ac.2) &&
  p.dataAssertions.all (fun ral => litBuiltinValid ral.2.2) &&
  p.negDataAssertions.all (fun ral => litBuiltinValid ral.2.2)

/-! ### 1. Weaker Problem (`weakenCustomData`) -/

def weakenDR (pos : Bool) : DataRange → DataRange
  | .datatype t =>
    if isCustomDT t then
      if pos then .datatype literalDatatype else .complement (.datatype literalDatatype)
    else .datatype t
  | .complement r => .complement (weakenDR (!pos) r)
  | .intersection a b => .intersection (weakenDR pos a) (weakenDR pos b)
  | .union a b => .union (weakenDR pos a) (weakenDR pos b)
  | .oneOf ls =>
    if ls.any isCustomLit then
      if pos then .datatype literalDatatype else .complement (.datatype literalDatatype)
    else .oneOf ls
  | .restriction t fs =>
    if isCustomDT t || fs.any (fun f => isCustomLit f.bound) then
      if pos then .datatype literalDatatype else .complement (.datatype literalDatatype)
    else .restriction t fs

def weakenConcept (pos : Bool) : Concept → Concept
  | .top => .top
  | .bottom => .bottom
  | .lit s b => .lit s b
  | .nom a b => .nom a b
  | .self r b => .self r b
  | .conj a b => .conj (weakenConcept pos a) (weakenConcept pos b)
  | .disj a b => .disj (weakenConcept pos a) (weakenConcept pos b)
  | .some r c => .some r (weakenConcept pos c)
  | .all r c => .all r (weakenConcept pos c)
  | .min n r c => .min n r (weakenConcept pos c)
  | .max n r c => .max n r (weakenConcept (!pos) c)
  | .dataSome r d => .dataSome r (weakenDR pos d)
  | .dataAll r d => .dataAll r (weakenDR pos d)
  | .dataMin n r d => .dataMin n r (weakenDR pos d)
  | .dataMax n r d => .dataMax n r (weakenDR (!pos) d)
  | .dataValue r l true =>
    if isCustomLit l then
      if pos then .dataSome r (.datatype literalDatatype) else .bottom
    else .dataValue r l true
  | .dataValue r l false =>
    if isCustomLit l then
      if pos then .top else .dataAll r (.complement (.datatype literalDatatype))
    else .dataValue r l false

def weakenCustomData (p : Problem) : Problem :=
  { p with
    tbox := p.tbox.map fun q => ⟨weakenConcept false q.sub, weakenConcept true q.sup⟩
    dataRanges := p.dataRanges.map fun (dp, d) => (dp, weakenDR true d)
    keys := p.keys.map fun k => { k with cls := weakenConcept false k.cls }
    classAssertions :=
      p.classAssertions.map (fun (a, c) => (a, weakenConcept true c)) ++
      (p.dataAssertions.filter fun ral => isCustomLit ral.2.2).map
        fun (dp, a, _) => (a, .dataSome dp (.datatype literalDatatype))
    dataAssertions := p.dataAssertions.filter fun ral => !isCustomLit ral.2.2
    negDataAssertions := p.negDataAssertions.filter fun ral => !isCustomLit ral.2.2 }

/-! ### 2. Stronger Problem (`strengthenCustomData`) -/

/-- Build a hint map from custom literals to valid witness literals matching the declared
    `DataPropertyRange` datatype of a property on which the literal is asserted. This avoids
    mapping e.g. an unexpanded `<xsd:dateTime>` literal to `""^^xsd:string` when the property's
    range is `xsd:dateTime`. -/
def strengthenLitHints (p : Problem) : Std.HashMap (String × String) Literal :=
  p.dataAssertions.foldl (init := {}) fun acc (dp, _, l) =>
    let key := (l.lexical, l.datatype)
    if !isCustomLit l || acc.contains key then acc
    else
      match p.dataRanges.find? fun (dp', dr) =>
          dp' == dp && match dr with
            | .datatype t => supportedDatatype t && !isCustomDT t
            | _ => false with
      | some (_, .datatype t) => acc.insert key (dummyLitFor t)
      | _ => acc

/-- Pure literal-strengthening function for `p`: preserves every builtin literal unchanged and
    maps each custom literal to a range-compatible witness (falling back to `dummyLitFor l.datatype`). -/
def strengthenLitFor (p : Problem) (l : Literal) : Literal :=
  if isCustomLit l then
    (strengthenLitHints p).getD (l.lexical, l.datatype) (dummyLitFor l.datatype)
  else l

theorem strengthenLitFor_eq_self (p : Problem) {l : Literal} (h : isCustomLit l = false) :
    strengthenLitFor p l = l := by
  simp [strengthenLitFor, h]

/-- Read custom literals by `f` and custom datatypes by `g`. -/
def strengthenDRWith (f : Literal → Literal) (g : IRI → DataRange) : DataRange → DataRange
  | .datatype t => if isCustomDT t then g t else .datatype t
  | .complement r => .complement (strengthenDRWith f g r)
  | .intersection a b => .intersection (strengthenDRWith f g a) (strengthenDRWith f g b)
  | .union a b => .union (strengthenDRWith f g a) (strengthenDRWith f g b)
  | .oneOf ls => .oneOf (ls.map f)
  | .restriction t fs => .restriction t fs

def strengthenConceptWith (f : Literal → Literal) (g : IRI → DataRange) : Concept → Concept
  | .top => .top
  | .bottom => .bottom
  | .lit s b => .lit s b
  | .nom a b => .nom a b
  | .self r b => .self r b
  | .conj a b => .conj (strengthenConceptWith f g a) (strengthenConceptWith f g b)
  | .disj a b => .disj (strengthenConceptWith f g a) (strengthenConceptWith f g b)
  | .some r c => .some r (strengthenConceptWith f g c)
  | .all r c => .all r (strengthenConceptWith f g c)
  | .min n r c => .min n r (strengthenConceptWith f g c)
  | .max n r c => .max n r (strengthenConceptWith f g c)
  | .dataSome r d => .dataSome r (strengthenDRWith f g d)
  | .dataAll r d => .dataAll r (strengthenDRWith f g d)
  | .dataMin n r d => .dataMin n r (strengthenDRWith f g d)
  | .dataMax n r d => .dataMax n r (strengthenDRWith f g d)
  | .dataValue r l b => .dataValue r (f l) b

def strengthenCustomDataWith (f : Literal → Literal) (g : IRI → DataRange) (p : Problem) : Problem :=
  { p with
    tbox := p.tbox.map fun q => ⟨strengthenConceptWith f g q.sub, strengthenConceptWith f g q.sup⟩
    dataRanges := p.dataRanges.map fun (dp, d) => (dp, strengthenDRWith f g d)
    keys := p.keys.map fun k => { k with cls := strengthenConceptWith f g k.cls }
    classAssertions := p.classAssertions.map fun (a, c) => (a, strengthenConceptWith f g c)
    dataAssertions := p.dataAssertions.map fun (dp, a, l) => (dp, a, f l)
    negDataAssertions := p.negDataAssertions.map fun (dp, a, l) => (dp, a, f l) }

def strengthenCustomData (g : IRI → DataRange) (p : Problem) : Problem :=
  strengthenCustomDataWith (strengthenLitFor p) g p

/-- Every custom datatype has all values. -/
def readAlike (_ : IRI) : DataRange := .datatype literalDatatype

def drCustoms : DataRange → List IRI
  | .datatype t | .restriction t _ => if isCustomDT t then [t] else []
  | .complement r => drCustoms r
  | .intersection a b | .union a b => drCustoms a ++ drCustoms b
  | .oneOf _ => []

def conceptCustoms : Concept → List IRI
  | .conj a b | .disj a b => conceptCustoms a ++ conceptCustoms b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => conceptCustoms c
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => drCustoms d
  | _ => []

/-- A number of its own for each custom datatype of `p`. -/
def numberCustoms (p : Problem) : Std.HashMap IRI Nat :=
  let customs := p.tbox.flatMap (fun q => conceptCustoms q.sub ++ conceptCustoms q.sup) ++
    p.dataRanges.flatMap (fun rd => drCustoms rd.2) ++
    p.keys.flatMap (fun k => conceptCustoms k.cls) ++
    p.classAssertions.flatMap fun ac => conceptCustoms ac.2
  customs.foldl (init := {}) fun m t => if m.contains t then m else m.insert t (1000 + m.size)

/-- An integer and a string that belong to the `n`-th custom datatype. -/
def ownValues (n : Nat) : DataRange :=
  .oneOf [⟨toString n, xsd "integer"⟩, ⟨s!"urn:sabrina:{n}", xsd "string"⟩]

/-- Each custom datatype has all values but its own. -/
def readMost (numbers : Std.HashMap IRI Nat) (t : IRI) : DataRange :=
  (numbers[t]?.map (.complement ∘ ownValues)).getD (readAlike t)

/-- Each custom datatype has only its own values, and so no value that the ontology asserts. -/
def readOwn (numbers : Std.HashMap IRI Nat) (t : IRI) : DataRange :=
  (numbers[t]?.map ownValues).getD (readAlike t)

private theorem isCustomDT_false_of_builtin {r : IRI} (h : datatypeMap.builtin r) :
    isCustomDT r = false := by
  have hsup : supportedDatatype r = true := h
  simp [isCustomDT, hsup]

private theorem isCustomLit_false_of_lexical {l : Literal} {v : Value}
    (h : datatypeMap.lexicalValue l = some v) : isCustomLit l = false := by
  have hd : decodeLiteral l = some v := h
  simp [isCustomLit, hd]

/-- Pull back a model `i'` of `strengthenCustomDataWith f g p` to a model of `p` with the exact same
    `Object`, `Data`, `classes`, `objectProperties`, `dataProperties`, and `individuals`. -/
def strengthenInterpWith (f : Literal → Literal) (hf : ∀ l, isCustomLit l = false → f l = l)
    (g : IRI → DataRange)
    (i' : Interpretation datatypeMap) : Interpretation datatypeMap where
  Object := i'.Object
  objectNonempty := i'.objectNonempty
  Data := i'.Data
  dataNonempty := i'.dataNonempty
  embedValue := i'.embedValue
  embedValue_injective := i'.embedValue_injective
  classes := i'.classes
  objectProperties := i'.objectProperties
  dataProperties := i'.dataProperties
  individuals := i'.individuals
  datatypes := fun r y => if isCustomDT r then dataHolds i' y (g r) else i'.datatypes r y
  literalValue := fun l => i'.literalValue (f l)
  lexicalAgreement := fun l v h => by
    rw [hf l (isCustomLit_false_of_lexical h)]
    exact i'.lexicalAgreement l v h
  named := i'.named
  namedIndividual := i'.namedIndividual
  thingExt := i'.thingExt
  nothingExt := i'.nothingExt
  topObjectExt := i'.topObjectExt
  bottomObjectExt := i'.bottomObjectExt
  topDataExt := i'.topDataExt
  bottomDataExt := i'.bottomDataExt
  literalDatatypeExt := fun y => by
    have hf' : isCustomDT literalDatatype = false := by simp [isCustomDT]
    simp [hf', i'.literalDatatypeExt y]
  datatypeAgreement := fun r hr y => by
    simp only [isCustomDT_false_of_builtin hr, Bool.false_eq_true, ↓reduceIte]
    exact i'.datatypeAgreement r hr y

def strengthenInterp (g : IRI → DataRange) (p : Problem) (i' : Interpretation datatypeMap) :
    Interpretation datatypeMap :=
  strengthenInterpWith (strengthenLitFor p) (fun _ h => strengthenLitFor_eq_self p h) g i'

/-! ### 3. Sound & Complete Tightening of `owl:real` Restrictions Under Integer Property Ranges -/

def findIntRange (p : Problem) (dp : IRI) : Option IRI :=
  match p.dataRanges.find? fun (dp', dr) =>
      dp' == dp && match dr with
        | .datatype t => (integerBounds t).isSome
        | _ => false with
  | some (_, .datatype t) => some t
  | _ => none

def tightenRealDR (t : IRI) : DataRange → DataRange
  | .restriction dt fs => if dt == owlReal then .restriction t fs else .restriction dt fs
  | .complement r => .complement (tightenRealDR t r)
  | .intersection a b => .intersection (tightenRealDR t a) (tightenRealDR t b)
  | .union a b => .union (tightenRealDR t a) (tightenRealDR t b)
  | d => d

def tightenRealConcept (p : Problem) : Concept → Concept
  | .conj a b => .conj (tightenRealConcept p a) (tightenRealConcept p b)
  | .disj a b => .disj (tightenRealConcept p a) (tightenRealConcept p b)
  | .some r c => .some r (tightenRealConcept p c)
  | .all r c => .all r (tightenRealConcept p c)
  | .min n r c => .min n r (tightenRealConcept p c)
  | .max n r c => .max n r (tightenRealConcept p c)
  | .dataSome dp d =>
    match findIntRange p dp with
    | some t => .dataSome dp (tightenRealDR t d)
    | none => .dataSome dp d
  | .dataAll dp d =>
    match findIntRange p dp with
    | some t => .dataAll dp (tightenRealDR t d)
    | none => .dataAll dp d
  | .dataMin n dp d =>
    match findIntRange p dp with
    | some t => .dataMin n dp (tightenRealDR t d)
    | none => .dataMin n dp d
  | .dataMax n dp d =>
    match findIntRange p dp with
    | some t => .dataMax n dp (tightenRealDR t d)
    | none => .dataMax n dp d
  | c => c

/-- Replace `owl:real` restrictions on any data property whose declared `DataPropertyRange` is an
    integer datatype with that integer datatype. Preserves exact models (sound and complete) under
    `datatypeMap`. -/
def tightenOwlRealRanges (p : Problem) : Problem :=
  { p with
    tbox := p.tbox.map fun q => ⟨tightenRealConcept p q.sub, tightenRealConcept p q.sup⟩
    keys := p.keys.map fun k => { k with cls := tightenRealConcept p k.cls }
    classAssertions := p.classAssertions.map fun (a, c) => (a, tightenRealConcept p c) }

/-- Add the roles of the edges that `c` asks for: its existentials, or, on the left of an inclusion, its
    universals and at-mosts. -/
def edgeRoles (left : Bool) : Concept → Std.HashSet ALC.OrientedRole → Std.HashSet ALC.OrientedRole
  | .conj a b, s | .disj a b, s => edgeRoles left b (edgeRoles left a s)
  | .some r c, s | .min _ r c, s => edgeRoles left c (if left then s else s.insert r)
  | .all r c, s | .max _ r c, s => edgeRoles left c (if left then s.insert r else s)
  | .self r _, s => s.insert r
  | _, s => s

/-- `roles` and the roles above them. -/
def withSuperRoles (p : Problem) (roles : Std.HashSet ALC.OrientedRole) : Std.HashSet ALC.OrientedRole := Id.run do
  if roles.isEmpty then return roles
  let above := fun (m : Std.HashMap ALC.OrientedRole (List ALC.OrientedRole)) (r s : ALC.OrientedRole) =>
    m.alter r fun o => some (s :: o.getD [])
  let ups := p.rules.foldl (init := {}) fun m (r, s) => above (above m r s) (ALC.converse r) (ALC.converse s)
  let mut seen := roles
  let mut todo := seen.toArray
  let mut i := 0
  while h : i < todo.size do
    for s in ups.getD todo[i] [] do
      if !seen.contains s then
        seen := seen.insert s
        todo := todo.push s
    i := i + 1
  return seen

/-- Roles that role chains lead to, in both directions. -/
def chainHeads (p : Problem) : Std.HashSet ALC.OrientedRole :=
  p.chains.foldl (init := {}) fun s ch => (s.insert (ch.head, false)).insert (ch.head, true)

/-- Roles that a node may have at its end of an edge without an existential of its own: role chains lead
    to them, a predecessor asked for the converse, or an assertion gives the edge (`ore_ont_16056`). -/
def unmarkedRoles (p : Problem) : Std.HashSet ALC.OrientedRole :=
  let asked := p.tbox.foldl (init := {}) fun s q => edgeRoles true q.sub (edgeRoles false q.sup s)
  let asked := p.classAssertions.foldl (init := asked) fun s ac => edgeRoles false ac.2 s
  let asked := p.objAssertions.foldl (init := asked) fun s (r, _, _) => (s.insert (r, false)).insert (r, true)
  withSuperRoles p (asked.fold (fun s r => s.insert (ALC.converse r)) (chainHeads p))

/-- `⊤ ⊑ ∀r.c` and `⊤ ⊑ ≤n r.c` only say something about nodes with an `r`-edge, so they equal
    `∃r.⊤ ⊑ ∀r.c` and `∃r.⊤ ⊑ ≤n r.c`. Not for the roles in `skip`: there a node may have the edge
    without the label `∃r.⊤`. A range of such a role becomes `∃r⁻.⊤ ⊑ c`, which every edge gives its
    target (`edgeGives`), unless the role is in `keep`. -/
def guardTopInclusion (skip keep : Std.HashSet ALC.OrientedRole) : Inclusion → Inclusion
  | ⟨.top, .all r c⟩ =>
    if !skip.contains r then ⟨.some r .top, .all r c⟩
    else if keep.contains r then ⟨.top, .all r c⟩
    else ⟨.some (ALC.converse r) .top, c⟩
  | ⟨.top, .max n r c⟩ =>
    if skip.contains r then ⟨.top, .max n r c⟩ else ⟨.some r .top, .max n r c⟩
  | q => q

/-- `A ⊔ B ⊑ C` equals `A ⊑ C` and `B ⊑ C`. A long enumeration is a union nested once per
    member; kept as an antecedent, each member's node would carry every union above it. -/
def splitUnionAntecedent (sub sup : Concept) (acc : List Inclusion) : List Inclusion :=
  match sub with
  | .disj a b => splitUnionAntecedent a sup (splitUnionAntecedent b sup acc)
  | c => ⟨c, sup⟩ :: acc

scoped instance : Hashable Concept := ⟨hashConcept⟩

/-- The number of members of a union. -/
def unionSize : Concept → Nat
  | .disj a b => unionSize a + unionSize b
  | _ => 1

/-- Add the unions in `c` to `s`, but not the parts of a union (`part`). -/
def addUnions (part : Bool) : Concept → Std.HashSet Concept → Std.HashSet Concept
  | .disj a b, s => addUnions true b (addUnions true a (if part then s else s.insert (.disj a b)))
  | .conj a b, s => addUnions false b (addUnions false a s)
  | .some _ c, s | .all _ c, s | .min _ _ c, s | .max _ _ c, s => addUnions false c s
  | _, s => s

/-- Split the union on the left of `q` if the right side is a class name. A node with a member of the union has the
    union as a label only while an axiom has it on the left, and that label matters:
    - An existential for the union does not see the neighbours that satisfy it without the label, so there is no
      split under anything but a class name (`ore_ont_10929`).
    - A node that must satisfy the union, because some axiom has it on the right (`whole`), has to guess a member
      although it has one. A split only pays there for a long union, whose labels grow with the square of its
      length (`ore_ont_3080` has unions of five, `ore_ont_10949` of thousands). -/
def splitNamed (whole : Std.HashSet Concept) (q : Inclusion) (acc : List Inclusion) : List Inclusion :=
  match q.sup with
  | .lit _ true =>
    if unionSize q.sub < 100 && whole.contains q.sub then q :: acc else splitUnionAntecedent q.sub q.sup acc
  | _ => q :: acc

/-- Attach property ranges, domains and functionality to the nodes that have an edge with the
    property. As consequences of `⊤` they would label every node of the saturation with every
    property (`ore_ont_1270`: 20,000 of them at 49,000 nodes). A property under a universal or an
    at-most on the left of an axiom keeps its form: with the range `c` of `r`, every node satisfies
    `∀r.c`, also one without an edge (`ore_ont_1123`). Where there are fewer than ten thousand such
    labels, they cost nothing and nothing is changed: the model search does better with them (`ore_ont_9540`). -/
def guardTopInclusions (p : Problem) : Problem :=
  let onTop := p.tbox.countP fun q => match q with
    | ⟨.top, .all ..⟩ | ⟨.top, .max ..⟩ => true
    | _ => false
  if onTop * (p.tbox.length + p.classAssertions.length) < 10000 then p else
  let onLeft := fun s => p.tbox.foldl (init := s) fun s q => edgeRoles true q.sub s
  let skip := onLeft (unmarkedRoles p)
  let keep := onLeft (withSuperRoles p (chainHeads p))
  let whole := p.tbox.foldl (init := {}) fun s q => addUnions false q.sup s
  { p with tbox := p.tbox.foldr (init := []) fun q acc => splitNamed whole (guardTopInclusion skip keep q) acc }

end Sabrina.OWL2.Classifiers
