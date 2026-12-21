import Sabrina.Semantics.SROIQD.Semantics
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
- `strengthenCustomData p`: semantically stronger (`(strengthenCustomData p).Models i' →
  p.Models (strengthenInterp i')` with identical object domain and class extensions),
  so every satisfiability and non-subsumption witnessed for it holds for `p`.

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

private def drHasCustom : DataRange → Bool
  | .datatype t => isCustomDT t
  | .complement r => drHasCustom r
  | .intersection a b | .union a b => drHasCustom a || drHasCustom b
  | .oneOf ls => ls.any isCustomLit
  | .restriction t fs => isCustomDT t || fs.any fun f => isCustomLit f.bound

private def drNoCustomRestr : DataRange → Bool
  | .datatype _ | .oneOf _ => true
  | .complement r => drNoCustomRestr r
  | .intersection a b | .union a b => drNoCustomRestr a && drNoCustomRestr b
  | .restriction t fs => !isCustomDT t && fs.all fun f => !isCustomLit f.bound

private def litBuiltinValid (l : Literal) : Bool :=
  isCustomLit l || (decodeLiteral l).isSome

private def drBuiltinLitsValid : DataRange → Bool
  | .datatype _ => true
  | .complement r => drBuiltinLitsValid r
  | .intersection a b | .union a b => drBuiltinLitsValid a && drBuiltinLitsValid b
  | .oneOf ls => ls.all litBuiltinValid
  | .restriction _ fs => fs.all fun f => litBuiltinValid f.bound

private def conceptHasCustom : Concept → Bool
  | .top | .bottom | .lit .. | .nom .. | .self .. => false
  | .conj a b | .disj a b => conceptHasCustom a || conceptHasCustom b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => conceptHasCustom c
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => drHasCustom d
  | .dataValue _ l _ => isCustomLit l

private def conceptNoCustomRestr : Concept → Bool
  | .top | .bottom | .lit .. | .nom .. | .self .. | .dataValue .. => true
  | .conj a b | .disj a b => conceptNoCustomRestr a && conceptNoCustomRestr b
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => conceptNoCustomRestr c
  | .dataSome _ d | .dataAll _ d | .dataMin _ _ d | .dataMax _ _ d => drNoCustomRestr d

private def conceptBuiltinLitsValid : Concept → Bool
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

private theorem weakenDR_mono {dm : DatatypeMap} (i : Interpretation dm) (y : i.Data) :
    ∀ (dr : DataRange) (pos : Bool),
      (if pos then dataHolds i y dr → dataHolds i y (weakenDR true dr)
       else dataHolds i y (weakenDR false dr) → dataHolds i y dr)
  | .datatype t, pos => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR]
    · split
      · intro h; exact absurd (i.literalDatatypeExt y) h
      · exact id
    · split
      · intro _; exact i.literalDatatypeExt y
      · exact id
  | .complement r, pos => by
    have ih := weakenDR_mono i y r (!pos)
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, weakenDR, dataHolds] at ih ⊢
    · exact mt ih
    · exact mt ih
  | .intersection a b, pos => by
    have iha := weakenDR_mono i y a pos
    have ihb := weakenDR_mono i y b pos
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR, dataHolds] at iha ihb ⊢
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
  | .union a b, pos => by
    have iha := weakenDR_mono i y a pos
    have ihb := weakenDR_mono i y b pos
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR, dataHolds] at iha ihb ⊢
    · exact Or.imp iha ihb
    · exact Or.imp iha ihb
  | .oneOf ls, pos => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR]
    · split
      · intro h; exact absurd (i.literalDatatypeExt y) h
      · exact id
    · split
      · intro _; exact i.literalDatatypeExt y
      · exact id
  | .restriction t fs, pos => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenDR]
    · split
      · intro h; exact absurd (i.literalDatatypeExt y) h
      · exact id
    · split
      · intro _; exact i.literalDatatypeExt y
      · exact id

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

private theorem atLeast_mono {α : Type} {n : Nat} {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : AtLeast n P → AtLeast n Q
  | ⟨xs, hlen, hnd, hall⟩ => ⟨xs, hlen, hnd, fun x hx => h x (hall x hx)⟩

private theorem weakenConcept_mono {dm : DatatypeMap} (i : Interpretation dm) :
    ∀ (c : Concept) (pos : Bool) (x : i.Object),
      (if pos then holds i x c → holds i x (weakenConcept true c)
       else holds i x (weakenConcept false c) → holds i x c)
  | .top, pos, _ | .bottom, pos, _ | .lit _ _, pos, _ | .nom _ _, pos, _ | .self _ _, pos, _ => by
    cases pos <;> exact id
  | .conj a b, pos, x => by
    have iha := weakenConcept_mono i a pos x
    have ihb := weakenConcept_mono i b pos x
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds] at iha ihb ⊢
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
    · exact fun ⟨h1, h2⟩ => ⟨iha h1, ihb h2⟩
  | .disj a b, pos, x => by
    have iha := weakenConcept_mono i a pos x
    have ihb := weakenConcept_mono i b pos x
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds] at iha ihb ⊢
    · exact Or.imp iha ihb
    · exact Or.imp iha ihb
  | .some r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · rintro ⟨y, hr, hc⟩
      exact ⟨y, hr, by simpa using weakenConcept_mono i c false y hc⟩
    · rintro ⟨y, hr, hc⟩
      exact ⟨y, hr, by simpa using weakenConcept_mono i c true y hc⟩
  | .all r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · intro hall y hr
      exact by simpa using weakenConcept_mono i c false y (hall y hr)
    · intro hall y hr
      exact by simpa using weakenConcept_mono i c true y (hall y hr)
  | .min n r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · exact atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c false y hc⟩
    · exact atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c true y hc⟩
  | .max n r c, pos, x => by
    cases pos <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, weakenConcept, holds]
    · exact mt (atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c true y hc⟩)
    · exact mt (atLeast_mono fun y ⟨hr, hc⟩ => ⟨hr, by simpa using weakenConcept_mono i c false y hc⟩)
  | .dataSome r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · rintro ⟨y, hr, hd⟩
      exact ⟨y, hr, by simpa using weakenDR_mono i y d false hd⟩
    · rintro ⟨y, hr, hd⟩
      exact ⟨y, hr, by simpa using weakenDR_mono i y d true hd⟩
  | .dataAll r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · intro hall y hr
      exact by simpa using weakenDR_mono i y d false (hall y hr)
    · intro hall y hr
      exact by simpa using weakenDR_mono i y d true (hall y hr)
  | .dataMin n r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, weakenConcept, holds]
    · exact atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d false hd⟩
    · exact atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d true hd⟩
  | .dataMax n r d, pos, x => by
    cases pos <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, weakenConcept, holds]
    · exact mt (atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d true hd⟩)
    · exact mt (atLeast_mono fun y ⟨hr, hd⟩ => ⟨hr, by simpa using weakenDR_mono i y d false hd⟩)
  | .dataValue r l true, pos, x => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenConcept]
    · split
      · intro h; cases h
      · exact id
    · split
      · intro h; exact ⟨i.literalValue l, h, i.literalDatatypeExt _⟩
      · exact id
  | .dataValue r l false, pos, x => by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, weakenConcept]
    · split
      · intro hall hval
        exact hall (i.literalValue l) hval (i.literalDatatypeExt _)
      · exact id
    · split
      · intro _; trivial
      · exact id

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

theorem weakenCustomData_models {dm : DatatypeMap} {i : Interpretation dm} {p : Problem}
    (hm : p.Models i) : (weakenCustomData p).Models i where
  tbox := by
    intro q hq x hsub
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    have h1 : holds i x q₀.sub := by simpa using weakenConcept_mono i q₀.sub false x hsub
    have h2 : holds i x q₀.sup := hm.tbox q₀ hq₀ x h1
    simpa using weakenConcept_mono i q₀.sup true x h2
  rules := hm.rules
  chains := hm.chains
  reflexive := hm.reflexive
  irreflexive := hm.irreflexive
  asymmetric := hm.asymmetric
  disjoint := hm.disjoint
  subData := hm.subData
  disjointData := hm.disjointData
  funcData := hm.funcData
  dataRanges := by
    intro rd hrd x y hxy
    obtain ⟨⟨dp, d⟩, hrd₀, rfl⟩ := List.mem_map.mp hrd
    have h1 : dataHolds i y d := hm.dataRanges (dp, d) hrd₀ x y hxy
    simpa using weakenDR_mono i y d true h1
  keys := by
    intro k hk x y hx hy hnx hny hobj hdat
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
    have hx' : holds i x k₀.cls := by simpa using weakenConcept_mono i k₀.cls false x hx
    have hy' : holds i y k₀.cls := by simpa using weakenConcept_mono i k₀.cls false y hy
    exact hm.keys k₀ hk₀ x y hx' hy' hnx hny hobj hdat
  classAssertions := by
    intro ac hac
    rcases List.mem_append.mp hac with h1 | h2
    · obtain ⟨⟨a, c⟩, hac₀, rfl⟩ := List.mem_map.mp h1
      simpa using weakenConcept_mono i c true (i.individuals a) (hm.classAssertions (a, c) hac₀)
    · obtain ⟨⟨dp, a, l⟩, hmem, rfl⟩ := List.mem_map.mp h2
      have hda := (List.mem_filter.mp hmem).1
      exact ⟨i.literalValue l, hm.dataAssertions (dp, a, l) hda, i.literalDatatypeExt _⟩
  objAssertions := hm.objAssertions
  negObjAssertions := hm.negObjAssertions
  sameInds := hm.sameInds
  diffInds := hm.diffInds
  dataAssertions := fun ral h => hm.dataAssertions ral (List.mem_filter.mp h).1
  negDataAssertions := fun ral h => hm.negDataAssertions ral (List.mem_filter.mp h).1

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

def strengthenLit (l : Literal) : Literal :=
  if isCustomLit l then dummyLitFor l.datatype else l

def strengthenDRWith (f : Literal → Literal) : DataRange → DataRange
  | .datatype t => if isCustomDT t then .datatype literalDatatype else .datatype t
  | .complement r => .complement (strengthenDRWith f r)
  | .intersection a b => .intersection (strengthenDRWith f a) (strengthenDRWith f b)
  | .union a b => .union (strengthenDRWith f a) (strengthenDRWith f b)
  | .oneOf ls => .oneOf (ls.map f)
  | .restriction t fs => .restriction t fs

def strengthenConceptWith (f : Literal → Literal) : Concept → Concept
  | .top => .top
  | .bottom => .bottom
  | .lit s b => .lit s b
  | .nom a b => .nom a b
  | .self r b => .self r b
  | .conj a b => .conj (strengthenConceptWith f a) (strengthenConceptWith f b)
  | .disj a b => .disj (strengthenConceptWith f a) (strengthenConceptWith f b)
  | .some r c => .some r (strengthenConceptWith f c)
  | .all r c => .all r (strengthenConceptWith f c)
  | .min n r c => .min n r (strengthenConceptWith f c)
  | .max n r c => .max n r (strengthenConceptWith f c)
  | .dataSome r d => .dataSome r (strengthenDRWith f d)
  | .dataAll r d => .dataAll r (strengthenDRWith f d)
  | .dataMin n r d => .dataMin n r (strengthenDRWith f d)
  | .dataMax n r d => .dataMax n r (strengthenDRWith f d)
  | .dataValue r l b => .dataValue r (f l) b

def strengthenCustomDataWith (f : Literal → Literal) (p : Problem) : Problem :=
  { p with
    tbox := p.tbox.map fun q => ⟨strengthenConceptWith f q.sub, strengthenConceptWith f q.sup⟩
    dataRanges := p.dataRanges.map fun (dp, d) => (dp, strengthenDRWith f d)
    keys := p.keys.map fun k => { k with cls := strengthenConceptWith f k.cls }
    classAssertions := p.classAssertions.map fun (a, c) => (a, strengthenConceptWith f c)
    dataAssertions := p.dataAssertions.map fun (dp, a, l) => (dp, a, f l)
    negDataAssertions := p.negDataAssertions.map fun (dp, a, l) => (dp, a, f l) }

def strengthenCustomData (p : Problem) : Problem :=
  strengthenCustomDataWith (strengthenLitFor p) p

private theorem isCustomDT_false_of_builtin {r : IRI} (h : datatypeMap.builtin r) :
    isCustomDT r = false := by
  have hsup : supportedDatatype r = true := h
  simp [isCustomDT, hsup]

private theorem isCustomLit_false_of_lexical {l : Literal} {v : Value}
    (h : datatypeMap.lexicalValue l = some v) : isCustomLit l = false := by
  have hd : decodeLiteral l = some v := h
  simp [isCustomLit, hd]

/-- Pull back a model `i'` of `strengthenCustomDataWith f p` to a model of `p` with the exact same
    `Object`, `Data`, `classes`, `objectProperties`, `dataProperties`, and `individuals`. -/
def strengthenInterpWith (f : Literal → Literal) (hf : ∀ l, isCustomLit l = false → f l = l)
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
  datatypes := fun r y => if isCustomDT r then True else i'.datatypes r y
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

def strengthenInterp (p : Problem) (i' : Interpretation datatypeMap) : Interpretation datatypeMap :=
  strengthenInterpWith (strengthenLitFor p) (fun _ h => strengthenLitFor_eq_self p h) i'

private theorem dataHolds_strengthenInterpWith (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l)
    (i' : Interpretation datatypeMap) (y : i'.Data) :
    ∀ (dr : DataRange), drNoCustomRestr dr = true →
      (dataHolds (strengthenInterpWith f hf i') y dr ↔ dataHolds i' y (strengthenDRWith f dr))
  | .datatype t, _ => by
    simp only [dataHolds, strengthenInterpWith, strengthenDRWith]
    cases h : isCustomDT t with
    | true => simp only [↓reduceIte, dataHolds, i'.literalDatatypeExt y]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, dataHolds]
  | .complement r, h => not_congr (dataHolds_strengthenInterpWith f hf i' y r h)
  | .intersection a b, h => by
    simp only [drNoCustomRestr, Bool.and_eq_true] at h
    exact and_congr (dataHolds_strengthenInterpWith f hf i' y a h.1)
      (dataHolds_strengthenInterpWith f hf i' y b h.2)
  | .union a b, h => by
    simp only [drNoCustomRestr, Bool.and_eq_true] at h
    exact or_congr (dataHolds_strengthenInterpWith f hf i' y a h.1)
      (dataHolds_strengthenInterpWith f hf i' y b h.2)
  | .oneOf ls, _ => by
    simp only [dataHolds, strengthenInterpWith, strengthenDRWith, List.mem_map]
    constructor
    · rintro ⟨l, hl, hEq⟩; exact ⟨f l, ⟨l, hl, rfl⟩, hEq⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, hEq⟩; exact ⟨l, hl, hEq⟩
  | .restriction t fs, h => by
    simp only [drNoCustomRestr, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [dataHolds, strengthenInterpWith, strengthenDRWith, h.1, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem holds_strengthenInterpWith (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l)
    (i' : Interpretation datatypeMap) :
    ∀ (c : Concept), conceptNoCustomRestr c = true → ∀ x,
      holds (strengthenInterpWith f hf i') x c ↔ holds i' x (strengthenConceptWith f c)
  | .top, _, _ | .bottom, _, _ => Iff.rfl
  | .lit _ b, _, _ | .nom _ b, _, _ | .self _ b, _, _ => by cases b <;> rfl
  | .conj a b, h, x => by
    simp only [conceptNoCustomRestr, Bool.and_eq_true] at h
    exact and_congr (holds_strengthenInterpWith f hf i' a h.1 x)
      (holds_strengthenInterpWith f hf i' b h.2 x)
  | .disj a b, h, x => by
    simp only [conceptNoCustomRestr, Bool.and_eq_true] at h
    exact or_congr (holds_strengthenInterpWith f hf i' a h.1 x)
      (holds_strengthenInterpWith f hf i' b h.2 x)
  | .some r c, h, x =>
    exists_congr fun y => and_congr Iff.rfl (holds_strengthenInterpWith f hf i' c h y)
  | .all r c, h, x =>
    forall_congr' fun y => imp_congr Iff.rfl (holds_strengthenInterpWith f hf i' c h y)
  | .min n r c, h, x => by
    have hp : (fun y => holdsOriented (strengthenInterpWith f hf i') r x y ∧
        holds (strengthenInterpWith f hf i') y c) =
        (fun y => holdsOriented i' r x y ∧ holds i' y (strengthenConceptWith f c)) := by
      funext y; exact propext (and_congr Iff.rfl (holds_strengthenInterpWith f hf i' c h y))
    change AtLeast n (fun y => holdsOriented (strengthenInterpWith f hf i') r x y ∧
      holds (strengthenInterpWith f hf i') y c) ↔ _
    rw [hp]; rfl
  | .max n r c, h, x => by
    have hp : (fun y => holdsOriented (strengthenInterpWith f hf i') r x y ∧
        holds (strengthenInterpWith f hf i') y c) =
        (fun y => holdsOriented i' r x y ∧ holds i' y (strengthenConceptWith f c)) := by
      funext y; exact propext (and_congr Iff.rfl (holds_strengthenInterpWith f hf i' c h y))
    change ¬ AtLeast (n + 1) (fun y => holdsOriented (strengthenInterpWith f hf i') r x y ∧
      holds (strengthenInterpWith f hf i') y c) ↔ _
    rw [hp]; rfl
  | .dataSome r d, h, x =>
    exists_congr fun y => and_congr Iff.rfl (dataHolds_strengthenInterpWith f hf i' y d h)
  | .dataAll r d, h, x =>
    forall_congr' fun y => imp_congr Iff.rfl (dataHolds_strengthenInterpWith f hf i' y d h)
  | .dataMin n r d, h, x => by
    have hp : (fun y => (strengthenInterpWith f hf i').dataProperties r x y ∧
        dataHolds (strengthenInterpWith f hf i') y d) =
        (fun y => i'.dataProperties r x y ∧ dataHolds i' y (strengthenDRWith f d)) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_strengthenInterpWith f hf i' y d h))
    change AtLeast n (fun y => (strengthenInterpWith f hf i').dataProperties r x y ∧
      dataHolds (strengthenInterpWith f hf i') y d) ↔ _
    rw [hp]; rfl
  | .dataMax n r d, h, x => by
    have hp : (fun y => (strengthenInterpWith f hf i').dataProperties r x y ∧
        dataHolds (strengthenInterpWith f hf i') y d) =
        (fun y => i'.dataProperties r x y ∧ dataHolds i' y (strengthenDRWith f d)) := by
      funext y; exact propext (and_congr Iff.rfl (dataHolds_strengthenInterpWith f hf i' y d h))
    change ¬ AtLeast (n + 1) (fun y => (strengthenInterpWith f hf i').dataProperties r x y ∧
      dataHolds (strengthenInterpWith f hf i') y d) ↔ _
    rw [hp]; rfl
  | .dataValue r l b, _, x => by cases b <;> rfl

private theorem objPath_strengthenInterpWith (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l)
    (i' : Interpretation datatypeMap)
    (rs : List Sabrina.ALC.OrientedRole) (x y : i'.Object) :
    objPath (strengthenInterpWith f hf i') rs x y ↔ objPath i' rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rest ih =>
    exact exists_congr fun z => and_congr (by cases r.2 <;> rfl) (ih z)

theorem strengthenCustomDataWith_models (f : Literal → Literal)
    (hf : ∀ l, isCustomLit l = false → f l = l)
    {i' : Interpretation datatypeMap} {p : Problem}
    (hcust : problemHasCustomData p = true)
    (hm : (strengthenCustomDataWith f p).Models i') : p.Models (strengthenInterpWith f hf i') := by
  unfold problemHasCustomData at hcust
  simp only [Bool.and_eq_true, List.all_eq_true] at hcust
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, htbox⟩, hdrs⟩, hkeys⟩, hca⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hcust
  exact {
    tbox := fun q hq x hsub => by
      have hnc := htbox q hq
      have h1 := (holds_strengthenInterpWith f hf i' q.sub hnc.1 x).mp hsub
      have h2 := hm.tbox ⟨strengthenConceptWith f q.sub, strengthenConceptWith f q.sup⟩
        (List.mem_map.mpr ⟨q, hq, rfl⟩) x h1
      exact (holds_strengthenInterpWith f hf i' q.sup hnc.2 x).mpr h2
    rules := hm.rules
    chains := fun c hc x y hp =>
      hm.chains c hc x y ((objPath_strengthenInterpWith f hf i' c.body x y).mp hp)
    reflexive := hm.reflexive
    irreflexive := hm.irreflexive
    asymmetric := hm.asymmetric
    disjoint := hm.disjoint
    subData := hm.subData
    disjointData := hm.disjointData
    funcData := hm.funcData
    dataRanges := fun rd hrd x y hxy => by
      have h1 := hm.dataRanges (rd.1, strengthenDRWith f rd.2)
        (List.mem_map.mpr ⟨rd, hrd, rfl⟩) x y hxy
      exact (dataHolds_strengthenInterpWith f hf i' y rd.2 (hdrs rd hrd)).mpr h1
    keys := fun k hk x y hx hy hnx hny hobj hdat => by
      have hnc := hkeys k hk
      exact hm.keys { k with cls := strengthenConceptWith f k.cls }
        (List.mem_map.mpr ⟨k, hk, rfl⟩) x y
        ((holds_strengthenInterpWith f hf i' k.cls hnc x).mp hx)
        ((holds_strengthenInterpWith f hf i' k.cls hnc y).mp hy)
        hnx hny hobj hdat
    classAssertions := fun ac hac => by
      have h1 := hm.classAssertions (ac.1, strengthenConceptWith f ac.2)
        (List.mem_map.mpr ⟨ac, hac, rfl⟩)
      exact (holds_strengthenInterpWith f hf i' ac.2 (hca ac hac) (i'.individuals ac.1)).mpr h1
    objAssertions := hm.objAssertions
    negObjAssertions := hm.negObjAssertions
    sameInds := hm.sameInds
    diffInds := hm.diffInds
    dataAssertions := fun ral hral =>
      hm.dataAssertions (ral.1, ral.2.1, f ral.2.2) (List.mem_map.mpr ⟨ral, hral, rfl⟩)
    negDataAssertions := fun ral hral =>
      hm.negDataAssertions (ral.1, ral.2.1, f ral.2.2) (List.mem_map.mpr ⟨ral, hral, rfl⟩)
  }

theorem strengthenCustomData_models {i' : Interpretation datatypeMap} {p : Problem}
    (hcust : problemHasCustomData p = true)
    (hm : (strengthenCustomData p).Models i') : p.Models (strengthenInterp p i') :=
  strengthenCustomDataWith_models (strengthenLitFor p) (fun _ h => strengthenLitFor_eq_self p h)
    hcust hm

/-! ### 3. Sound & Complete Tightening of `owl:real` Restrictions Under Integer Property Ranges -/

private def findIntRange (p : Problem) (dp : IRI) : Option IRI :=
  match p.dataRanges.find? fun (dp', dr) =>
      dp' == dp && match dr with
        | .datatype t => (integerBounds t).isSome
        | _ => false with
  | some (_, .datatype t) => some t
  | _ => none

private theorem findIntRange_sound {p : Problem} {dp t : IRI}
    (h : findIntRange p dp = some t) :
    (dp, .datatype t) ∈ p.dataRanges ∧ (integerBounds t).isSome = true := by
  unfold findIntRange at h
  split at h
  · rename_i dp' hfind
    cases h
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hp.1 ▸ hmem, hp.2⟩
  · cases h

private theorem valueSpace_int_to_real {t : IRI} {v : Value}
    (ht : (integerBounds t).isSome = true) (hv : valueSpace t v) :
    (∃ q, v = .number q) ∧ valueSpace owlReal v := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ht
  have hv' := (valueSpace_integerSubtype_iff hb v).mp hv
  obtain ⟨z, _, rfl⟩ := hv'
  exact ⟨⟨Rat.ofInt z, rfl⟩, (valueSpace_real_iff _).mpr (.inl ⟨Rat.ofInt z, rfl⟩)⟩

private theorem facetSpace_int_iff_real {t : IRI} {f : IRI} {w : Value} {q : Rat}
    (ht : (integerBounds t).isSome = true) (hv : valueSpace t (.number q)) :
    facetSpace t f w (.number q) ↔ facetSpace owlReal f w (.number q) := by
  have hr := (valueSpace_int_to_real ht hv).2
  cases w <;> simp [facetSpace, hv, hr]

private def tightenRealDR (t : IRI) : DataRange → DataRange
  | .restriction dt fs => if dt == owlReal then .restriction t fs else .restriction dt fs
  | .complement r => .complement (tightenRealDR t r)
  | .intersection a b => .intersection (tightenRealDR t a) (tightenRealDR t b)
  | .union a b => .union (tightenRealDR t a) (tightenRealDR t b)
  | d => d

private theorem dataHolds_tightenRealDR_iff {i : Interpretation datatypeMap}
    {t : IRI} (ht : (integerBounds t).isSome = true) {y : i.Data}
    (hy : i.datatypes t y) :
    ∀ (d : DataRange), dataHolds i y (tightenRealDR t d) ↔ dataHolds i y d
  | .datatype _ | .oneOf _ => Iff.rfl
  | .complement r => not_congr (dataHolds_tightenRealDR_iff ht hy r)
  | .intersection a b =>
    and_congr (dataHolds_tightenRealDR_iff ht hy a) (dataHolds_tightenRealDR_iff ht hy b)
  | .union a b =>
    or_congr (dataHolds_tightenRealDR_iff ht hy a) (dataHolds_tightenRealDR_iff ht hy b)
  | .restriction dt fs => by
    simp only [tightenRealDR]
    by_cases hdt : dt = owlReal
    · subst hdt
      simp only [beq_self_eq_true, ↓reduceIte, dataHolds]
      have hbi_t : datatypeMap.builtin t := integerBounds_supported (Option.isSome_iff_exists.mp ht).choose_spec
      have hbi_r : datatypeMap.builtin owlReal := by
        show supportedDatatype owlReal = true; decide
      obtain ⟨v, hv_t, rfl⟩ := (i.datatypeAgreement t hbi_t y).mp hy
      obtain ⟨⟨q, rfl⟩, hv_r⟩ := valueSpace_int_to_real ht hv_t
      have hy_r : i.datatypes owlReal (i.embedValue (.number q)) :=
        (i.datatypeAgreement owlReal hbi_r _).mpr ⟨.number q, hv_r, rfl⟩
      simp only [hy, hy_r, true_and]
      apply forall_congr'
      intro f
      apply imp_congr_right
      intro _
      simp only [facetHolds]
      exact exists_congr fun w => exists_congr fun val =>
        and_congr_right fun _ => and_congr_left fun hEmb => by
          have hvEq : val = Value.number q := i.embedValue_injective hEmb
          subst hvEq
          exact facetSpace_int_iff_real ht hv_t
    · simp [hdt]

private def tightenRealConcept (p : Problem) : Concept → Concept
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

private theorem holds_tightenRealConcept_iff {p : Problem} {i : Interpretation datatypeMap}
    (hdr : ∀ rd ∈ p.dataRanges, ∀ x y, i.dataProperties rd.1 x y → dataHolds i y rd.2) :
    ∀ (c : Concept) (x : i.Object),
      holds i x (tightenRealConcept p c) ↔ holds i x c
  | .top, _ | .bottom, _ | .lit _ _, _ | .nom _ _, _ | .self _ _, _ | .dataValue _ _ _, _ => Iff.rfl
  | .conj a b, x =>
    and_congr (holds_tightenRealConcept_iff hdr a x) (holds_tightenRealConcept_iff hdr b x)
  | .disj a b, x =>
    or_congr (holds_tightenRealConcept_iff hdr a x) (holds_tightenRealConcept_iff hdr b x)
  | .some r c, x =>
    exists_congr fun y => and_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y)
  | .all r c, x =>
    forall_congr' fun y => imp_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y)
  | .min n r c, x => by
    have hp : (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) =
        (fun y => holdsOriented i r x y ∧ holds i y c) := by
      funext y; exact propext (and_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y))
    change AtLeast n (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) ↔
      AtLeast n (fun y => holdsOriented i r x y ∧ holds i y c)
    rw [hp]
  | .max n r c, x => by
    have hp : (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) =
        (fun y => holdsOriented i r x y ∧ holds i y c) := by
      funext y; exact propext (and_congr Iff.rfl (holds_tightenRealConcept_iff hdr c y))
    change ¬ AtLeast (n + 1) (fun y => holdsOriented i r x y ∧ holds i y (tightenRealConcept p c)) ↔
      ¬ AtLeast (n + 1) (fun y => holdsOriented i r x y ∧ holds i y c)
    rw [hp]
  | .dataSome dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      exact exists_congr fun y => and_congr_right fun hxy =>
        dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d
  | .dataAll dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      exact forall_congr' fun y => imp_congr_right fun hxy =>
        dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d
  | .dataMin n dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      have hp : (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) =
          (fun y => i.dataProperties dp x y ∧ dataHolds i y d) := by
        funext y; exact propext (and_congr_right fun hxy =>
          dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d)
      change AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) ↔
        AtLeast n (fun y => i.dataProperties dp x y ∧ dataHolds i y d)
      rw [hp]
  | .dataMax n dp d, x => by
    simp only [tightenRealConcept]
    cases hf : findIntRange p dp with
    | none => rfl
    | some t =>
      obtain ⟨hmem, ht⟩ := findIntRange_sound hf
      have hp : (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) =
          (fun y => i.dataProperties dp x y ∧ dataHolds i y d) := by
        funext y; exact propext (and_congr_right fun hxy =>
          dataHolds_tightenRealDR_iff ht (hdr _ hmem x y hxy) d)
      change ¬ AtLeast (n + 1) (fun y => i.dataProperties dp x y ∧ dataHolds i y (tightenRealDR t d)) ↔
        ¬ AtLeast (n + 1) (fun y => i.dataProperties dp x y ∧ dataHolds i y d)
      rw [hp]

/-- Replace `owl:real` restrictions on any data property whose declared `DataPropertyRange` is an
    integer datatype with that integer datatype. Preserves exact models (sound and complete) under
    `datatypeMap`. -/
def tightenOwlRealRanges (p : Problem) : Problem :=
  { p with
    tbox := p.tbox.map fun q => ⟨tightenRealConcept p q.sub, tightenRealConcept p q.sup⟩
    keys := p.keys.map fun k => { k with cls := tightenRealConcept p k.cls }
    classAssertions := p.classAssertions.map fun (a, c) => (a, tightenRealConcept p c) }

theorem tightenOwlRealRanges_models_iff {i : Interpretation datatypeMap} (p : Problem) :
    p.Models i ↔ (tightenOwlRealRanges p).Models i := by
  constructor
  · intro hm
    have hiff := holds_tightenRealConcept_iff (p := p) (i := i) hm.dataRanges
    exact {
      tbox := fun q hq x hsub => by
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact (hiff q₀.sup x).mpr (hm.tbox q₀ hq₀ x ((hiff q₀.sub x).mp hsub))
      rules := hm.rules
      chains := hm.chains
      reflexive := hm.reflexive
      irreflexive := hm.irreflexive
      asymmetric := hm.asymmetric
      disjoint := hm.disjoint
      subData := hm.subData
      disjointData := hm.disjointData
      funcData := hm.funcData
      dataRanges := hm.dataRanges
      keys := fun k hk x y hx hy hnx hny hobj hdat => by
        obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
        exact hm.keys k₀ hk₀ x y ((hiff k₀.cls x).mp hx) ((hiff k₀.cls y).mp hy)
          hnx hny hobj hdat
      classAssertions := fun ac hac => by
        obtain ⟨⟨a, c⟩, hac₀, rfl⟩ := List.mem_map.mp hac
        exact (hiff c (i.individuals a)).mpr (hm.classAssertions (a, c) hac₀)
      objAssertions := hm.objAssertions
      negObjAssertions := hm.negObjAssertions
      sameInds := hm.sameInds
      diffInds := hm.diffInds
      dataAssertions := hm.dataAssertions
      negDataAssertions := hm.negDataAssertions
    }
  · intro hm
    have hiff := holds_tightenRealConcept_iff (p := p) (i := i) hm.dataRanges
    exact {
      tbox := fun q hq x hsub =>
        (hiff q.sup x).mp (hm.tbox ⟨tightenRealConcept p q.sub, tightenRealConcept p q.sup⟩
          (List.mem_map.mpr ⟨q, hq, rfl⟩) x ((hiff q.sub x).mpr hsub))
      rules := hm.rules
      chains := hm.chains
      reflexive := hm.reflexive
      irreflexive := hm.irreflexive
      asymmetric := hm.asymmetric
      disjoint := hm.disjoint
      subData := hm.subData
      disjointData := hm.disjointData
      funcData := hm.funcData
      dataRanges := hm.dataRanges
      keys := fun k hk x y hx hy hnx hny hobj hdat =>
        hm.keys { k with cls := tightenRealConcept p k.cls } (List.mem_map.mpr ⟨k, hk, rfl⟩)
          x y ((hiff k.cls x).mpr hx) ((hiff k.cls y).mpr hy) hnx hny hobj hdat
      classAssertions := fun ac hac =>
        (hiff ac.2 (i.individuals ac.1)).mp
          (hm.classAssertions (ac.1, tightenRealConcept p ac.2) (List.mem_map.mpr ⟨ac, hac, rfl⟩))
      objAssertions := hm.objAssertions
      negObjAssertions := hm.negObjAssertions
      sameInds := hm.sameInds
      diffInds := hm.diffInds
      dataAssertions := hm.dataAssertions
      negDataAssertions := hm.negDataAssertions
    }

#print axioms weakenCustomData_models
#print axioms strengthenCustomData_models
#print axioms tightenOwlRealRanges_models_iff

end Sabrina.OWL2.Classifiers
