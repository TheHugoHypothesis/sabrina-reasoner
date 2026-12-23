import Proofs.Calculi.Tableau.SROIQD.Termination.SROIQDecidable
import Sabrina.Frontend.IO.FunctionalSyntax
import Proofs.Frontend.IO.FunctionalSyntax

/-! Verdicts of the exact SROIQ(D) procedure on small problems and documents. -/

namespace SabrinaTests.SROIQDecidable

open Sabrina
open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.SROIQD.Termination.BlockedForest
open Sabrina.ALC (OrientedRole converse)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Rank)
open Sabrina.OWL2.SROIQD.Termination

-- 1. Cyclic SRIQ infinite-chain problem (satisfiable with blocking)
private def regRole : IRI := "urn:sroiq:r"

private def regRole2 : IRI := "urn:sroiq:s"

private def regClsA : IRI := "urn:sroiq:A"

private def regClsB : IRI := "urn:sroiq:B"

private def regInd1 : Individual := .named "urn:sroiq:a"

private def regInd2 : Individual := .named "urn:sroiq:b"

private def regInd3 : Individual := .named "urn:sroiq:c"

def cyclicInfProblem : Problem :=
  { tbox := [⟨.top, .some (regRole, false) .top⟩,
             ⟨.top, .max 1 (regRole, true) .top⟩]
    root := .max 0 (regRole, true) .top }

-- 2. Nominal + ABox + role chain + NegativeObjectPropertyAssertion contradiction
def nomChainUnsat : Problem :=
  { chains := [Sabrina.RoleChains.Chain.named [regRole, regRole] regRole2]
    objAssertions := [(regRole, regInd1, regInd2), (regRole, regInd2, regInd3)]
    negObjAssertions := [(regRole2, regInd1, regInd3)]
    root := .top }

def chainRank : Rank := fun r => if r == regRole2 then 1 else 0

-- 3. `HasKey` across a composite role chain forcing a nominal merge that clashes with `diffInds`
def hasKeyChainUnsat : Problem :=
  { chains := [Sabrina.RoleChains.Chain.named [regRole, regRole] regRole2]
    keys := [⟨.lit regClsA true, [(regRole2, false)], []⟩]
    classAssertions := [(regInd1, .lit regClsA true), (regInd2, .lit regClsA true)]
    objAssertions := [(regRole, regInd1, regInd3), (regRole, regInd2, regInd3), (regRole, regInd3, regInd3)]
    diffInds := [(regInd1, regInd2)]
    root := .top }

-- 4. NN-rule regression: nominal `a` has `≤ 1 r⁻.A`, blockable `x` has `A` and `r`-edge to `{a}`,
--    forcing NN-rule expansion of `{a}` + merge of `x` into the NN nominal;
--    with a second distinct `A` pointing to `{a}` and `B` vs `¬B`, yields UNSAT!
def nnRuleUnsat : Problem :=
  { classAssertions := [(regInd1, .max 1 (regRole, true) (.lit regClsA true))]
    root := .conj (.some (regRole, false) (.conj (.lit regClsA true) (.conj (.lit regClsB true) (.some (regRole, false) (.nom regInd1 true)))))
                  (.some (regRole, false) (.conj (.lit regClsA true) (.conj (.lit regClsB false) (.some (regRole, false) (.nom regInd1 true))))) }

-- 5. NN-rule satisfiable regression: nominal `a` has `≤ 1 r⁻.A` and two compatible `A`-predecessors merge cleanly
def nnRuleSat : Problem :=
  { classAssertions := [(regInd1, .max 1 (regRole, true) (.lit regClsA true))]
    root := .conj (.some (regRole, false) (.conj (.lit regClsA true) (.some (regRole, false) (.nom regInd1 true))))
                  (.some (regRole, false) (.conj (.lit regClsA true) (.some (regRole, false) (.nom regInd1 true)))) }

-- 6. End-to-end OWL 2 Direct Semantics source `Ontology` normalized through
--    `Normalize.normalizeWithDefs` (combining role chain, HasKey, ABox, DifferentIndividuals)
private def regOntology : Ontology :=
  [.subObjectPropertyChain [.named regRole, .named regRole] (.named regRole2),
   .hasKey (.named regClsA) [.named regRole2] [],
   .classAssertion (.named regClsA) regInd1,
   .classAssertion (.named regClsA) regInd2,
   .objectAssertion (.named regRole) regInd1 regInd3,
   .objectAssertion (.named regRole) regInd2 regInd3,
   .objectAssertion (.named regRole) regInd3 regInd3,
   .differentIndividuals [regInd1, regInd2]]

private def decideRegOntology? (_ : Unit) : Option Bool :=
  match Sabrina.OWL2.Normalize.normalizeWithDefs regOntology with
  | some (_, p) =>
    if h : p.isSROIQ chainRank = true then some (decideSROIQBool h) else none
  | none => none

-- 7. Concrete datatype `xsd:integer` order-facet interval difference:
--    `[10, 11] \ {10}` has cardinality 1, so `dataMin 2` is UNSAT whereas `dataMin 1` is SAT!
private def regDataProp : IRI := "urn:sroiq:dp"

private def regDataProp2 : IRI := "urn:sroiq:dp2"

private def intLit (s : String) : Literal := ⟨s, Sabrina.OWL2.Datatypes.xsd "integer"⟩

private def range10to11 : DataRange :=
  .restriction (Sabrina.OWL2.Datatypes.xsd "integer")
    [⟨Sabrina.OWL2.Datatypes.xsd "minInclusive", intLit "10"⟩,
     ⟨Sabrina.OWL2.Datatypes.xsd "maxInclusive", intLit "11"⟩]

def intIntervalUnsat : Problem :=
  { root := .conj (.dataMin 2 regDataProp range10to11)
                  (.dataValue regDataProp (intLit "10") false) }

def intIntervalSat : Problem :=
  { root := .conj (.dataMin 1 regDataProp range10to11)
                  (.dataValue regDataProp (intLit "10") false) }

-- 8. Concrete datatype `xsd:boolean` pigeonhole (`dataMin 3` UNSAT, `dataMin 2` SAT)
private def boolRange : DataRange := .datatype (Sabrina.OWL2.Datatypes.xsd "boolean")

def boolPigeonholeUnsat : Problem :=
  { root := .dataMin 3 regDataProp boolRange }

def boolPigeonholeSat : Problem :=
  { root := .dataMin 2 regDataProp boolRange }

-- 9. Global data axioms (`subData`, `disjointData`, `funcData`, `dataRanges`) + ABox data assertions
def dataAxiomsUnsat : Problem :=
  { subData := [(regDataProp, regDataProp2)]
    funcData := [regDataProp2]
    dataRanges := [(regDataProp2, range10to11)]
    dataAssertions := [(regDataProp, regInd1, intLit "10"), (regDataProp2, regInd1, intLit "11")]
    root := .top }

-- 10. Mixed object + data `HasKey` (`k.objProps = [regRole]` and `k.dataProps = [regDataProp]`):
--     Two distinct individuals `a, b ∈ A` sharing object neighbor `c` AND integer literal `"42"`
--     must merge by `HasKey`, clashing with `diffInds`!
def mixedHasKeyUnsat : Problem :=
  { keys := [⟨.lit regClsA true, [(regRole, false)], [regDataProp]⟩]
    classAssertions := [(regInd1, .lit regClsA true), (regInd2, .lit regClsA true)]
    objAssertions := [(regRole, regInd1, regInd3), (regRole, regInd2, regInd3)]
    dataAssertions := [(regDataProp, regInd1, intLit "42"), (regDataProp, regInd2, intLit "42")]
    diffInds := [(regInd1, regInd2)]
    root := .top }

def mixedHasKeySat : Problem :=
  { keys := [⟨.lit regClsA true, [(regRole, false)], [regDataProp]⟩]
    classAssertions := [(regInd1, .lit regClsA true), (regInd2, .lit regClsA true)]
    objAssertions := [(regRole, regInd1, regInd3), (regRole, regInd2, regInd3)]
    dataAssertions := [(regDataProp, regInd1, intLit "42"), (regDataProp, regInd2, intLit "43")]
    diffInds := [(regInd1, regInd2)]
    root := .top }

-- 11. Finite-domain datatype pigeonhole `HasKey`:
--     `HasKey(A, (), (dp))` across 3 pairwise distinct individuals `a, b, c ∈ A` where each has
--     `∃dp.xsd:boolean` (without any explicit literal!). By pigeonhole over `{true, false}`, two
--     of `a, b, c` must share a boolean `dp`-value and merge by `HasKey`, clashing with `diffInds`!
def boolHasKeyPigeonholeUnsat : Problem :=
  { keys := [⟨.lit regClsA true, [], [regDataProp]⟩]
    classAssertions :=
      [(regInd1, .conj (.lit regClsA true) (.dataSome regDataProp boolRange)),
       (regInd2, .conj (.lit regClsA true) (.dataSome regDataProp boolRange)),
       (regInd3, .conj (.lit regClsA true) (.dataSome regDataProp boolRange))]
    diffInds := [(regInd1, regInd2), (regInd1, regInd3), (regInd2, regInd3)]
    root := .top }

def boolHasKeyPigeonholeSat : Problem :=
  { keys := [⟨.lit regClsA true, [], [regDataProp]⟩]
    classAssertions :=
      [(regInd1, .conj (.lit regClsA true) (.dataSome regDataProp boolRange)),
       (regInd2, .conj (.lit regClsA true) (.dataSome regDataProp boolRange))]
    diffInds := [(regInd1, regInd2)]
    root := .top }

-- 12. End-to-end OWL 2 Direct Semantics `Ontology` with concrete datatypes and mixed `HasKey`
--     normalized through `Normalize.normalizeWithDefs`
private def regDataOntology : Ontology :=
  [.subObjectPropertyChain [.named regRole, .named regRole] (.named regRole2),
   .hasKey (.named regClsA) [.named regRole2] [regDataProp],
   .classAssertion (.named regClsA) regInd1,
   .classAssertion (.named regClsA) regInd2,
   .objectAssertion (.named regRole) regInd1 regInd3,
   .objectAssertion (.named regRole) regInd2 regInd3,
   .objectAssertion (.named regRole) regInd3 regInd3,
   .dataAssertion regDataProp regInd1 (intLit "42"),
   .dataAssertion regDataProp regInd2 (intLit "42"),
   .differentIndividuals [regInd1, regInd2]]

private def decideRegDataOntology? (_ : Unit) : Option Bool :=
  match Sabrina.OWL2.Normalize.normalizeWithDefs regDataOntology with
  | some (_, p) =>
    if h : p.isSROIQD chainRank = true then some (decideSROIQDBool h) else none
  | none => none

private def decideOFNRegression (text : String) : Except String Bool := do
  let doc ← FunctionalSyntax.parseDocument text
  let some verdict := decideAdmittedOntology? doc.ontology
    | throw "outside the verified fragment"
  return verdict

private def verdictIs (result : Except String Bool) (expected : Bool) : Bool :=
  match result with
  | .ok b => b == expected
  | .error _ => false

private def w3cDateTimeFunctionality : String := "
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(DataProperty(ex:birthDate))
  Declaration(NamedIndividual(ex:Peter))
  FunctionalDataProperty(ex:birthDate)
  DataPropertyAssertion(ex:birthDate ex:Peter \"1956-06-25T04:00:00-05:00\"^^xsd:dateTime)
  DataPropertyAssertion(ex:birthDate ex:Peter \"1956-06-25T10:00:00+01:00\"^^xsd:dateTime)
)"

private def floatFunctionality : String := "
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(DataProperty(ex:reading))
  Declaration(NamedIndividual(ex:a))
  FunctionalDataProperty(ex:reading)
  DataPropertyAssertion(ex:reading ex:a \"0.1\"^^xsd:float)
  DataPropertyAssertion(ex:reading ex:a \"0.100000001490116119384765625\"^^xsd:float)
)"

private def inverseKeyOntology (first second : String) : String := "
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(Class(ex:Person))
  Declaration(ObjectProperty(ex:identifies))
  Declaration(NamedIndividual(ex:a))
  Declaration(NamedIndividual(ex:b))
  Declaration(NamedIndividual(ex:key))
  HasKey(ex:Person (ObjectInverseOf(ex:identifies)) ())
  ClassAssertion(ex:Person ex:a)
  ClassAssertion(ex:Person ex:b)
  DifferentIndividuals(ex:a ex:b)
" ++ first ++ "\n" ++ second ++ "\n)"

private def stringLengthZero (count : Nat) : String := s!"
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(DataProperty(ex:label))
  Declaration(NamedIndividual(ex:a))
  ClassAssertion(DataMinCardinality({count} ex:label
    DatatypeRestriction(xsd:string xsd:length \"0\"^^xsd:integer)) ex:a)
)"

private def emptyDecimalRange : String := "
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(DataProperty(ex:reading))
  Declaration(NamedIndividual(ex:a))
  DataPropertyRange(ex:reading DatatypeRestriction(xsd:decimal
    xsd:minInclusive \"0.25\"^^xsd:decimal xsd:maxExclusive \"0.25\"^^xsd:decimal))
  DataPropertyAssertion(ex:reading ex:a \"0.25\"^^xsd:decimal)
)"

private def fractionalIntegerBounds (upper : String) : String := "
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(DataProperty(ex:reading))
  Declaration(NamedIndividual(ex:a))
  ClassAssertion(DataSomeValuesFrom(ex:reading DatatypeRestriction(xsd:integer
    xsd:minExclusive \"-1.5\"^^xsd:decimal xsd:maxExclusive \"" ++ upper ++
    "\"^^xsd:decimal)) ex:a)
)"

private def inverseChainOntology (inputEdge head witness : String) : String := "
Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  Declaration(ObjectProperty(ex:t))
  Declaration(NamedIndividual(ex:a))
  Declaration(NamedIndividual(ex:b))
  Declaration(NamedIndividual(ex:c))
  SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(ex:r) ex:s) " ++ head ++ ")
  " ++ inputEdge ++ "
  ObjectPropertyAssertion(ex:s ex:b ex:c)
  " ++ witness ++ "
)"

private def bottomPropertiesOFN (axioms : String) : String :=
  "Prefix(ex:=<http://example.org/>)
Ontology(
  Declaration(Class(ex:Person))
  Declaration(ObjectProperty(ex:r))
  Declaration(ObjectProperty(ex:s))
  Declaration(DataProperty(ex:value))
  Declaration(NamedIndividual(ex:a))
  Declaration(NamedIndividual(ex:b))
  " ++ axioms ++ "
)"

private def decideBottomProperties (axioms : String) : Except String Bool :=
  decideOFNRegression (bottomPropertiesOFN axioms)

private theorem cyclicInf_admitted : cyclicInfProblem.isSROIQ sroiqRank = true := by decide

#guard decideSROIQBool cyclicInf_admitted == true

private theorem nomChainUnsat_admitted : nomChainUnsat.isSROIQ chainRank = true := by decide

#guard decideSROIQBool nomChainUnsat_admitted == false

private theorem hasKeyChainUnsat_admitted : hasKeyChainUnsat.isSROIQ chainRank = true := by decide

#guard decideSROIQBool hasKeyChainUnsat_admitted == false

private theorem nnRuleUnsat_admitted : nnRuleUnsat.isSROIQ sroiqRank = true := by decide

#guard decideSROIQBool nnRuleUnsat_admitted == false

private theorem nnRuleSat_admitted : nnRuleSat.isSROIQ sroiqRank = true := by decide

#guard decideSROIQBool nnRuleSat_admitted == true

#guard decideRegOntology? () == some false

private theorem intIntervalUnsat_admitted : intIntervalUnsat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool intIntervalUnsat_admitted == false

private theorem intIntervalSat_admitted : intIntervalSat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool intIntervalSat_admitted == true

private theorem boolPigeonholeUnsat_admitted : boolPigeonholeUnsat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool boolPigeonholeUnsat_admitted == false

private theorem boolPigeonholeSat_admitted : boolPigeonholeSat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool boolPigeonholeSat_admitted == true

private theorem dataAxiomsUnsat_admitted : dataAxiomsUnsat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool dataAxiomsUnsat_admitted == false

private theorem mixedHasKeyUnsat_admitted : mixedHasKeyUnsat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool mixedHasKeyUnsat_admitted == false

private theorem mixedHasKeySat_admitted : mixedHasKeySat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool mixedHasKeySat_admitted == true

private theorem boolHasKeyPigeonholeUnsat_admitted :
    boolHasKeyPigeonholeUnsat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool boolHasKeyPigeonholeUnsat_admitted == false

private theorem boolHasKeyPigeonholeSat_admitted :
    boolHasKeyPigeonholeSat.isSROIQD sroiqRank = true := by decide

#guard decideSROIQDBool boolHasKeyPigeonholeSat_admitted == true

#guard decideRegDataOntology? () == some false

#guard verdictIs (decideOFNRegression w3cDateTimeFunctionality) false

#guard verdictIs (decideOFNRegression floatFunctionality) true

#guard verdictIs (decideOFNRegression (inverseKeyOntology
  "ObjectPropertyAssertion(ex:identifies ex:key ex:a)"
  "ObjectPropertyAssertion(ex:identifies ex:key ex:b)")) false

#guard verdictIs (decideOFNRegression (inverseKeyOntology
  "ObjectPropertyAssertion(ex:identifies ex:a ex:key)"
  "ObjectPropertyAssertion(ex:identifies ex:b ex:key)")) true

#guard verdictIs (decideOFNRegression (stringLengthZero 1)) true

#guard verdictIs (decideOFNRegression (stringLengthZero 2)) false

#guard verdictIs (decideOFNRegression emptyDecimalRange) false

#guard verdictIs (decideOFNRegression (fractionalIntegerBounds "-0.5")) true

#guard verdictIs (decideOFNRegression (fractionalIntegerBounds "-1.0")) false

#guard verdictIs (decideOFNRegression (inverseChainOntology
  "ObjectPropertyAssertion(ex:r ex:b ex:a)" "ex:t"
  "NegativeObjectPropertyAssertion(ex:t ex:a ex:c)")) false

#guard verdictIs (decideOFNRegression (inverseChainOntology
  "ObjectPropertyAssertion(ex:r ex:a ex:b)" "ex:t"
  "NegativeObjectPropertyAssertion(ex:t ex:a ex:c)")) true

#guard verdictIs (decideOFNRegression (inverseChainOntology
  "ObjectPropertyAssertion(ex:r ex:b ex:a)" "ObjectInverseOf(ex:t)"
  "NegativeObjectPropertyAssertion(ex:t ex:c ex:a)")) false

#guard verdictIs (decideOFNRegression (inverseChainOntology
  "ObjectPropertyAssertion(ex:r ex:b ex:a)" "ObjectInverseOf(ex:t)"
  "NegativeObjectPropertyAssertion(ex:t ex:a ex:c)")) true

#guard verdictIs (decideBottomProperties "
  ClassAssertion(ObjectAllValuesFrom(ObjectInverseOf(owl:bottomObjectProperty) owl:Nothing) ex:a)
  NegativeObjectPropertyAssertion(owl:bottomObjectProperty ex:a ex:b)") true

#guard verdictIs (decideBottomProperties "
  ClassAssertion(ObjectSomeValuesFrom(ObjectInverseOf(owl:bottomObjectProperty) owl:Thing) ex:a)") false

#guard verdictIs (decideBottomProperties "
  ObjectPropertyAssertion(owl:bottomObjectProperty ex:a ex:b)") false

#guard verdictIs (decideBottomProperties "
  ReflexiveObjectProperty(owl:bottomObjectProperty)") false

#guard verdictIs (decideBottomProperties "
  SubObjectPropertyOf(ObjectPropertyChain(owl:bottomObjectProperty ex:s) ex:r)
  ObjectPropertyAssertion(ex:s ex:a ex:b)
  NegativeObjectPropertyAssertion(ex:r ex:a ex:b)") true

#guard verdictIs (decideBottomProperties "
  SubObjectPropertyOf(ObjectPropertyChain(ObjectInverseOf(ex:r) ex:s) owl:bottomObjectProperty)
  ObjectPropertyAssertion(ex:r ex:b ex:a)
  ObjectPropertyAssertion(ex:s ex:b ex:a)") false

#guard verdictIs (decideBottomProperties "
  SubObjectPropertyOf(ex:r owl:bottomObjectProperty)
  ObjectPropertyAssertion(ex:r ex:a ex:b)") false

#guard verdictIs (decideBottomProperties "
  ClassAssertion(DataExactCardinality(0 owl:bottomDataProperty rdfs:Literal) ex:a)
  NegativeDataPropertyAssertion(owl:bottomDataProperty ex:a \"true\"^^xsd:boolean)") true

#guard verdictIs (decideBottomProperties "
  ClassAssertion(DataMinCardinality(1 owl:bottomDataProperty rdfs:Literal) ex:a)") false

#guard verdictIs (decideBottomProperties "
  SubDataPropertyOf(ex:value owl:bottomDataProperty)
  DataPropertyAssertion(ex:value ex:a \"true\"^^xsd:boolean)") false

#guard verdictIs (decideBottomProperties "
  HasKey(ex:Person (owl:bottomObjectProperty) (owl:bottomDataProperty))
  ClassAssertion(ex:Person ex:a)
  ClassAssertion(ex:Person ex:b)
  DifferentIndividuals(ex:a ex:b)") true

-- The chain is vacuous semantically, but it still makes its head non-simple.
#guard (decideBottomProperties "
  SubObjectPropertyOf(ObjectPropertyChain(owl:bottomObjectProperty ex:s) ex:r)
  FunctionalObjectProperty(ex:r)").isOk == false

-- A semantically vacuous recursive chain still needs a source rank.
#guard (decideBottomProperties "
  SubObjectPropertyOf(ObjectPropertyChain(ex:r ex:r owl:bottomObjectProperty) ex:r)").isOk == false

end SabrinaTests.SROIQDecidable
