import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Semantics.Rules.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Calculi.Tableau.SROIQD.Termination.ExtendedQueryDecision
import Sabrina.CLI.SWRLProfiles

/-! # The runtime condition for the official semantics

`Ontology.realFree` and `SWRL.rulesRealFree` decide when a `datatypeMap` answer is an answer
under `realDatatypeMap` (`satisfiable_real_iff`, `entails_real_iff`,
`SWRL.satisfiableWithRules_real_iff`). -/

namespace SabrinaTests.RealSemanticsTests

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SWRL

private def A : ClassExpr := .named "http://example.org/A"
private def B : ClassExpr := .named "http://example.org/B"
private def p : IRI := "http://example.org/p"
private def xsdInteger : IRI := "http://www.w3.org/2001/XMLSchema#integer"
private def lit : Literal := ⟨"1", xsdInteger⟩

-- Object-only and ordinary data axioms are real-free.
#guard Ontology.realFree [.subClassOf A B, .dataPropertyRange p (.datatype xsdInteger),
  .subClassOf A (.dataSome p (.complement (.datatype xsdInteger))), .dataAssertion p (.named "a") lit]
-- `SubDataPropertyOf(p, owl:topDataProperty)` holds in every model, so it is allowed.
#guard Ontology.realFree [.subDataProperty p topDataProperty]
-- `owl:real` atoms, other uses of `owl:topDataProperty` and datatype definitions are not.
#guard !Ontology.realFree [.subClassOf A (.dataSome p (.datatype owlReal))]
#guard !Ontology.realFree [.subClassOf A (.dataSome p (.restriction owlReal []))]
#guard !Ontology.realFree [.subClassOf A (.dataAll topDataProperty (.datatype xsdInteger))]
#guard !Ontology.realFree [.subDataProperty topDataProperty p]
#guard !Ontology.realFree [.datatypeDefinition "http://example.org/D" (.datatype xsdInteger)]

-- Rules: object atoms and data atoms on literals are real-free; built-ins and data variables are not.
#guard rulesRealFree [⟨[.classAtom A (.var "x"), .objectPropertyAtom (.named "http://example.org/r") (.var "x") (.var "y")],
  [.classAtom B (.var "y")]⟩]
#guard rulesRealFree [⟨[.dataPropertyAtom p (.var "x") (.lit lit)], [.classAtom B (.var "x")]⟩]
#guard !rulesRealFree [⟨[.dataPropertyAtom p (.var "x") (.var "v")], [.classAtom B (.var "x")]⟩]
-- Data-safe rules: every data variable bound by a body data property atom.
private def q' : IRI := "http://example.org/q"
#guard rulesRealSafe [⟨[.dataPropertyAtom p (.var "x") (.var "v")], [.classAtom B (.var "x")]⟩]
#guard rulesRealSafe [⟨[.dataPropertyAtom p (.var "x") (.var "v"),
    .dataRangeAtom (.datatype xsdInteger) (.var "v")], [.dataPropertyAtom q' (.var "x") (.var "v")]⟩]
-- Unbound: only in the head, or only in a data range atom.
#guard !rulesRealSafe [⟨[.classAtom A (.var "x")], [.dataPropertyAtom q' (.var "x") (.var "v")]⟩]
#guard !rulesRealSafe [⟨[.classAtom A (.var "x"), .dataRangeAtom (.datatype xsdInteger) (.var "v")],
    [.classAtom B (.var "x")]⟩]
-- Bound only through `owl:topDataProperty`, or with an `owl:real` range.
#guard !rulesRealSafe [⟨[.dataPropertyAtom topDataProperty (.var "x") (.var "v")], [.classAtom B (.var "x")]⟩]
#guard !rulesRealSafe [⟨[.dataPropertyAtom p (.var "x") (.var "v"),
    .dataRangeAtom (.datatype owlReal) (.var "v")], [.classAtom B (.var "x")]⟩]
#guard !rulesRealSafe [⟨[.builtinAtom "http://www.w3.org/2003/11/swrlb#greaterThan" [.lit lit, .lit lit]],
    [.classAtom B (.var "x")]⟩]
-- With built-ins (`rulesRealSafeBuiltins`): comparisons on bound variables, outputs of
-- functional built-ins, and `swrlb:equal` bind; built-ins stay out of heads.
private def gt : IRI := "http://www.w3.org/2003/11/swrlb#greaterThan"
private def add : IRI := "http://www.w3.org/2003/11/swrlb#add"
private def eqB : IRI := "http://www.w3.org/2003/11/swrlb#equal"
#guard rulesRealSafeBuiltins [⟨[.dataPropertyAtom p (.var "x") (.var "v"),
    .builtinAtom gt [.var "v", .lit lit]], [.classAtom B (.var "x")]⟩]
#guard rulesRealSafeBuiltins [⟨[.dataPropertyAtom p (.var "x") (.var "v"),
    .builtinAtom add [.var "w", .var "v", .lit lit]], [.dataPropertyAtom q' (.var "x") (.var "w")]⟩]
-- Chains: `w` from `v`, then `u` from `w`, listed in either order.
#guard rulesRealSafeBuiltins [⟨[.builtinAtom add [.var "u", .var "w", .lit lit],
    .builtinAtom add [.var "w", .var "v", .lit lit], .dataPropertyAtom p (.var "x") (.var "v")],
    [.dataPropertyAtom q' (.var "x") (.var "u")]⟩]
#guard rulesRealSafeBuiltins [⟨[.dataPropertyAtom p (.var "x") (.var "v"),
    .builtinAtom eqB [.var "w", .var "v"]], [.dataPropertyAtom q' (.var "x") (.var "w")]⟩]
-- A comparison does not bind; inputs must be bound; no built-in in a head.
#guard !rulesRealSafeBuiltins [⟨[.classAtom A (.var "x"), .builtinAtom gt [.var "v", .lit lit]],
    [.classAtom B (.var "x")]⟩]
#guard !rulesRealSafeBuiltins [⟨[.classAtom A (.var "x"), .builtinAtom add [.var "w", .var "v", .lit lit]],
    [.dataPropertyAtom q' (.var "x") (.var "w")]⟩]
#guard !rulesRealSafeBuiltins [⟨[.dataPropertyAtom p (.var "x") (.var "v")],
    [.builtinAtom gt [.var "v", .lit lit]]⟩]
-- Without built-ins the two conditions agree.
#guard rulesRealSafe [⟨[.dataPropertyAtom p (.var "x") (.var "v")], [.classAtom B (.var "x")]⟩]
#guard !rulesRealFree [⟨[.builtinAtom "http://www.w3.org/2003/11/swrlb#greaterThan" [.lit lit, .lit lit]],
  [.classAtom B (.ind (.named "a"))]⟩]

-- The bridge itself.
example (o : Ontology) (h : o.realFree = true) :
    Satisfiable datatypeMap o ↔ Satisfiable realDatatypeMap o := satisfiable_real_iff h

-- Datatype definitions are covered once unfolded (`Ontology.realFreeUnfolded`): the body of the
-- definition decides, and a query naming the defined datatype is unfolded with it.
private def D : IRI := "http://example.org/D"
private def withDef (body : DataRange) : Ontology :=
  [.datatypeDefinition D body, .subClassOf A (.dataSome p (.datatype D))]
#guard !Ontology.realFree (withDef (.union (.datatype xsdInteger) (.oneOf [lit])))
#guard Ontology.realFreeUnfolded (withDef (.union (.datatype xsdInteger) (.oneOf [lit])))
#guard !Ontology.realFreeUnfolded (withDef (.datatype owlReal))
#guard !Ontology.realFreeUnfolded (withDef (.complement (.restriction owlReal [])))
#guard Ontology.queryRealFree (withDef (.datatype xsdInteger)) [.subClassOf A (.dataSome p (.datatype D))]
#guard !Ontology.queryRealFree (withDef (.datatype xsdInteger)) [.subClassOf A (.dataSome p (.datatype owlReal))]
-- A query cannot add definitions of its own.
#guard !Ontology.queryRealFree (withDef (.datatype xsdInteger)) [.datatypeDefinition D (.datatype xsdInteger)]
-- Cyclic definitions do not unfold, so they stay uncovered.
#guard !Ontology.realFreeUnfolded [.datatypeDefinition D (.datatype D)]

-- `normalizeEL` accepts EL inputs after its freshness check (`normalizeEL_sat_iff` relies on it):
-- nested conjunctions and existentials, equivalences, disjointness, domains and long chains.
private def C : ClassExpr := .named "http://example.org/C"
private def r : ObjectProperty := .named "http://example.org/r"
private def s : ObjectProperty := .named "http://example.org/s"
#guard (EL.normalizeEL [.subClassOf (.intersection A (.objectSome r (.intersection B C))) C,
  .equivalentClasses [A, .objectSome s (.objectSome r B), .intersection B C],
  .disjointClasses [A, B, .objectSome r C], .objectPropertyDomain r (.intersection A B),
  .subObjectPropertyChain [r, s, r, s] s, .transitiveObjectProperty r]).isSome
-- Reusing a conjunction hits the cache; the result is still accepted.
#guard (EL.normalizeEL [.subClassOf (.intersection A B) C, .subClassOf C (.intersection A B),
  .subClassOf (.objectSome r (.intersection A B)) (.objectSome r (.intersection A B))]).isSome
-- Inputs using the reserved auxiliary prefix are rejected.
#guard (EL.normalizeEL [.subClassOf (.named (EL.elAuxPrefix ++ "0")) A]).isNone

-- `owl:real` atoms: the wider encoding of the normalized problem decides `Ontology.realWider`.
#guard Ontology.realWider [.subClassOf A (.dataSome p (.datatype owlReal))]
#guard Ontology.realWider [.subClassOf A (.dataSome p (.restriction owlReal
  [⟨xsd "minExclusive", ⟨"0", xsdInteger⟩⟩, ⟨xsd "maxExclusive", ⟨"1", xsdInteger⟩⟩])),
  .subClassOf (.dataSome p (.datatype owlReal)) B]
-- An ill-typed literal has no value, so the encoding fails.
#guard !Ontology.realWider [.subClassOf A (.dataSome p (.datatype owlReal)),
  .dataAssertion p (.named "http://example.org/a") ⟨"abc", xsdInteger⟩]

-- C.2 complex queries on `owl:real` ontologies: `queryWiderCertified` certifies complex
-- queries (disjunctions, existentials, conjunction assertions) even when modules exceed
-- `enginesFirstAxioms` (64).
private def realProbeOnt : Ontology :=
  [.subClassOf A (.dataSome p (.restriction owlReal [⟨xsd "minInclusive", lit⟩])),
   .subClassOf (.dataSome p (.datatype owlReal)) B,
   .classAssertion A (.named "http://example.org/a")]

#guard Sabrina.OWL2.SROIQD.Termination.ExtendedQuery.queryWiderCertified realProbeOnt
  (.subClassOf A (.union B (.objectSome r A)))
#guard Sabrina.OWL2.SROIQD.Termination.ExtendedQuery.queryWiderCertified realProbeOnt
  (.classAssertion (.intersection B C) (.named "http://example.org/a"))

-- `withQueryRealSemantics` upgrades `real_semantics_certified` to `true` for complex queries
-- on `owl:real` ontologies when `queryWiderCertified` holds.
#guard
  let cl : Sabrina.OWL2.FunctionalSyntax.ResolvedOFNClosure :=
    { prefixes := [], declarations := [], annotationAxioms := [], ontology := realProbeOnt }
  let base := [Sabrina.CLI.realSemanticsField .dlSafe cl]
  let q1 := Axiom.subClassOf A (.union B (.objectSome r A))
  let q2 := Axiom.classAssertion (.intersection B C) (.named "http://example.org/a")
  let f1 := Sabrina.CLI.withQueryRealSemantics base cl q1
  let f2 := Sabrina.CLI.withQueryRealSemantics base cl q2
  f1.contains (Sabrina.CLI.realSemanticsKey, Lean.toJson true) &&
  f2.contains (Sabrina.CLI.realSemanticsKey, Lean.toJson true)

-- C.2 materialization on `owl:real` ontologies: `withWiderRealSemantics` certifies
-- `realProbeOnt` (backed by `materializeOntologyRuntime_sound` under `RealAgree.of_wider`).
#guard
  let cl : Sabrina.OWL2.FunctionalSyntax.ResolvedOFNClosure :=
    { prefixes := [], declarations := [], annotationAxioms := [], ontology := realProbeOnt }
  let base := [Sabrina.CLI.realSemanticsField .dlSafe cl]
  let upgraded := Sabrina.CLI.withWiderRealSemantics base cl
  upgraded.contains (Sabrina.CLI.realSemanticsKey, Lean.toJson true)

end SabrinaTests.RealSemanticsTests
