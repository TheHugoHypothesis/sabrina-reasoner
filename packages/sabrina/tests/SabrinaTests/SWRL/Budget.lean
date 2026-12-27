import SabrinaTests.SWRL.Base

/-! Inconsistent bases, empty bodies, the choice of variables, the grounding budget. -/

namespace SabrinaTests.SWRL

open Lean Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.RDF.OWLMapping Sabrina.OWL2.Materialize Sabrina.CLI

/-! ### 11. Base-Inconsistency Fast-Path, Vacuous Pruning, Cycle-Breaking, & Grounding Budget -/

-- 11a. Base-inconsistent ontology with an expensive 6-variable SWRL rule over 20 individuals:
--      fast-path detects base inconsistency immediately without grounding 20^6 rules.
private def baseInconsistentMultiVarSWRLDoc : String := "
Prefix(ex:=<http://example.org/swrl#>)
Prefix(var:=<urn:swrl:var#>)
Ontology(<http://example.org/swrl/base-inconsistent>
  Declaration(Class(ex:A))
  Declaration(Class(ex:B))
  Declaration(ObjectProperty(ex:r))
  DisjointClasses(ex:A ex:B)
  ClassAssertion(ex:A ex:i0)
  ClassAssertion(ex:B ex:i0)
  ClassAssertion(ex:A ex:i1) ClassAssertion(ex:A ex:i2) ClassAssertion(ex:A ex:i3)
  ClassAssertion(ex:A ex:i4) ClassAssertion(ex:A ex:i5) ClassAssertion(ex:A ex:i6)
  ClassAssertion(ex:A ex:i7) ClassAssertion(ex:A ex:i8) ClassAssertion(ex:A ex:i9)
  ClassAssertion(ex:A ex:i10) ClassAssertion(ex:A ex:i11) ClassAssertion(ex:A ex:i12)
  ClassAssertion(ex:A ex:i13) ClassAssertion(ex:A ex:i14) ClassAssertion(ex:A ex:i15)
  ClassAssertion(ex:A ex:i16) ClassAssertion(ex:A ex:i17) ClassAssertion(ex:A ex:i18)
  ClassAssertion(ex:A ex:i19)
  DLSafeRule(
    Body(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:b))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:d) Variable(var:e))
      ObjectPropertyAtom(ex:r Variable(var:e) Variable(var:f))
      ObjectPropertyAtom(ex:r Variable(var:f) Variable(var:a))
    )
    Head(
      ObjectPropertyAtom(ex:r Variable(var:a) Variable(var:c))
      ObjectPropertyAtom(ex:r Variable(var:b) Variable(var:d))
      ObjectPropertyAtom(ex:r Variable(var:c) Variable(var:e))
    )
  )
)
"

#guard
  let (c1, j1) := OFNQuery.runClassifyDocument "swrl-base-inc" baseInconsistentMultiVarSWRLDoc [] false 2 true
  let (c2, j2) := OFNQuery.run (Json.arr #[
    toJson OFNQuery.requestFormat, toJson "swrl-base-inc-q", toJson baseInconsistentMultiVarSWRLDoc,
    toJson "SubClassOf(ex:A ex:B)"
  ])
  c1 == 0 && jsonFieldStr j1 "verdict" == "INCONSISTENT_ONTOLOGY" &&
  c2 == 0 && jsonFieldStr j2 "verdict" == "INCONSISTENT_ONTOLOGY"

-- 11b. Vacuous-body pruning: `DifferentIndividuals(a, a)` prunes to `[]`, and
--      `DifferentIndividuals(?x, ?y)` over 3 individuals emits only 6 non-diagonal axioms.
#guard
  let vacRule : SWRLRule := {
    body := [
      .differentIndividualsAtom (.ind (.named (ex "a"))) (.ind (.named (ex "a"))),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y"))
    ],
    head := [.classAtom (.named (ex "C")) (.var (vIRI "x"))]
  }
  let inds := [ex "a", ex "b", ex "c"]
  let guardExpr := ClassExpr.named (ex "G")
  encodeDLSafeRuleWithGuard inds guardExpr vacRule == some []

#guard
  let diffRule : SWRLRule := {
    body := [
      .differentIndividualsAtom (.var (vIRI "x")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y"))
    ],
    head := [.objectPropertyAtom (.named (ex "s")) (.var (vIRI "x")) (.var (vIRI "y"))]
  }
  let inds := [ex "a", ex "b", ex "c"]
  let guardExpr := ClassExpr.named (ex "G")
  match encodeDLSafeRuleWithGuard inds guardExpr diffRule with
  | some axs => axs.length == 3
  | none => false

-- 11c. Cycle-breaking variable selection picks the high-degree hub variable over trailing `z`.
#guard
  let hubRule : SWRLRule := {
    body := [
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "hub")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "hub")) (.var (vIRI "z")),
      .differentIndividualsAtom (.var (vIRI "hub")) (.var (vIRI "y")),
      .differentIndividualsAtom (.var (vIRI "hub")) (.var (vIRI "z"))
    ],
    head := [.objectPropertyAtom (.named (ex "s")) (.var (vIRI "hub")) (.var (vIRI "y"))]
  }
  pickGroundVar hubRule [vIRI "y", vIRI "hub", vIRI "z"] == some (vIRI "hub")

-- 11d. Grounding budget guard fails cleanly with `none` instead of hanging on blowup.
#guard
  let cliqueRule : SWRLRule := {
    body := [
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "x")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "y")) (.var (vIRI "z")),
      .objectPropertyAtom (.named (ex "r")) (.var (vIRI "z")) (.var (vIRI "x"))
    ],
    head := [
      .objectPropertyAtom (.named (ex "s")) (.var (vIRI "x")) (.var (vIRI "y")),
      .objectPropertyAtom (.named (ex "s")) (.var (vIRI "y")) (.var (vIRI "z"))
    ]
  }
  let inds := (List.range 20).map fun k => ex s!"u{k}"
  let guardExpr := ClassExpr.named (ex "G")
  (encodeDLSafeRuleWithGuard inds guardExpr cliqueRule (maxAxioms := 5)).isNone

end SabrinaTests.SWRL
