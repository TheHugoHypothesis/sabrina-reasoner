import Sabrina.Strategy.Pipeline.EL
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Observability.Trace

/-!
# Certified EL++ Classification with Simple ABox Separation

When an ontology `o` consists of an EL++ TBox plus simple ABox axioms
(`ClassAssertion(C, a)` for named classes `C` and named individuals `a`, and
`DifferentIndividuals(a₁, …, aₖ)`), we encode each individual's asserted classes
via a fresh auxiliary class `aux_a ⊑ C` and classify the resulting pure EL++ TBox
in a single `ParallelEL` pass:
- If `tbox'` is inconsistent, any `aux_a` is unsatisfiable, or any `DifferentIndividuals`
  repeats an individual, then `o` is inconsistent.
- Otherwise, disjoint union of EL++ models witnesses that `o` is consistent and has the
  exact same TBox hierarchy on `namedClasses` as `tbox'`.

This allows SNOMED-scale EL++ ontologies with a few ABox assertions (e.g. `ore_ont_3377`
with 398,691 classes, 113 `ClassAssertion`s, and 2 `DifferentIndividuals`) to run on
`ParallelEL` instead of falling back to global saturation.
-/

namespace Sabrina.OWL2.ELABox

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification

def elABoxAuxPrefix : String := "urn:sabrina:el-abox#"

def elABoxAuxIRI (iri : IRI) : IRI :=
  elABoxAuxPrefix ++ iri

/-- Whether a class expression mentions any IRI with `elABoxAuxPrefix`. -/
def classExprUsesAux : ClassExpr → Bool
  | .named c => c.startsWith elABoxAuxPrefix
  | .complement c => classExprUsesAux c
  | .intersection a b | .union a b => classExprUsesAux a || classExprUsesAux b
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    classExprUsesAux c
  | _ => false

/-- Whether an axiom mentions any class IRI with `elABoxAuxPrefix`. -/
def axiomUsesAux : Axiom → Bool
  | .subClassOf a b => classExprUsesAux a || classExprUsesAux b
  | .equivalentClasses cs | .disjointClasses cs => cs.any classExprUsesAux
  | .disjointUnion h cs => h.startsWith elABoxAuxPrefix || cs.any classExprUsesAux
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .classAssertion c _ => classExprUsesAux c
  | .hasKey c _ _ => classExprUsesAux c
  | _ => false

/-- Whether an `ELAxiom` mentions `owl:topObjectProperty`. -/
def elAxiomUsesTopObj : ELAxiom → Bool
  | .existR _ r _ | .existL r _ _ | .roleRefl r => r == topObjectProperty
  | .roleSub r s => r == topObjectProperty || s == topObjectProperty
  | .roleChain r1 r2 s => r1 == topObjectProperty || r2 == topObjectProperty || s == topObjectProperty
  | _ => false

/-- Whether an axiom is a simple ABox axiom handled by EL++ ABox separation. -/
def isSimpleABoxAxiom : Axiom → Bool
  | .classAssertion (.named _) (.named _) => true
  | .differentIndividuals _ => true
  | _ => false

/-- Whether a list of individuals has no duplicates (decidable via `BEq`). -/
def indsNodup : List Individual → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && indsNodup xs

/-- Auxiliary TBox axioms encoding `ClassAssertion(C, a)` as `aux_a ⊑ C`. -/
def aboxAuxAxioms (abox : Ontology) : Ontology :=
  abox.filterMap fun ax =>
    match ax with
    | .classAssertion (.named c) (.named iri) =>
      some (.subClassOf (.named (elABoxAuxIRI iri)) (.named c))
    | _ => none

/-- Distinct auxiliary class IRIs introduced for named individuals in `abox`. -/
def collectAuxClassesLoop (l : List Axiom) (seen : Std.HashSet IRI) (out : List IRI) : List IRI :=
  match l with
  | [] => out.reverse
  | ax :: rest =>
    match ax with
    | .classAssertion (.named _) (.named iri) =>
      let u := elABoxAuxIRI iri
      if seen.contains u then collectAuxClassesLoop rest seen out
      else collectAuxClassesLoop rest (seen.insert u) (u :: out)
    | _ => collectAuxClassesLoop rest seen out

def collectAuxClasses (abox : Ontology) : List IRI :=
  collectAuxClassesLoop abox {} []

/-- Strip auxiliary individual-probe classes from a `ClassHierarchy`. -/
def stripAuxFromHierarchy (namedClasses : List IRI) (auxClasses : List IRI)
    (h : ClassHierarchy) : ClassHierarchy :=
  let auxSet : Std.HashSet IRI := auxClasses.foldl (fun s u => s.insert u) {}
  let isKeep (c : IRI) : Bool := !auxSet.contains c
  { consistent := h.consistent
    classes := namedClasses
    unsatisfiable := h.unsatisfiable.filter isKeep
    pairs := h.subsumptions.filter fun (a, b) => isKeep a && isKeep b
    bots := [] }

/-- Whether an axiom is a tautological `SubObjectPropertyOf(r, owl:topObjectProperty)`. -/
def isTopObjTautology : Axiom → Bool
  | .subObjectProperty _ (.named s) => s == topObjectProperty
  | _ => false

/-- Partition `o` into `(tbox, abox)` where `abox` holds all simple `ClassAssertion`/`DifferentIndividuals`,
    dropping tautological `SubObjectPropertyOf(_, owl:topObjectProperty)`. -/
def splitSimpleABox (o : Ontology) : Ontology × Ontology :=
  (o.filter fun ax => !isSimpleABoxAxiom ax && !isTopObjTautology ax, o.filter isSimpleABoxAxiom)

/-- No `DifferentIndividuals` axiom lists an individual twice. -/
def distinctOk (abox : Ontology) : Bool :=
  abox.all fun ax =>
    match ax with
    | .differentIndividuals inds => indsNodup inds
    | _ => true

/-- Classify an EL++ TBox + simple ABox (`ClassAssertion`, `DifferentIndividuals`) in a single
    `ParallelEL` pass. Returns `none` if the TBox is not EL++, uses `topObjectProperty`, or prefixes collide. -/
def classifyELWithSimpleABox (o : Ontology) (namedClasses : List IRI) (numWorkers : Nat := 8) :
    Option ClassHierarchy :=
  let (tbox, abox) := splitSimpleABox o
  if abox.isEmpty then none
  else if o.any axiomUsesAux || namedClasses.any (·.startsWith elABoxAuxPrefix) ||
          thing.startsWith elABoxAuxPrefix || nothing.startsWith elABoxAuxPrefix then none
  else
    let auxClasses := collectAuxClasses abox
    let tbox' := tbox ++ aboxAuxAxioms abox
    let allClasses := namedClasses ++ auxClasses
    match normalizeEL tbox' allClasses with
    | none => none
    | some elAxs =>
      if elAxs.any elAxiomUsesTopObj then none
      else
        match Observability.timed "pipeline.parallel_el_abox"
            (fun _ => ParallelEL.classifyParallelELToHierarchy elAxs allClasses numWorkers)
            (fun r => [("answered", .bool r.isSome)]) with
        | none => none
        | some h =>
          let diffOk := distinctOk abox
          let unsatSet : Std.HashSet IRI := h.unsatisfiable.foldl (fun s c => s.insert c) {}
          let auxSat := auxClasses.all fun u => !unsatSet.contains u
          if !h.consistent || !diffOk || !auxSat then
            some {
              consistent := false
              classes := namedClasses
              unsatisfiable := namedClasses
              pairs := []
              equivalences := []
              directParents := []
            }
          else
            some (stripAuxFromHierarchy namedClasses auxClasses h)

/-- The classes asserted of each named individual, without duplicates. -/
def assertedClasses (abox : Ontology) : Std.HashMap IRI (List IRI) :=
  abox.foldl (fun m ax =>
    match ax with
    | .classAssertion (.named c) (.named a) =>
      m.alter a fun cur =>
        let cs := cur.getD []
        some (if cs.contains c then cs else c :: cs)
    | _ => m) {}

/-- One individual for each set of asserted classes, with that set, so that hundreds of thousands
    of individuals sharing a handful of asserted types only add one auxiliary class per set. -/
def representatives (byInd : List (IRI × List IRI)) : List (IRI × List IRI) :=
  (byInd.foldl (fun (acc : Std.HashSet (List IRI) × List (IRI × List IRI)) (a, cs) =>
    let sig := cs.mergeSort
    if acc.1.contains sig then acc else (acc.1.insert sig, (a, sig) :: acc.2)) ({}, [])).2

/-- Compact parallel $\mathcal{EL}^{++}$ classifier for EL++ TBoxes with a simple ABox
    (`ClassAssertion` + `DifferentIndividuals`), returning `CompactELHierarchy` without
    materializing flat `List (IRI × IRI)` subsumption pairs. -/
def classifyCompactELWithSimpleABox (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat := 8) : Option ParallelEL.CompactELHierarchy :=
  let (tbox, abox) := splitSimpleABox o
  if abox.isEmpty then none
  else if o.any axiomUsesAux || namedClasses.any (·.startsWith elABoxAuxPrefix) ||
          thing.startsWith elABoxAuxPrefix || nothing.startsWith elABoxAuxPrefix then none
  else
    let reps := representatives (assertedClasses abox).toList
    let auxClasses := reps.map fun (a, _) => elABoxAuxIRI a
    let auxAxs := reps.flatMap fun (a, cs) =>
      cs.map fun c => Axiom.subClassOf (.named (elABoxAuxIRI a)) (.named c)
    match normalizeEL (tbox ++ auxAxs) (namedClasses ++ auxClasses) with
    | none => none
    | some elAxs =>
      if elAxs.any elAxiomUsesTopObj then none
      else
        match Observability.timed "pipeline.compact_el_abox"
            (fun _ => ParallelEL.classifyParallelELCore elAxs namedClasses numWorkers)
            (fun r => [("answered", .bool r.isSome)]) with
        | none => none
        | some (t, cert, h) =>
          let idOf (u : IRI) : Nat := t.classId[u]?.getD 0
          if !h.consistent || !distinctOk abox then
            some (.inconsistent namedClasses.toArray h.classIds)
          else if !auxClasses.all fun u => t.classes[idOf u]? == some u then none
          else if auxClasses.any fun u => cert.hasSub (idOf u) 1 then
            some (.inconsistent namedClasses.toArray h.classIds)
          else some h

/-! ### Disjoint-Union Model Construction for EL++ -/

def disjointUnion {dm : DatatypeMap} (f : Option Individual → Interpretation dm)
    (pick : ∀ a : Individual, (f (some a)).Object) : Interpretation dm where
  Object := Σ k : Option Individual, (f k).Object
  objectNonempty := ⟨⟨none, Classical.choice (f none).objectNonempty⟩⟩
  Data := (f none).Data
  dataNonempty := (f none).dataNonempty
  embedValue := (f none).embedValue
  embedValue_injective := (f none).embedValue_injective
  classes c x := (f x.1).classes c x.2
  objectProperties r x y :=
    if r = topObjectProperty then True
    else ∃ h : x.1 = y.1, (f y.1).objectProperties r (h ▸ x.2) y.2
  dataProperties p _ _ := p = topDataProperty
  individuals ind := ⟨some ind, pick ind⟩
  datatypes := (f none).datatypes
  literalValue := (f none).literalValue
  lexicalAgreement := (f none).lexicalAgreement
  named _ := True
  namedIndividual _ := trivial
  thingExt x := (f x.1).thingExt x.2
  nothingExt x := (f x.1).nothingExt x.2
  topObjectExt _ _ := by simp
  bottomObjectExt := by
    intro ⟨k1, x1⟩ ⟨k2, x2⟩
    have hne : bottomObjectProperty ≠ topObjectProperty := by decide
    simp only [hne, ↓reduceIte]
    rintro ⟨hk, h⟩
    cases hk
    exact (f k1).bottomObjectExt x1 x2 h
  topDataExt _ _ := rfl
  bottomDataExt _ _ := by decide
  literalDatatypeExt := (f none).literalDatatypeExt
  datatypeAgreement := (f none).datatypeAgreement

/-! ### Auxiliary-Class Modification Lemmas -/

def modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
    (hT : thing.startsWith elABoxAuxPrefix = false)
    (hN : nothing.startsWith elABoxAuxPrefix = false)
    (auxVal : IRI → i.Object → Prop) : Interpretation dm where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes c x := if c.startsWith elABoxAuxPrefix then auxVal c x else i.classes c x
  objectProperties := i.objectProperties
  dataProperties := i.dataProperties
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt x := by simp [hT, i.thingExt]
  nothingExt x := by simp [hN, i.nothingExt]
  topObjectExt := i.topObjectExt
  bottomObjectExt := i.bottomObjectExt
  topDataExt := i.topDataExt
  bottomDataExt := i.bottomDataExt
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

end Sabrina.OWL2.ELABox
