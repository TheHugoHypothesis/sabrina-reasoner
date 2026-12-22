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

theorem elABoxAuxIRI_startsWith (iri : IRI) :
    (elABoxAuxIRI iri).startsWith elABoxAuxPrefix = true := by
  simp [elABoxAuxIRI]

theorem elABoxAuxIRI_injective {a b : IRI} (h : elABoxAuxIRI a = elABoxAuxIRI b) : a = b :=
  (String.append_right_inj elABoxAuxPrefix).mp h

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

theorem indsNodup_iff_nodup {xs : List Individual} : indsNodup xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [indsNodup]
  | cons x xs ih =>
    simp only [indsNodup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih,
               List.elem_eq_mem, decide_eq_false_iff_not]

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

private theorem collectAuxClassesLoop_mem_iff (l : List Axiom) (seen : Std.HashSet IRI)
    (out : List IRI) (hinv : ∀ x, x ∈ out ↔ seen.contains x = true) (u : IRI) :
    u ∈ collectAuxClassesLoop l seen out ↔
      u ∈ out ∨ ∃ c iri, Axiom.classAssertion (.named c) (.named iri) ∈ l ∧ elABoxAuxIRI iri = u := by
  induction l generalizing seen out with
  | nil => simp [collectAuxClassesLoop]
  | cons ax rest ih =>
    cases ax with
    | classAssertion ce ind =>
      cases ce with
      | named c =>
        cases ind with
        | named iri =>
          simp only [collectAuxClassesLoop, List.mem_cons]
          split
          · rename_i hcont
            rw [ih seen out hinv]
            constructor
            · rintro (ho | ⟨c', iri', hm, he⟩)
              · exact .inl ho
              · exact .inr ⟨c', iri', .inr hm, he⟩
            · rintro (ho | ⟨c', iri', hm | hm, he⟩)
              · exact .inl ho
              · cases hm; exact .inl ((hinv u).mpr (he ▸ hcont))
              · exact .inr ⟨c', iri', hm, he⟩
          · have hinv' : ∀ x, x ∈ elABoxAuxIRI iri :: out ↔ (seen.insert (elABoxAuxIRI iri)).contains x = true := by
              intro x
              simp only [List.mem_cons, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hinv]
              exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
            rw [ih _ _ hinv']
            simp only [List.mem_cons]
            constructor
            · rintro ((rfl | ho) | ⟨c', iri', hm, he⟩)
              · exact .inr ⟨c, iri, .inl rfl, rfl⟩
              · exact .inl ho
              · exact .inr ⟨c', iri', .inr hm, he⟩
            · rintro (ho | ⟨c', iri', hm | hm, he⟩)
              · exact .inl (.inr ho)
              · cases hm; exact .inl (.inl he.symm)
              · exact .inr ⟨c', iri', hm, he⟩
        | anonymous _ _ =>
          simp only [collectAuxClassesLoop, List.mem_cons]
          rw [ih seen out hinv]
          simp
      | _ =>
        simp only [collectAuxClassesLoop, List.mem_cons]
        rw [ih seen out hinv]
        simp
    | _ =>
      simp only [collectAuxClassesLoop, List.mem_cons]
      rw [ih seen out hinv]
      simp

private theorem collectAuxClasses_mem_iff_aux (abox : Ontology) (u : IRI) :
    u ∈ collectAuxClasses abox ↔
      ∃ c iri, Axiom.classAssertion (.named c) (.named iri) ∈ abox ∧ elABoxAuxIRI iri = u := by
  simpa [collectAuxClasses] using collectAuxClassesLoop_mem_iff abox {} [] (by intro x; simp) u

/-- Strip auxiliary individual-probe classes from a `ClassHierarchy`. -/
def stripAuxFromHierarchy (namedClasses : List IRI) (auxClasses : List IRI)
    (h : ClassHierarchy) : ClassHierarchy :=
  let auxSet : Std.HashSet IRI := auxClasses.foldl (fun s u => s.insert u) {}
  let isKeep (c : IRI) : Bool := !auxSet.contains c
  { consistent := h.consistent
    classes := namedClasses
    unsatisfiable := h.unsatisfiable.filter isKeep
    subsumptions := h.subsumptions.filter fun (a, b) => isKeep a && isKeep b
    equivalences := h.equivalences.filterMap fun eqc =>
      let eqc' := eqc.filter isKeep
      if eqc'.isEmpty then none else some eqc'
    directParents := h.directParents.filterMap fun (c, ps) =>
      if isKeep c then some (c, ps.filter isKeep) else none }

private theorem foldl_insert_contains (xs : List IRI) (s : Std.HashSet IRI) (x : IRI) :
    (xs.foldl (fun acc u => acc.insert u) s).contains x = true ↔ s.contains x = true ∨ x ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | hs) | hr)
      · exact .inr (.inl rfl)
      · exact .inl hs
      · exact .inr (.inr hr)
    · rintro (hs | (rfl | hr))
      · exact .inl (.inr hs)
      · exact .inl (.inl rfl)
      · exact .inr hr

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
              subsumptions := []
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

private theorem assertedClasses_mem (abox : Ontology) (a c : IRI) :
    c ∈ (assertedClasses abox)[a]?.getD [] ↔
      Axiom.classAssertion (.named c) (.named a) ∈ abox := by
  unfold assertedClasses
  have key : ∀ (L : Ontology) (m : Std.HashMap IRI (List IRI)),
      c ∈ (L.foldl (fun m ax =>
        match ax with
        | .classAssertion (.named c) (.named a) =>
          m.alter a fun cur =>
            let cs := cur.getD []
            some (if cs.contains c then cs else c :: cs)
        | _ => m) m)[a]?.getD [] ↔
        c ∈ m[a]?.getD [] ∨ Axiom.classAssertion (.named c) (.named a) ∈ L := by
    intro L
    induction L with
    | nil => simp
    | cons ax L ih =>
      intro m
      rw [List.foldl_cons, ih, List.mem_cons, ← or_assoc]
      refine or_congr_left ?_
      split
      · rename_i c' a'
        rw [Std.HashMap.getElem?_alter]
        by_cases ha : a' = a
        · subst ha
          simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, Axiom.classAssertion.injEq,
            ClassExpr.named.injEq, and_true]
          split
          · rename_i hc
            constructor
            · exact .inl
            · rintro (h | rfl)
              · exact h
              · exact List.contains_iff_mem.mp hc
          · rw [List.mem_cons, or_comm]
        · simp [ha, Ne.symm ha]
      · rename_i hne
        constructor
        · exact .inl
        · rintro (h | h)
          · exact h
          · exact absurd h.symm (hne c a)
  rw [key]; simp

private theorem representatives_spec (byInd : List (IRI × List IRI)) :
    (∀ p ∈ representatives byInd, ∃ cs, (p.1, cs) ∈ byInd ∧ p.2 = cs.mergeSort) ∧
    (∀ p ∈ byInd, ∃ a, (a, p.2.mergeSort) ∈ representatives byInd) := by
  unfold representatives
  have key : ∀ (L : List (IRI × List IRI)) (acc : Std.HashSet (List IRI) × List (IRI × List IRI)),
      (∀ sig, acc.1.contains sig = true → ∃ a, (a, sig) ∈ acc.2) →
      let r := (L.foldl (fun (acc : Std.HashSet (List IRI) × List (IRI × List IRI)) (a, cs) =>
        let sig := cs.mergeSort
        if acc.1.contains sig then acc else (acc.1.insert sig, (a, sig) :: acc.2)) acc).2
      (∀ p ∈ acc.2, p ∈ r) ∧
      (∀ p ∈ r, p ∈ acc.2 ∨ ∃ cs, (p.1, cs) ∈ L ∧ p.2 = cs.mergeSort) ∧
      (∀ p ∈ L, ∃ a, (a, p.2.mergeSort) ∈ r) := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons x L ih =>
      obtain ⟨a, cs⟩ := x
      intro acc hinv
      simp only [List.foldl_cons]
      cases hs : acc.1.contains cs.mergeSort with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih acc hinv
        refine ⟨h1, fun p hp => (h2 p hp).imp id fun ⟨cs, h, e⟩ => ⟨cs, .tail _ h, e⟩, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨a', h⟩ := hinv _ hs; exact ⟨a', h1 _ h⟩
        · exact h3 p hp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih (acc.1.insert cs.mergeSort, (a, cs.mergeSort) :: acc.2)
          (fun sig h => by
            simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
            rcases h with rfl | h
            · exact ⟨a, .head _⟩
            · obtain ⟨a', h⟩ := hinv sig h; exact ⟨a', .tail _ h⟩)
        refine ⟨fun p hp => h1 p (.tail _ hp), fun p hp => ?_, fun p hp => ?_⟩
        · rcases h2 p hp with h | ⟨cs, h, e⟩
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inr ⟨cs, .head _, rfl⟩
            · exact .inl h
          · exact .inr ⟨cs, .tail _ h, e⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨a, h1 _ (.head _)⟩
          · exact h3 p hp
  obtain ⟨_, h2, h3⟩ := key byInd ({}, []) (fun _ h => by simp at h)
  exact ⟨fun p hp => (h2 p hp).resolve_left (by simp), h3⟩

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

private def disjointUnion {dm : DatatypeMap} (f : Option Individual → Interpretation dm)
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

private theorem disjointUnion_classHolds_named {dm : DatatypeMap}
    (f : Option Individual → Interpretation dm) (pick : ∀ a, (f (some a)).Object)
    (c : IRI) (k : Option Individual) (x : (f k).Object) :
    classHolds (disjointUnion f pick) ⟨k, x⟩ (.named c) ↔ classHolds (f k) x (.named c) :=
  Iff.rfl

private theorem disjointUnion_objHolds {dm : DatatypeMap}
    (f : Option Individual → Interpretation dm) (pick : ∀ a, (f (some a)).Object)
    {r : IRI} (hr : r ≠ topObjectProperty) (x y : (disjointUnion f pick).Object) :
    objectHolds (disjointUnion f pick) (.named r) x y ↔
      ∃ h : x.1 = y.1, objectHolds (f y.1) (.named r) (h ▸ x.2) y.2 := by
  simp [objectHolds, disjointUnion, hr]

private theorem disjointUnion_elAxiomHolds {dm : DatatypeMap}
    (f : Option Individual → Interpretation dm) (pick : ∀ a, (f (some a)).Object)
    (ea : ELAxiom) (hno : elAxiomUsesTopObj ea = false)
    (h : ∀ k, axiomHolds (f k) ea.toAxiom) :
    axiomHolds (disjointUnion f pick) ea.toAxiom := by
  cases ea with
  | sub1 a b =>
    simp only [ELAxiom.toAxiom, axiomHolds, classHolds] at h ⊢
    intro ⟨k, x⟩ hx
    exact h k x hx
  | sub2 a1 a2 b =>
    simp only [ELAxiom.toAxiom, axiomHolds, classHolds] at h ⊢
    intro ⟨k, x⟩ ⟨h1, h2⟩
    exact h k x ⟨h1, h2⟩
  | existR a r b =>
    have hr : r ≠ topObjectProperty := by simpa [elAxiomUsesTopObj] using hno
    simp only [ELAxiom.toAxiom, axiomHolds, classHolds] at h ⊢
    intro ⟨k, x⟩ hx
    obtain ⟨y, hry, hby⟩ := h k x hx
    exact ⟨⟨k, y⟩, (disjointUnion_objHolds f pick hr ⟨k, x⟩ ⟨k, y⟩).mpr ⟨rfl, hry⟩, hby⟩
  | existL r a b =>
    have hr : r ≠ topObjectProperty := by simpa [elAxiomUsesTopObj] using hno
    simp only [ELAxiom.toAxiom, axiomHolds, classHolds] at h ⊢
    intro ⟨k, x⟩ ⟨⟨k', y⟩, hxy, hay⟩
    obtain ⟨hk, hry⟩ := (disjointUnion_objHolds f pick hr ⟨k, x⟩ ⟨k', y⟩).mp hxy
    cases hk
    exact h k x ⟨y, hry, hay⟩
  | roleSub r s =>
    simp only [elAxiomUsesTopObj, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    simp only [ELAxiom.toAxiom, axiomHolds] at h ⊢
    intro ⟨k1, x⟩ ⟨k2, y⟩ hxy
    obtain ⟨hk, hry⟩ := (disjointUnion_objHolds f pick hno.1 ⟨k1, x⟩ ⟨k2, y⟩).mp hxy
    cases hk
    exact (disjointUnion_objHolds f pick hno.2 ⟨k1, x⟩ ⟨k1, y⟩).mpr ⟨rfl, h k1 x y hry⟩
  | roleChain r1 r2 s =>
    simp only [elAxiomUsesTopObj, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    simp only [ELAxiom.toAxiom, axiomHolds, rolePath] at h ⊢
    intro ⟨k1, x⟩ ⟨k3, z⟩ ⟨⟨k2, y⟩, h1, ⟨⟨k2', y'⟩, h2, hEq⟩⟩
    cases hEq
    obtain ⟨hk1, h1'⟩ := (disjointUnion_objHolds f pick hno.1.1 ⟨k1, x⟩ ⟨k2, y⟩).mp h1
    obtain ⟨hk2, h2'⟩ := (disjointUnion_objHolds f pick hno.1.2 ⟨k2, y⟩ ⟨k3, z⟩).mp h2
    cases hk1; cases hk2
    have hres := h k1 x z ⟨y, h1', ⟨z, h2', rfl⟩⟩
    exact (disjointUnion_objHolds f pick hno.2 ⟨k1, x⟩ ⟨k1, z⟩).mpr ⟨rfl, hres⟩
  | roleRefl r =>
    have hr : r ≠ topObjectProperty := by simpa [elAxiomUsesTopObj] using hno
    simp only [ELAxiom.toAxiom, axiomHolds] at h ⊢
    intro ⟨k, x⟩
    exact (disjointUnion_objHolds f pick hr ⟨k, x⟩ ⟨k, x⟩).mpr ⟨rfl, h k x⟩

private theorem disjointUnion_satisfies_elOntology {dm : DatatypeMap} {elAxs : List ELAxiom}
    (hno : ∀ ea ∈ elAxs, elAxiomUsesTopObj ea = false)
    (f : Option Individual → Interpretation dm) (pick : ∀ a, (f (some a)).Object)
    (h : ∀ k, satisfies (f k) (elOntology elAxs)) :
    satisfies (disjointUnion f pick) (elOntology elAxs) := by
  intro ax hax
  obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
  exact disjointUnion_elAxiomHolds f pick ea (hno ea hea) (fun k => h k _ (List.mem_map_of_mem hea))

/-! ### Auxiliary-Class Modification Lemmas -/

private def modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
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

private theorem objectHolds_modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
    (hT : thing.startsWith elABoxAuxPrefix = false)
    (hN : nothing.startsWith elABoxAuxPrefix = false)
    (auxVal : IRI → i.Object → Prop) (r : ObjectProperty)
    (x y : (modifyAuxClasses i hT hN auxVal).Object) :
    objectHolds (modifyAuxClasses i hT hN auxVal) r x y ↔ objectHolds i r x y := by
  cases r <;> rfl

private theorem dataHolds_modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
    (hT : thing.startsWith elABoxAuxPrefix = false)
    (hN : nothing.startsWith elABoxAuxPrefix = false)
    (auxVal : IRI → i.Object → Prop) (dr : DataRange)
    (v : (modifyAuxClasses i hT hN auxVal).Data) :
    dataHolds (modifyAuxClasses i hT hN auxVal) v dr ↔ dataHolds i v dr := by
  induction dr generalizing v with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement a ih => simp only [dataHolds, ih]
  | intersection a b iha ihb => simp only [dataHolds, iha, ihb]
  | union a b iha ihb => simp only [dataHolds, iha, ihb]

private theorem classHolds_modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
    (hT : thing.startsWith elABoxAuxPrefix = false)
    (hN : nothing.startsWith elABoxAuxPrefix = false)
    (auxVal : IRI → i.Object → Prop) {c : ClassExpr} (hno : classExprUsesAux c = false)
    (x : i.Object) :
    classHolds (modifyAuxClasses i hT hN auxVal) x c ↔ classHolds i x c := by
  induction c generalizing x with
  | named iri =>
    simp only [classExprUsesAux] at hno
    simp [classHolds, modifyAuxClasses, hno]
  | complement a ih =>
    simp only [classExprUsesAux] at hno
    simp only [classHolds, ih hno]
  | intersection a b iha ihb =>
    simp only [classExprUsesAux, Bool.or_eq_false_iff] at hno
    simp only [classHolds, iha hno.1, ihb hno.2]
  | union a b iha ihb =>
    simp only [classExprUsesAux, Bool.or_eq_false_iff] at hno
    simp only [classHolds, iha hno.1, ihb hno.2]
  | objectSome r a ih =>
    simp only [classExprUsesAux] at hno
    simp only [classHolds, objectHolds_modifyAuxClasses]
    exact exists_congr fun y => and_congr_right fun _ => ih hno y
  | objectAll r a ih =>
    simp only [classExprUsesAux] at hno
    simp only [classHolds, objectHolds_modifyAuxClasses]
    exact forall_congr' fun y => imp_congr_right fun _ => ih hno y
  | objectMin n r a ih =>
    simp only [classExprUsesAux] at hno
    have hEq : (fun y => objectHolds (modifyAuxClasses i hT hN auxVal) r x y ∧ classHolds (modifyAuxClasses i hT hN auxVal) y a) =
               (fun y => objectHolds i r x y ∧ classHolds i y a) := by
      funext y; exact propext (and_congr (objectHolds_modifyAuxClasses i hT hN auxVal r x y) (ih hno y))
    simp only [classHolds, hEq]; exact Iff.rfl
  | objectMax n r a ih =>
    simp only [classExprUsesAux] at hno
    have hEq : (fun y => objectHolds (modifyAuxClasses i hT hN auxVal) r x y ∧ classHolds (modifyAuxClasses i hT hN auxVal) y a) =
               (fun y => objectHolds i r x y ∧ classHolds i y a) := by
      funext y; exact propext (and_congr (objectHolds_modifyAuxClasses i hT hN auxVal r x y) (ih hno y))
    simp only [classHolds, hEq]; exact Iff.rfl
  | objectExact n r a ih =>
    simp only [classExprUsesAux] at hno
    have hEq : (fun y => objectHolds (modifyAuxClasses i hT hN auxVal) r x y ∧ classHolds (modifyAuxClasses i hT hN auxVal) y a) =
               (fun y => objectHolds i r x y ∧ classHolds i y a) := by
      funext y; exact propext (and_congr (objectHolds_modifyAuxClasses i hT hN auxVal r x y) (ih hno y))
    simp only [classHolds, hEq]; exact Iff.rfl
  | oneOf _ => rfl
  | objectValue r a => exact objectHolds_modifyAuxClasses i hT hN auxVal r x (i.individuals a)
  | objectSelf r => exact objectHolds_modifyAuxClasses i hT hN auxVal r x x
  | dataSome p dr =>
    simp only [classHolds]
    exact exists_congr fun v => and_congr_right fun _ => dataHolds_modifyAuxClasses i hT hN auxVal dr v
  | dataAll p dr =>
    simp only [classHolds]
    exact forall_congr' fun v => imp_congr_right fun _ => dataHolds_modifyAuxClasses i hT hN auxVal dr v
  | dataValue _ _ => rfl
  | dataMin n p dr | dataMax n p dr | dataExact n p dr =>
    have hEq : (fun y => (modifyAuxClasses i hT hN auxVal).dataProperties p x y ∧ dataHolds (modifyAuxClasses i hT hN auxVal) y dr) =
               (fun y => i.dataProperties p x y ∧ dataHolds i y dr) := by
      funext y; exact propext (and_congr_right fun _ => dataHolds_modifyAuxClasses i hT hN auxVal dr y)
    simp only [classHolds, hEq]; exact Iff.rfl

private theorem rolePath_modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
    (hT : thing.startsWith elABoxAuxPrefix = false)
    (hN : nothing.startsWith elABoxAuxPrefix = false)
    (auxVal : IRI → i.Object → Prop) (rs : List ObjectProperty)
    (x y : (modifyAuxClasses i hT hN auxVal).Object) :
    rolePath (modifyAuxClasses i hT hN auxVal) rs x y ↔ rolePath i rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [rolePath, objectHolds_modifyAuxClasses]
    exact exists_congr fun z => and_congr_right fun _ => ih z

private theorem axiomHolds_modifyAuxClasses {dm : DatatypeMap} (i : Interpretation dm)
    (hT : thing.startsWith elABoxAuxPrefix = false)
    (hN : nothing.startsWith elABoxAuxPrefix = false)
    (auxVal : IRI → i.Object → Prop) {ax : Axiom} (hno : axiomUsesAux ax = false) :
    axiomHolds (modifyAuxClasses i hT hN auxVal) ax ↔ axiomHolds i ax := by
  cases ax with
  | subClassOf a b =>
    simp only [axiomUsesAux, Bool.or_eq_false_iff] at hno
    simp only [axiomHolds]
    exact forall_congr' fun x => imp_congr (classHolds_modifyAuxClasses i hT hN auxVal hno.1 x)
      (classHolds_modifyAuxClasses i hT hN auxVal hno.2 x)
  | equivalentClasses cs =>
    simp only [axiomUsesAux, List.any_eq_false] at hno
    simp only [axiomHolds]
    exact forall_congr' fun c1 => imp_congr_right fun h1 =>
      forall_congr' fun c2 => imp_congr_right fun h2 =>
        forall_congr' fun x => iff_congr
          (classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno c1 h1)) x)
          (classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno c2 h2)) x)
  | disjointClasses cs =>
    simp only [axiomUsesAux, List.any_eq_false] at hno
    simp only [axiomHolds]
    rw [List.pairwise_iff_getElem, List.pairwise_iff_getElem]
    exact forall_congr' fun idx1 => forall_congr' fun idx2 =>
      forall_congr' fun h1 => forall_congr' fun h2 => forall_congr' fun _ =>
        forall_congr' fun x => not_congr (and_congr
          (classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno _ (List.getElem_mem h1))) x)
          (classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno _ (List.getElem_mem h2))) x))
  | disjointUnion h cs =>
    simp only [axiomUsesAux, Bool.or_eq_false_iff, List.any_eq_false] at hno
    have hh : ∀ x, (modifyAuxClasses i hT hN auxVal).classes h x ↔ i.classes h x :=
      fun x => by simp [modifyAuxClasses, hno.1]
    simp only [axiomHolds]
    refine and_congr (forall_congr' fun x => iff_congr (hh x) (exists_congr fun c => and_congr_right fun hc =>
      classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno.2 c hc)) x)) ?_
    rw [List.pairwise_iff_getElem, List.pairwise_iff_getElem]
    exact forall_congr' fun idx1 => forall_congr' fun idx2 =>
      forall_congr' fun h1 => forall_congr' fun h2 => forall_congr' fun _ =>
        forall_congr' fun x => not_congr (and_congr
          (classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno.2 _ (List.getElem_mem h1))) x)
          (classHolds_modifyAuxClasses i hT hN auxVal (Bool.eq_false_iff.mpr (hno.2 _ (List.getElem_mem h2))) x))
  | objectPropertyDomain r c =>
    simp only [axiomUsesAux] at hno
    simp only [axiomHolds, objectHolds_modifyAuxClasses]
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      classHolds_modifyAuxClasses i hT hN auxVal hno x
  | objectPropertyRange r c =>
    simp only [axiomUsesAux] at hno
    simp only [axiomHolds, objectHolds_modifyAuxClasses]
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      classHolds_modifyAuxClasses i hT hN auxVal hno y
  | dataPropertyDomain p c =>
    simp only [axiomUsesAux] at hno
    simp only [axiomHolds]
    exact forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ =>
      classHolds_modifyAuxClasses i hT hN auxVal hno x
  | classAssertion c a =>
    simp only [axiomUsesAux] at hno
    simp only [axiomHolds]
    exact classHolds_modifyAuxClasses i hT hN auxVal hno _
  | hasKey c rs ds =>
    simp only [axiomUsesAux] at hno
    simp only [axiomHolds, objectHolds_modifyAuxClasses]
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (classHolds_modifyAuxClasses i hT hN auxVal hno x)
        (imp_congr (classHolds_modifyAuxClasses i hT hN auxVal hno y) Iff.rfl)
  | subObjectProperty _ _ | subObjectPropertyChain _ _ | equivalentObjectProperties _
  | disjointObjectProperties _ | inverseObjectProperties _ _ | functionalObjectProperty _
  | inverseFunctionalObjectProperty _ | reflexiveObjectProperty _ | irreflexiveObjectProperty _
  | symmetricObjectProperty _ | asymmetricObjectProperty _ | transitiveObjectProperty _
  | dataPropertyRange _ _ | datatypeDefinition _ _ | objectAssertion _ _ _
  | negativeObjectAssertion _ _ _ =>
    simp [axiomHolds, objectHolds_modifyAuxClasses, rolePath_modifyAuxClasses,
          dataHolds_modifyAuxClasses]; rfl
  | subDataProperty _ _ | equivalentDataProperties _ | disjointDataProperties _
  | functionalDataProperty _ | sameIndividuals _ | differentIndividuals _
  | dataAssertion _ _ _ | negativeDataAssertion _ _ _ => exact Iff.rfl

/-! ### Main Soundness & Completeness Theorem -/

/-- What checking `tbox ++ auxAxs` says about `o`, its TBox with a simple ABox. An auxiliary class
    stands for the individuals it `covers`: it is below every class asserted of them. -/
theorem simpleABox_exact {dm : DatatypeMap} {o tbox abox auxAxs : Ontology}
    {namedClasses auxClasses : List IRI} {elAxs : List ELAxiom}
    (hsp : splitSimpleABox o = (tbox, abox))
    (hnoAux : (o.any axiomUsesAux || namedClasses.any (·.startsWith elABoxAuxPrefix) ||
      thing.startsWith elABoxAuxPrefix || nothing.startsWith elABoxAuxPrefix) = false)
    (hAx : ∀ ax ∈ auxAxs, ∃ c iri, Axiom.classAssertion (.named c) (.named iri) ∈ abox ∧
      ax = .subClassOf (.named (elABoxAuxIRI iri)) (.named c))
    (hClass : ∀ u ∈ auxClasses, ∃ iri, elABoxAuxIRI iri = u)
    (hCover : ∀ c iri, Axiom.classAssertion (.named c) (.named iri) ∈ abox → ∃ u ∈ auxClasses,
      ∀ c', Axiom.classAssertion (.named c') (.named iri) ∈ abox →
        Axiom.subClassOf (.named u) (.named c') ∈ auxAxs)
    (hnorm : ELNormalForm dm (tbox ++ auxAxs) (namedClasses ++ auxClasses) elAxs)
    (hnoTopObj : elAxs.any elAxiomUsesTopObj = false) :
    (Satisfiable dm o → Satisfiable dm (elOntology elAxs) ∧ distinctOk abox = true ∧
      ∀ u ∈ auxClasses, ¬ Entails dm (elOntology elAxs) [.subClassOf (.named u) (.named nothing)]) ∧
    (Satisfiable dm (elOntology elAxs) → distinctOk abox = true →
      (∀ u ∈ auxClasses,
        ¬ Entails dm (elOntology elAxs) [.subClassOf (.named u) (.named nothing)]) →
      Satisfiable dm o ∧ ∀ {a b : IRI}, a ∈ namedClasses → (b ∈ namedClasses ∨ b = nothing) →
        (Entails dm (elOntology elAxs) [.subClassOf (.named a) (.named b)] ↔
          Entails dm o [.subClassOf (.named a) (.named b)])) := by
  have htbox_sub : ∀ ax ∈ tbox, ax ∈ o := by
    intro ax hax
    have : tbox = o.filter (fun ax => !isSimpleABoxAxiom ax && !isTopObjTautology ax) := congrArg Prod.fst hsp.symm
    rw [this] at hax; exact (List.mem_filter.mp hax).1
  have habox_sub : ∀ ax ∈ abox, ax ∈ o := by
    intro ax hax
    have : abox = o.filter isSimpleABoxAxiom := congrArg Prod.snd hsp.symm
    rw [this] at hax; exact (List.mem_filter.mp hax).1
  have ho_mem : ∀ ax ∈ o, ax ∈ tbox ∨ ax ∈ abox ∨ isTopObjTautology ax = true := by
    intro ax hax
    have ht : tbox = o.filter (fun ax => !isSimpleABoxAxiom ax && !isTopObjTautology ax) := congrArg Prod.fst hsp.symm
    have ha : abox = o.filter isSimpleABoxAxiom := congrArg Prod.snd hsp.symm
    rw [ht, ha]
    cases hs : isSimpleABoxAxiom ax
    · cases htaut : isTopObjTautology ax
      · exact .inl (List.mem_filter.mpr ⟨hax, by simp [hs, htaut]⟩)
      · exact .inr (.inr rfl)
    · exact .inr (.inl (List.mem_filter.mpr ⟨hax, hs⟩))
  simp only [Bool.or_eq_false_iff] at hnoAux
  have hT : thing.startsWith elABoxAuxPrefix = false := hnoAux.1.2
  have hN : nothing.startsWith elABoxAuxPrefix = false := hnoAux.2
  have hoNoAux' : ∀ ax ∈ o, axiomUsesAux ax = false := fun ax hax =>
    Bool.eq_false_iff.mpr (List.any_eq_false.mp hnoAux.1.1.1 ax hax)
  have hncNoAux' : ∀ c ∈ namedClasses, c.startsWith elABoxAuxPrefix = false := fun c hc =>
    Bool.eq_false_iff.mpr (List.any_eq_false.mp hnoAux.1.1.2 c hc)
  have hnoTopObj' : ∀ ea ∈ elAxs, elAxiomUsesTopObj ea = false := fun ea hea =>
    Bool.eq_false_iff.mpr (List.any_eq_false.mp hnoTopObj ea hea)
  -- Helper: any model of `o` yields a model of `tbox'` with `aux_a = {i.ind (.named a)}`.
  have hmodel_to_tbox' : ∀ (i : Interpretation dm), satisfies i o →
      let i' := modifyAuxClasses i hT hN (fun u x => ∃ iri, elABoxAuxIRI iri = u ∧ x = i.individuals (.named iri))
      satisfies i' (tbox ++ auxAxs) ∧
      ∀ iri, classHolds i' (i.individuals (.named iri)) (.named (elABoxAuxIRI iri)) := by
    intro i hsat
    refine ⟨fun ax hax => ?_, fun iri => ?_⟩
    · rcases List.mem_append.mp hax with ht | ha
      · exact (axiomHolds_modifyAuxClasses i hT hN _ (hoNoAux' ax (htbox_sub ax ht))).mpr (hsat ax (htbox_sub ax ht))
      · obtain ⟨c, iri, hax0, rfl⟩ := hAx ax ha
        intro x hx
        have hx' : ∃ iri', elABoxAuxIRI iri' = elABoxAuxIRI iri ∧ x = i.individuals (.named iri') := by
          simpa [classHolds, modifyAuxClasses, elABoxAuxIRI_startsWith] using hx
        obtain ⟨iri', hiriEq, rfl⟩ := hx'
        have := elABoxAuxIRI_injective hiriEq; subst this
        have hca := hsat _ (habox_sub _ hax0)
        have hcNo : classExprUsesAux (.named c) = false := hoNoAux' _ (habox_sub _ hax0)
        exact (classHolds_modifyAuxClasses i hT hN _ hcNo _).mpr hca
    · simp only [classHolds, modifyAuxClasses, elABoxAuxIRI_startsWith, ↓reduceIte]
      exact ⟨iri, rfl, rfl⟩
  -- Helper: any model of `tbox` extends to `tbox'` by setting all aux classes to False.
  have htbox_to_tbox' : ∀ (i : Interpretation dm), satisfies i tbox →
      satisfies (modifyAuxClasses i hT hN (fun _ _ => False)) (tbox ++ auxAxs) := by
    intro i hsat ax hax
    rcases List.mem_append.mp hax with ht | ha
    · exact (axiomHolds_modifyAuxClasses i hT hN _ (hoNoAux' ax (htbox_sub ax ht))).mpr (hsat ax ht)
    · obtain ⟨c, iri, _, rfl⟩ := hAx ax ha
      intro x hx
      simp [classHolds, modifyAuxClasses, elABoxAuxIRI_startsWith] at hx
  constructor
  · rintro ⟨i, assign, hsat⟩
    let i0 := i.withAnonymous assign
    have hsat0 : satisfies i0 o := hsat
    obtain ⟨hsat', hauxHolds⟩ := hmodel_to_tbox' i0 hsat0
    refine ⟨hnorm.sat.mpr ⟨_, satisfies_models hsat'⟩, ?_, fun u hu hent => ?_⟩
    · unfold distinctOk
      rw [List.all_eq_true]
      intro ax hax
      cases ax with
      | differentIndividuals inds =>
        rw [indsNodup_iff_nodup]
        have hdi := hsat0 _ (habox_sub _ hax)
        simp only [axiomHolds] at hdi
        rw [List.nodup_iff_pairwise_ne]
        exact hdi.imp (fun {a b} hne heq => hne (by rw [heq]))
      | _ => rfl
    · have hentT' := (hnorm.sub (List.mem_append_right _ hu) (.inr rfl)).mp hent
      obtain ⟨iri, rfl⟩ := hClass u hu
      obtain ⟨assign', hsatQ⟩ := hentT' (modifyAuxClasses i0 hT hN _) (satisfies_models hsat')
      have hbot := hsatQ _ (List.mem_singleton_self _) (i0.individuals (.named iri)) (hauxHolds iri)
      exact ((modifyAuxClasses i0 hT hN _).withAnonymous assign').nothingExt _ hbot
  · intro hsatEL0 hdiff hauxSat
    -- For every individual `ind`, build a model `f (some ind)` of `elOntology elAxs` + witness `pick ind`.
    have hcomp : ∀ ind : Individual, ∃ (im : Interpretation dm) (x : im.Object),
        satisfies im (elOntology elAxs) ∧
        ∀ c, Axiom.classAssertion (.named c) ind ∈ abox → classHolds im x (.named c) := by
      intro ind
      cases ind with
      | anonymous doc lid =>
        obtain ⟨i0, a0, hsat0⟩ := hsatEL0
        refine ⟨i0.withAnonymous a0, Classical.choice i0.objectNonempty, hsat0, ?_⟩
        intro c hc
        have hsimp : isSimpleABoxAxiom (.classAssertion (.named c) (.anonymous doc lid)) = true := by
          have : abox = o.filter isSimpleABoxAxiom := congrArg Prod.snd hsp.symm
          rw [this] at hc; exact (List.mem_filter.mp hc).2
        simp [isSimpleABoxAxiom] at hsimp
      | named iri =>
        by_cases hex : ∃ c, Axiom.classAssertion (.named c) (.named iri) ∈ abox
        · obtain ⟨c0, hc0⟩ := hex
          obtain ⟨u, huMem, huSub⟩ := hCover c0 iri hc0
          have hnotEnt := hauxSat u huMem
          have hexM : ∃ (im : Interpretation dm), satisfies im (elOntology elAxs) ∧
              ∃ x : im.Object, classHolds im x (.named u) :=
            Classical.byContradiction fun hno =>
              hnotEnt fun i ⟨assign, hsat⟩ => ⟨assign, fun ax hax => by
                simp only [List.mem_singleton] at hax; subst hax
                intro x hx
                exact False.elim (hno ⟨i.withAnonymous assign, hsat, x, hx⟩)⟩
          obtain ⟨im, himSat, x, hx⟩ := hexM
          exact ⟨im, x, himSat, fun c hc =>
            hnorm.bwd im himSat _ (List.mem_append_right _ (huSub c hc)) x hx⟩
        · obtain ⟨i0, a0, hsat0⟩ := hsatEL0
          refine ⟨i0.withAnonymous a0, Classical.choice i0.objectNonempty, hsat0, ?_⟩
          intro c hc; exact absurd ⟨c, hc⟩ hex
    let fInd : Individual → Interpretation dm := fun ind => (hcomp ind).choose
    let pick : ∀ ind : Individual, (fInd ind).Object := fun ind => (hcomp ind).choose_spec.choose
    have hfIndSat : ∀ ind, satisfies (fInd ind) (elOntology elAxs) := fun ind =>
      (hcomp ind).choose_spec.choose_spec.1
    have hfIndCA : ∀ ind c, Axiom.classAssertion (.named c) ind ∈ abox → classHolds (fInd ind) (pick ind) (.named c) :=
      fun ind => (hcomp ind).choose_spec.choose_spec.2
    have hglue : ∀ (i0 : Interpretation dm), satisfies i0 (elOntology elAxs) →
        satisfies (disjointUnion (fun | none => i0 | some ind => fInd ind) pick) o := by
      intro i0 hi0
      let f : Option Individual → Interpretation dm := fun | none => i0 | some ind => fInd ind
      have hduEL : satisfies (disjointUnion f pick) (elOntology elAxs) :=
        disjointUnion_satisfies_elOntology hnoTopObj' f pick fun | none => hi0 | some ind => hfIndSat ind
      have hduT' := hnorm.bwd _ hduEL
      intro ax hax
      rcases ho_mem ax hax with ht | ha | htaut
      · exact hduT' ax (List.mem_append_left _ ht)
      · have hsimp : isSimpleABoxAxiom ax = true := by
          have : abox = o.filter isSimpleABoxAxiom := congrArg Prod.snd hsp.symm
          rw [this] at ha; exact (List.mem_filter.mp ha).2
        cases ax with
        | classAssertion ce ind =>
          cases ce with
          | named c =>
            exact (disjointUnion_classHolds_named f pick c (some ind) (pick ind)).mpr (hfIndCA ind c ha)
          | _ => simp [isSimpleABoxAxiom] at hsimp
        | differentIndividuals inds =>
          have hnd : inds.Nodup := indsNodup_iff_nodup.mp (List.all_eq_true.mp hdiff _ ha)
          simp only [axiomHolds]
          exact (List.nodup_iff_pairwise_ne.mp hnd).imp fun {a b} hne heq =>
            hne (Option.some.inj (congrArg Sigma.fst heq))
        | _ => simp [isSimpleABoxAxiom] at hsimp
      · cases ax with
        | subObjectProperty r s =>
          cases s with
          | named sn =>
            simp only [isTopObjTautology, beq_iff_eq] at htaut; subst htaut
            intro x y _; exact (disjointUnion f pick).topObjectExt x y
          | inverse _ => simp [isTopObjTautology] at htaut
        | _ => simp [isTopObjTautology] at htaut
    have hent_iff : ∀ {a b : IRI}, a ∈ namedClasses → (b ∈ namedClasses ∨ b = nothing) →
        (Entails dm (elOntology elAxs) [.subClassOf (.named a) (.named b)] ↔
         Entails dm o [.subClassOf (.named a) (.named b)]) := by
      intro a b ha hb
      rw [hnorm.sub (List.mem_append_left _ ha) (hb.imp (List.mem_append_left _) id)]
      constructor
      · intro hent i ⟨assign, hsat⟩
        refine ⟨assign, fun ax hax => ?_⟩
        simp only [List.mem_singleton] at hax; subst hax
        let i0 := i.withAnonymous assign
        have hsatT : satisfies i0 tbox := fun ax' hax' => hsat ax' (htbox_sub ax' hax')
        have hsatT' := htbox_to_tbox' i0 hsatT
        obtain ⟨assign', hsubQ⟩ := hent (modifyAuxClasses i0 hT hN (fun _ _ => False)) (satisfies_models hsatT')
        have hsub' := hsubQ _ (List.mem_singleton_self _)
        intro x hx
        have haNo : classExprUsesAux (.named a) = false := hncNoAux' a ha
        have hbNo : classExprUsesAux (.named b) = false := by
          rcases hb with hb | rfl
          · exact hncNoAux' b hb
          · exact hN
        have hx' : classHolds ((modifyAuxClasses i0 hT hN (fun _ _ => False)).withAnonymous assign') x (.named a) := by
          simpa [classHolds, Interpretation.withAnonymous] using (classHolds_modifyAuxClasses i0 hT hN _ haNo x).mpr hx
        have hbx' : classHolds (modifyAuxClasses i0 hT hN (fun _ _ => False)) x (.named b) := by
          simpa [classHolds, Interpretation.withAnonymous] using hsub' x hx'
        exact (classHolds_modifyAuxClasses i0 hT hN _ hbNo x).mp hbx'
      · intro hent
        rw [← hnorm.sub (List.mem_append_left _ ha) (hb.imp (List.mem_append_left _) id)]
        intro i ⟨assign, hsat⟩
        refine ⟨assign, fun ax hax => ?_⟩
        simp only [List.mem_singleton] at hax; subst hax
        let i0 := i.withAnonymous assign
        let f : Option Individual → Interpretation dm := fun | none => i0 | some ind => fInd ind
        have hsatO := hglue i0 hsat
        obtain ⟨assign', hsubQ⟩ := hent (disjointUnion f pick) (satisfies_models hsatO)
        intro x hx
        have hbx := hsubQ _ (List.mem_singleton_self _) ⟨none, x⟩
          ((disjointUnion_classHolds_named f pick a none x).mpr hx)
        exact (disjointUnion_classHolds_named f pick b none x).mp hbx
    obtain ⟨i0, a0, hsat0⟩ := hsatEL0
    exact ⟨⟨disjointUnion (fun | none => i0.withAnonymous a0 | some ind => fInd ind) pick,
      satisfies_models (hglue (i0.withAnonymous a0) hsat0)⟩, hent_iff⟩

/-- `classifyELWithSimpleABox` is sound and complete under any datatype map `dm`. -/
theorem classifyELWithSimpleABox_sound_complete {dm : DatatypeMap} {o : Ontology}
    {namedClasses : List IRI} {numWorkers : Nat} {hier : ClassHierarchy}
    (hcls : classifyELWithSimpleABox o namedClasses numWorkers = some hier) :
    HierarchyCorrect dm o namedClasses hier := by
  unfold classifyELWithSimpleABox at hcls
  simp only [Observability.timed_eq] at hcls
  generalize hsp : splitSimpleABox o = p at hcls
  rcases p with ⟨tbox, abox⟩
  dsimp only at hcls
  split at hcls; · cases hcls
  split at hcls; · cases hcls
  rename_i _ hnoAux
  have hnoAux := Bool.eq_false_iff.mpr hnoAux
  have hncNoAux' : ∀ c ∈ namedClasses, c.startsWith elABoxAuxPrefix = false := by
    intro c hc
    simp only [Bool.or_eq_false_iff] at hnoAux
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hnoAux.1.1.2 c hc)
  split at hcls; · cases hcls
  rename_i elAxs hnorm
  split at hcls; · cases hcls
  rename_i hnoTopObj
  split at hcls; · cases hcls
  rename_i h hpar
  obtain ⟨hparInc, hparCon⟩ := ParallelEL.classifyParallelELToHierarchy_sound_complete (dm := dm) hpar
  have hauxMem : ∀ c iri, Axiom.classAssertion (.named c) (.named iri) ∈ abox →
      Axiom.subClassOf (.named (elABoxAuxIRI iri)) (.named c) ∈ aboxAuxAxioms abox := fun c iri hc =>
    List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  obtain ⟨hfwd, hbwd⟩ := simpleABox_exact (dm := dm) hsp hnoAux
    (fun ax hax => by
      unfold aboxAuxAxioms at hax
      obtain ⟨ax0, h0, hfm⟩ := List.mem_filterMap.mp hax
      split at hfm
      · cases hfm; exact ⟨_, _, h0, rfl⟩
      · cases hfm)
    (fun u hu => let ⟨_, iri, _, h⟩ := (collectAuxClasses_mem_iff_aux abox u).mp hu; ⟨iri, h⟩)
    (fun c iri hc => ⟨_, (collectAuxClasses_mem_iff_aux abox _).mpr ⟨c, iri, hc, rfl⟩,
      fun c' hc' => hauxMem c' iri hc'⟩)
    (normalizeEL_normalForm hnorm) (Bool.eq_false_iff.mpr hnoTopObj)
  have hunsatSet : ∀ u, (h.unsatisfiable.foldl (fun (s : Std.HashSet IRI) c => s.insert c)
      {}).contains u = true ↔ u ∈ h.unsatisfiable := fun u => by
    rw [foldl_insert_contains]; simp
  split at hcls
  · -- Inconsistent branch
    rename_i hfail
    cases hcls
    refine ⟨fun _ hsat => ?_, fun hc => by cases hc⟩
    obtain ⟨hs, hd, ha⟩ := hfwd hsat
    have hcon : h.consistent = true := by
      cases hc : h.consistent
      · exact absurd hs (hparInc hc)
      · rfl
    have hauxSat : (collectAuxClasses abox).all (fun u => !(h.unsatisfiable.foldl
        (fun (s : Std.HashSet IRI) c => s.insert c) {}).contains u) = true := by
      rw [List.all_eq_true]
      intro u hu
      rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, hunsatSet]
      exact fun hm => ha u hu (((hparCon hcon).2.1 u).mp hm).2
    simp [hcon, hd, hauxSat] at hfail
  · -- Consistent branch
    rename_i hok
    cases hcls
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
    obtain ⟨⟨hcon, hdiff⟩, hauxSat⟩ := hok
    obtain ⟨hsatEL0, hun, hsub⟩ := hparCon hcon
    obtain ⟨hsatO, hent_iff⟩ := hbwd hsatEL0 hdiff fun u hu hent => by
      have h1 := List.all_eq_true.mp hauxSat u hu
      rw [(hunsatSet u).mpr ((hun u).mpr ⟨List.mem_append_right _ hu, hent⟩)] at h1
      cases h1
    have hauxNotNC : ∀ c ∈ namedClasses, c ∉ collectAuxClasses abox := by
      intro c hc haux
      obtain ⟨_, iri, _, rfl⟩ := (collectAuxClasses_mem_iff_aux abox c).mp haux
      have h1 := hncNoAux' _ hc
      have h2 := elABoxAuxIRI_startsWith iri
      rw [h2] at h1; cases h1
    refine ⟨fun hf => by simp [stripAuxFromHierarchy, hcon] at hf, fun _ => ?_⟩
    refine ⟨?_, fun c => ?_, fun a b => ?_⟩
    · exact hsatO
    · have hkeep : ∀ x, (!((collectAuxClasses abox).foldl (fun (s : Std.HashSet IRI) u => s.insert u) {}).contains x) = true ↔ x ∉ collectAuxClasses abox := by
        intro x
        have h1 := foldl_insert_contains (collectAuxClasses abox) {} x
        simp at h1
        rw [Bool.not_eq_true', Bool.eq_false_iff]; exact not_congr h1
      simp only [stripAuxFromHierarchy, List.mem_filter, hkeep]
      rw [hun c]
      constructor
      · rintro ⟨⟨hcAll, hent⟩, hnotAux⟩
        have hcNC : c ∈ namedClasses := (List.mem_append.mp hcAll).resolve_right hnotAux
        exact ⟨hcNC, (hent_iff hcNC (.inr rfl)).mp hent⟩
      · rintro ⟨hcNC, hent⟩
        exact ⟨⟨List.mem_append_left _ hcNC, (hent_iff hcNC (.inr rfl)).mpr hent⟩, hauxNotNC c hcNC⟩
    · have hkeep : ∀ x, (!((collectAuxClasses abox).foldl (fun (s : Std.HashSet IRI) u => s.insert u) {}).contains x) = true ↔ x ∉ collectAuxClasses abox := by
        intro x
        have h1 := foldl_insert_contains (collectAuxClasses abox) {} x
        simp at h1
        rw [Bool.not_eq_true', Bool.eq_false_iff]; exact not_congr h1
      simp only [stripAuxFromHierarchy, List.mem_filter, Bool.and_eq_true, hkeep]
      rw [hsub a b]
      constructor
      · rintro ⟨⟨haAll, hbAll, hent⟩, haNotAux, hbNotAux⟩
        have haNC : a ∈ namedClasses := (List.mem_append.mp haAll).resolve_right haNotAux
        have hbNC : b ∈ namedClasses := (List.mem_append.mp hbAll).resolve_right hbNotAux
        exact ⟨haNC, hbNC, (hent_iff haNC (.inl hbNC)).mp hent⟩
      · rintro ⟨haNC, hbNC, hent⟩
        exact ⟨⟨List.mem_append_left _ haNC, List.mem_append_left _ hbNC,
                (hent_iff haNC (.inl hbNC)).mpr hent⟩, hauxNotNC a haNC, hauxNotNC b hbNC⟩

/-- **`classifyCompactELWithSimpleABox` is sound and complete** under any datatype map. -/
theorem classifyCompactELWithSimpleABox_correct {dm : DatatypeMap} {o : Ontology}
    {namedClasses : List IRI} {numWorkers : Nat} {h' : ParallelEL.CompactELHierarchy}
    (hcls : classifyCompactELWithSimpleABox o namedClasses numWorkers = some h') :
    ParallelEL.CompactCorrect dm o namedClasses h' := by
  unfold classifyCompactELWithSimpleABox at hcls
  simp only [Observability.timed_eq] at hcls
  generalize hsp : splitSimpleABox o = p at hcls
  rcases p with ⟨tbox, abox⟩
  dsimp only at hcls
  split at hcls; · cases hcls
  split at hcls; · cases hcls
  rename_i _ hnoAux
  split at hcls; · cases hcls
  rename_i elAxs hnorm
  split at hcls; · cases hcls
  rename_i hnoTopObj
  split at hcls; · cases hcls
  rename_i t cert h hcore
  obtain ⟨hcorr, hcons⟩ := ParallelEL.classifyParallelELCore_correct (dm := dm) hcore
  obtain ⟨hrep, hall⟩ := representatives_spec (assertedClasses abox).toList
  have hmem : ∀ a cs, (a, cs) ∈ (assertedClasses abox).toList →
      ∀ c, c ∈ cs ↔ Axiom.classAssertion (.named c) (.named a) ∈ abox := by
    intro a cs hm c
    rw [← assertedClasses_mem, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hm]; rfl
  obtain ⟨hfwd, hbwd⟩ := simpleABox_exact (dm := dm) hsp (Bool.eq_false_iff.mpr hnoAux)
    (fun ax hax => by
      obtain ⟨⟨a, cs⟩, hp, hax⟩ := List.mem_flatMap.mp hax
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hax
      obtain ⟨cs', hcs, rfl⟩ := hrep _ hp
      exact ⟨c, a, (hmem _ _ hcs c).mp (List.mem_mergeSort.mp hc), rfl⟩)
    (fun u hu => let ⟨p, _, h⟩ := List.mem_map.mp hu; ⟨p.1, h⟩)
    (fun c iri hc => by
      have hc' := (assertedClasses_mem abox iri c).mpr hc
      cases hg : (assertedClasses abox)[iri]? with
      | none => rw [hg] at hc'; cases hc'
      | some cs =>
        have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hg
        obtain ⟨a, ha⟩ := hall _ hm
        exact ⟨_, List.mem_map.mpr ⟨_, ha, rfl⟩, fun c' hc' => List.mem_flatMap.mpr ⟨_, ha,
          List.mem_map.mpr ⟨c', List.mem_mergeSort.mpr ((hmem _ _ hm c').mpr hc'), rfl⟩⟩⟩)
    (normalizeEL_normalForm hnorm) (Bool.eq_false_iff.mpr hnoTopObj)
  split at hcls
  · rename_i hbad
    cases hcls
    refine .inconsistent fun hsat => ?_
    obtain ⟨hs, hd, _⟩ := hfwd hsat
    simp only [hd, Bool.not_true, Bool.or_false, Bool.not_eq_true'] at hbad
    exact (hcorr.2.1 hbad).1 hs
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
    obtain ⟨hx, _⟩ := hcons hok.1
    split at hcls; · cases hcls
    rename_i hids
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, beq_iff_eq] at hids
    split at hcls
    · rename_i hbad
      cases hcls
      refine .inconsistent fun hsat => ?_
      obtain ⟨u, hu, hb⟩ := List.any_eq_true.mp hbad
      exact (hfwd hsat).2.2 u hu ((hx.unsat (hids u hu)).mp hb)
    · rename_i hgood
      cases hcls
      obtain ⟨hsatO, hiff⟩ := hbwd hx.sat hok.2 fun u hu he =>
        hgood (List.any_eq_true.mpr ⟨u, hu, (hx.unsat (hids u hu)).mpr he⟩)
      exact hcorr.transfer ⟨fun _ => hsatO, fun _ => hx.sat⟩ fun a ha b hb => hiff ha hb

end Sabrina.OWL2.ELABox
