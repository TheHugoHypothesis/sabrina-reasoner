import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Procedures.Validation.StrictOWL2DL
import Proofs.Procedures.Classification.FastConsistencyComplete
import Proofs.Procedures.Validation.SpecDL
import Proofs.Strategy.Pipeline.FastRuntimeSound
import Proofs.Logics.Parallel

/-! # Runtime classification and consistency always answer on strict OWL 2 DL

`classifyOntologyFastRuntime_correct` and `consistencyFastRuntime_correct` establish that
whenever the fast runtime pipeline returns `some`, the answer is exact under `realDatatypeMap`.
This module proves the complementary totality result: on every rule-free ontology satisfying
`StrictOWL2DLOntology`, both `classifyOntologyFastRuntime` and `consistencyFastRuntime` always
return `some`, for every strategy, worker count, and output signature.

The functions are total, so `isSome = true` is the right completeness statement. It says nothing
about running time or memory consumption. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.StrictOWL2DL
open Sabrina.OWL2.RoleHierarchy.Unified
open Sabrina.OWL2.SROIQD.Termination.ExactQuery (existsWitnessAxiom)
open Sabrina.Parallel (mapIndependent_eq)

/-! ### 1. Exact tableau fallback totality -/

theorem checkCands_isSome {modA : Ontology} {a : IRI}
    {toldSups : Std.HashMap IRI (Std.HashSet IRI)}
    (hsub : ∀ b,
      (fastConsistencyCheck
        (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) :: modA)).isSome =
        true) :
    ∀ (ent : Std.HashSet IRI) (bs : List IRI), (checkCands modA a toldSups ent bs).isSome = true
  | _, [] => rfl
  | ent, b :: bs => by
    unfold checkCands
    split
    · exact checkCands_isSome hsub ent bs
    · rw [Observability.timed_eq]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hsub b)
      simp only [decidesSubsumption, hr, Option.map_some, Option.bind_some]
      exact checkCands_isSome hsub _ bs

theorem fallbackRow_isSome_of_admitted {o : Ontology} (h : Admitted o)
    (idx : LocalityIndex) (namedClassSet : Std.HashSet IRI)
    (toldSups : Std.HashMap IRI (Std.HashSet IRI))
    (initSat : Std.HashSet IRI) (initPoss : Std.HashMap IRI (Std.HashSet IRI))
    (satUnsat satNonCrit : Std.HashSet IRI) (satSups : Std.HashMap IRI (Array IRI)) (a : IRI) :
    (fallbackRow o idx namedClassSet toldSups initSat initPoss
      satUnsat satNonCrit satSups a).isSome = true := by
  unfold fallbackRow
  split
  · rfl
  · split
    · rfl
    · dsimp only
      have hsub : ∀ b,
          (fastConsistencyCheck
            (existsWitnessAxiom (.intersection (.named a) (.complement (.named b))) ::
              (extractBotModuleWithIndex idx o (exprSig (.named a))).1)).isSome = true :=
        fun b =>
          fastConsistencyCheck_isSome_of_admitted_botModule_witness h idx (exprSig (.named a)) a b
      have hunsat :
          ((if initSat.contains a = true then some false
            else decidesSubsumption fastConsistencyCheck
              (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a nothing)).isSome =
            true := by
        split
        · rfl
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hsub nothing)
          simp [decidesSubsumption, hr]
      obtain ⟨isUnsat, his⟩ := Option.isSome_iff_exists.mp hunsat
      rw [his, Option.bind_some]
      split
      · rfl
      · rw [Option.isSome_map]
        exact checkCands_isSome hsub _ _

theorem fallbackRow_isSome {o : Ontology} (h : StrictOWL2DLOntology o)
    (idx : LocalityIndex) (namedClassSet : Std.HashSet IRI)
    (toldSups : Std.HashMap IRI (Std.HashSet IRI))
    (initSat : Std.HashSet IRI) (initPoss : Std.HashMap IRI (Std.HashSet IRI))
    (satUnsat satNonCrit : Std.HashSet IRI) (satSups : Std.HashMap IRI (Array IRI)) (a : IRI) :
    (fallbackRow o idx namedClassSet toldSups initSat initPoss
      satUnsat satNonCrit satSups a).isSome = true :=
  fallbackRow_isSome_of_admitted (Admitted.of_strict h) idx namedClassSet toldSups
    initSat initPoss satUnsat satNonCrit satSups a

private theorem mapM_id_map_isSome {α β : Type} {f : α → Option β} :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).isSome = true) → ((xs.map f).mapM id).isSome = true
  | [], _ => rfl
  | x :: xs, hall => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall x (List.mem_cons_self ..))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp
      (mapM_id_map_isSome xs (fun a ha => hall a (List.mem_cons_of_mem _ ha)))
    simp [List.map_cons, List.mapM_cons, hy, hys]

/-- The per-class exact tableau fallback always returns `some` on an `Admitted` ontology,
    regardless of output classes, worker count, initial model, or saturation seed. -/
theorem classifyTableauFallback_isSome_of_admitted {o : Ontology} (h : Admitted o)
    (namedClasses : List IRI) (w : Nat) (initModel? : Option SROIQDModel)
    (sat? : Option SatSeedResult) :
    (classifyTableauFallback o namedClasses w initModel? sat?).isSome = true := by
  unfold classifyTableauFallback
  dsimp only
  have hcons :
      (if (initModel?.isSome || fallbackSatCertConsistent sat?) = true then some true
       else Observability.timed "tableau.consistency"
         (fun _ =>
           fastConsistencyCheck (extractBotModuleWithIndex (LocalityIndex.build o) o Sig.empty).1)
         (fun r => [("result", .str (toString r))])).isSome = true := by
    split
    · rfl
    · rw [Observability.timed_eq]
      exact fastConsistencyCheck_isSome_of_admitted_botModule h (LocalityIndex.build o) Sig.empty
  obtain ⟨consistent, hceq⟩ := Option.isSome_iff_exists.mp hcons
  rw [hceq, Option.bind_some]
  cases consistent with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mapIndependent_eq, Option.isSome_map]
    apply mapM_id_map_isSome
    intro a _
    rw [Observability.timed_eq]
    exact fallbackRow_isSome_of_admitted h _ _ _ _ _ _ _ _ a

/-- The per-class exact tableau fallback always returns `some` on a strict OWL 2 DL ontology,
    regardless of output classes, worker count, initial model, or saturation seed. -/
theorem classifyTableauFallback_isSome_of_strict {o : Ontology} (h : StrictOWL2DLOntology o)
    (namedClasses : List IRI) (w : Nat) (initModel? : Option SROIQDModel)
    (sat? : Option SatSeedResult) :
    (classifyTableauFallback o namedClasses w initModel? sat?).isSome = true :=
  classifyTableauFallback_isSome_of_admitted (Admitted.of_strict h) namedClasses w initModel? sat?

theorem pipelineFallback_isSome_of_admitted {o : Ontology} (h : Admitted o)
    (namedClasses : List IRI) (w : Nat) (initModel? : Option SROIQDModel)
    (strategy : Strategy) (sat? : Option SatSeedResult) :
    (pipelineFallback o namedClasses w initModel? strategy sat?).isSome = true := by
  unfold pipelineFallback
  rw [Observability.timed_eq]
  exact classifyTableauFallback_isSome_of_admitted h namedClasses w _ sat?

theorem pipelineFallback_isSome_of_strict {o : Ontology} (h : StrictOWL2DLOntology o)
    (namedClasses : List IRI) (w : Nat) (initModel? : Option SROIQDModel)
    (strategy : Strategy) (sat? : Option SatSeedResult) :
    (pipelineFallback o namedClasses w initModel? strategy sat?).isSome = true :=
  pipelineFallback_isSome_of_admitted (Admitted.of_strict h) namedClasses w initModel? strategy sat?

/-! ### 2. Full runtime classification and consistency totality -/

/-- `classifyOntologyFastWithModelRuntime` always returns `some` on an `Admitted` ontology,
    for every declaration list, worker count, optional model, auxiliary class, profiling flag,
    strategy, and output signature. This says nothing about running time or memory consumption. -/
theorem classifyOntologyFastWithModelRuntime_isSome_of_admitted {o : Ontology}
    (h : Admitted o) (decls : List FunctionalSyntax.EntityDecl) (w : Nat)
    (initModel? : Option SROIQDModel) (aux : Option IRI) (pp : Bool) (strategy : Strategy)
    (out? : Option (List IRI)) :
    (classifyOntologyFastWithModelRuntime o decls w initModel? aux pp strategy out?).isSome =
      true := by
  unfold classifyOntologyFastWithModelRuntime
  dsimp only
  have hfb : ∀ sat?,
      (pipelineFallback o (out?.getD (collectOutputClasses o decls aux)) w
        initModel? strategy sat?).isSome = true :=
    fun sat? => pipelineFallback_isSome_of_admitted h _ w initModel? strategy sat?
  have finish : ∀ (c : Bool) (sat? : Option SatSeedResult),
      (if c = true then
        match Observability.timed "pipeline.horn"
            (fun _ => HornCB.classifyHornCB o (out?.getD (collectOutputClasses o decls aux)) w)
            (fun r => [("answered", .bool r.isSome)]) with
        | some h => some h
        | none => pipelineFallback o (out?.getD (collectOutputClasses o decls aux)) w
            initModel? strategy sat?
      else pipelineFallback o (out?.getD (collectOutputClasses o decls aux)) w
        initModel? strategy sat?).isSome = true := by
    intro c sat?
    split
    · split
      · rfl
      · exact hfb sat?
    · exact hfb sat?
  split
  · split
    · split
      · split
        · rfl
        · split
          · rfl
          · exact hfb none
      · exact hfb none
    · exact hfb none
  · split
    · rfl
    · split
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · exact finish _ _
      · split
        · rfl
        · exact hfb _

/-- `classifyOntologyFastWithModelRuntime` always returns `some` on a strict OWL 2 DL ontology,
    for every declaration list, worker count, optional model, auxiliary class, profiling flag,
    strategy, and output signature. This says nothing about running time or memory consumption. -/
theorem classifyOntologyFastWithModelRuntime_isSome_of_strict {o : Ontology}
    (h : StrictOWL2DLOntology o) (decls : List FunctionalSyntax.EntityDecl) (w : Nat)
    (initModel? : Option SROIQDModel) (aux : Option IRI) (pp : Bool) (strategy : Strategy)
    (out? : Option (List IRI)) :
    (classifyOntologyFastWithModelRuntime o decls w initModel? aux pp strategy out?).isSome =
      true :=
  classifyOntologyFastWithModelRuntime_isSome_of_admitted (Admitted.of_strict h) decls w
    initModel? aux pp strategy out?

/-- Every `Admitted` ontology is classified by `classifyOntologyFastRuntime`, for every
    declaration list, worker count, auxiliary class, profiling flag, strategy, and output
    signature (never returning `none`). This says nothing about running time or memory. -/
theorem classifyOntologyFastRuntime_isSome_of_admitted {o : Ontology}
    (h : Admitted o) (decls : List FunctionalSyntax.EntityDecl) (w : Nat)
    (aux : Option IRI) (pp : Bool) (strategy : Strategy) (out? : Option (List IRI)) :
    (classifyOntologyFastRuntime o decls w aux pp strategy out?).isSome = true :=
  classifyOntologyFastWithModelRuntime_isSome_of_admitted h decls w none aux pp strategy out?

/-- End-to-end existence and correctness of runtime classification on every `Admitted` ontology.
    This says nothing about running time or memory consumption. -/
theorem classifyOntologyFastRuntime_exists_correct_of_admitted {o : Ontology}
    (h : Admitted o) (decls : List FunctionalSyntax.EntityDecl) (w : Nat)
    (aux : Option IRI) (pp : Bool) (strategy : Strategy) (out? : Option (List IRI)) :
    ∃ hier, classifyOntologyFastRuntime o decls w aux pp strategy out? = some hier ∧
      HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls aux)) hier := by
  obtain ⟨hier, hcls⟩ :=
    Option.isSome_iff_exists.mp
      (classifyOntologyFastRuntime_isSome_of_admitted h decls w aux pp strategy out?)
  exact ⟨hier, hcls, classifyOntologyFastRuntime_correct (RealAgree.universal o) hcls⟩

/-- **Every strict OWL 2 DL ontology is classified by `classifyOntologyFastRuntime`**, for every
    declaration list, worker count, auxiliary class, profiling flag, strategy, and output
    signature (never returning `none`). Because the function is total, `isSome = true` is the
    right statement; it says nothing about running time or memory consumption. -/
theorem classifyOntologyFastRuntime_isSome_of_strict {o : Ontology}
    (h : StrictOWL2DLOntology o) (decls : List FunctionalSyntax.EntityDecl) (w : Nat)
    (aux : Option IRI) (pp : Bool) (strategy : Strategy) (out? : Option (List IRI)) :
    (classifyOntologyFastRuntime o decls w aux pp strategy out?).isSome = true :=
  classifyOntologyFastRuntime_isSome_of_admitted (Admitted.of_strict h) decls w aux pp strategy out?

/-- **End-to-end existence and correctness of runtime classification on strict OWL 2 DL**: for
    every strict OWL 2 DL ontology, strategy, worker count, and output signature,
    `classifyOntologyFastRuntime` returns a hierarchy `hier` that is exact under
    `realDatatypeMap`. This says nothing about running time or memory consumption. -/
theorem classifyOntologyFastRuntime_exists_correct_of_strict {o : Ontology}
    (h : StrictOWL2DLOntology o) (decls : List FunctionalSyntax.EntityDecl) (w : Nat)
    (aux : Option IRI) (pp : Bool) (strategy : Strategy) (out? : Option (List IRI)) :
    ∃ hier, classifyOntologyFastRuntime o decls w aux pp strategy out? = some hier ∧
      HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls aux)) hier :=
  classifyOntologyFastRuntime_exists_correct_of_admitted (Admitted.of_strict h) decls w aux pp
    strategy out?

/-- Every `Admitted` ontology is decided by `consistencyFastRuntime`, for every worker count
    and strategy (never returning `none`). This says nothing about running time or memory. -/
theorem consistencyFastRuntime_isSome_of_admitted {o : Ontology}
    (h : Admitted o) (w : Nat) (strategy : Strategy) :
    (consistencyFastRuntime o w strategy).isSome = true := by
  unfold consistencyFastRuntime
  rw [Option.isSome_map]
  exact classifyOntologyFastWithModelRuntime_isSome_of_admitted h [] w none none false strategy
    (some [])

/-- End-to-end existence and correctness of runtime consistency on every `Admitted` ontology.
    This says nothing about running time or memory consumption. -/
theorem consistencyFastRuntime_exists_correct_of_admitted {o : Ontology}
    (h : Admitted o) (w : Nat) (strategy : Strategy) :
    ∃ b, consistencyFastRuntime o w strategy = some b ∧
      (b = true ↔ Satisfiable realDatatypeMap o) := by
  obtain ⟨b, hb⟩ :=
    Option.isSome_iff_exists.mp (consistencyFastRuntime_isSome_of_admitted h w strategy)
  exact ⟨b, hb, consistencyFastRuntime_correct (RealAgree.universal o) hb⟩

/-- **Every strict OWL 2 DL ontology is decided by `consistencyFastRuntime`**, for every worker
    count and strategy (never returning `none`). Because the function is total, `isSome = true`
    is the right statement; it says nothing about running time or memory consumption. -/
theorem consistencyFastRuntime_isSome_of_strict {o : Ontology}
    (h : StrictOWL2DLOntology o) (w : Nat) (strategy : Strategy) :
    (consistencyFastRuntime o w strategy).isSome = true :=
  consistencyFastRuntime_isSome_of_admitted (Admitted.of_strict h) w strategy

/-- **End-to-end existence and correctness of runtime consistency on strict OWL 2 DL**: for every
    strict OWL 2 DL ontology, worker count, and strategy, `consistencyFastRuntime` returns a
    boolean verdict exact for `Satisfiable realDatatypeMap o`. This says nothing about running
    time or memory consumption. -/
theorem consistencyFastRuntime_exists_correct_of_strict {o : Ontology}
    (h : StrictOWL2DLOntology o) (w : Nat) (strategy : Strategy) :
    ∃ b, consistencyFastRuntime o w strategy = some b ∧
      (b = true ↔ Satisfiable realDatatypeMap o) :=
  consistencyFastRuntime_exists_correct_of_admitted (Admitted.of_strict h) w strategy

/-- Every rule-free ontology satisfying the independent W3C OWL 2 DL specification
    `SpecDL.OWL2DLRegular datatypeMap` (plus the three temporary admission hypotheses) is
    classified by `classifyOntologyFastRuntime`, for every strategy, worker count, and output
    signature. This says nothing about running time or memory consumption. -/
theorem classifyOntologyFastRuntime_isSome_of_spec {o : Ontology}
    (h : SpecDL.OWL2DLRegular datatypeMap o)
    (hdu : SpecDL.NoBuiltinDisjointUnion o)
    (hnd : SpecDL.NoDuplicateDatatypeDef o)
    (hpat : SpecDL.PatternsReadable o)
    (decls : List FunctionalSyntax.EntityDecl) (w : Nat) (aux : Option IRI) (pp : Bool)
    (strategy : Strategy) (out? : Option (List IRI)) :
    (classifyOntologyFastRuntime o decls w aux pp strategy out?).isSome = true :=
  classifyOntologyFastRuntime_isSome_of_admitted
    (SpecDL.admitted_of_spec h hdu hnd hpat) decls w aux pp strategy out?

/-- **End-to-end existence and correctness of runtime classification from the W3C OWL 2 DL
    specification**: for every rule-free ontology satisfying `SpecDL.OWL2DLRegular datatypeMap`
    (together with the three temporary hypotheses `SpecDL.NoBuiltinDisjointUnion`,
    `SpecDL.NoDuplicateDatatypeDef`, and `SpecDL.PatternsReadable`), every strategy, worker
    count, and output signature, `classifyOntologyFastRuntime` returns a hierarchy `hier` that is
    exact under `realDatatypeMap`. This says nothing about running time or memory consumption. -/
theorem classifyOntologyFastRuntime_exists_correct_of_spec {o : Ontology}
    (h : SpecDL.OWL2DLRegular datatypeMap o)
    (hdu : SpecDL.NoBuiltinDisjointUnion o)
    (hnd : SpecDL.NoDuplicateDatatypeDef o)
    (hpat : SpecDL.PatternsReadable o)
    (decls : List FunctionalSyntax.EntityDecl) (w : Nat) (aux : Option IRI) (pp : Bool)
    (strategy : Strategy) (out? : Option (List IRI)) :
    ∃ hier, classifyOntologyFastRuntime o decls w aux pp strategy out? = some hier ∧
      HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls aux)) hier :=
  classifyOntologyFastRuntime_exists_correct_of_admitted
    (SpecDL.admitted_of_spec h hdu hnd hpat) decls w aux pp strategy out?

/-- Every rule-free ontology satisfying the independent W3C OWL 2 DL specification
    `SpecDL.OWL2DLRegular datatypeMap` (plus the three temporary admission hypotheses) is
    decided by `consistencyFastRuntime`, for every worker count and strategy. This says nothing
    about running time or memory consumption. -/
theorem consistencyFastRuntime_isSome_of_spec {o : Ontology}
    (h : SpecDL.OWL2DLRegular datatypeMap o)
    (hdu : SpecDL.NoBuiltinDisjointUnion o)
    (hnd : SpecDL.NoDuplicateDatatypeDef o)
    (hpat : SpecDL.PatternsReadable o)
    (w : Nat) (strategy : Strategy) :
    (consistencyFastRuntime o w strategy).isSome = true :=
  consistencyFastRuntime_isSome_of_admitted (SpecDL.admitted_of_spec h hdu hnd hpat) w strategy

/-- **End-to-end existence and correctness of runtime consistency from the W3C OWL 2 DL
    specification**: for every rule-free ontology satisfying `SpecDL.OWL2DLRegular datatypeMap`
    (together with the three temporary hypotheses `SpecDL.NoBuiltinDisjointUnion`,
    `SpecDL.NoDuplicateDatatypeDef`, and `SpecDL.PatternsReadable`), every worker count, and
    every strategy, `consistencyFastRuntime` returns a boolean verdict exact for
    `Satisfiable realDatatypeMap o`. This says nothing about running time or memory. -/
theorem consistencyFastRuntime_exists_correct_of_spec {o : Ontology}
    (h : SpecDL.OWL2DLRegular datatypeMap o)
    (hdu : SpecDL.NoBuiltinDisjointUnion o)
    (hnd : SpecDL.NoDuplicateDatatypeDef o)
    (hpat : SpecDL.PatternsReadable o)
    (w : Nat) (strategy : Strategy) :
    ∃ b, consistencyFastRuntime o w strategy = some b ∧
      (b = true ↔ Satisfiable realDatatypeMap o) :=
  consistencyFastRuntime_exists_correct_of_admitted
    (SpecDL.admitted_of_spec h hdu hnd hpat) w strategy

/-! ### 3. Non-vacuity witness (datatype definition + property chain + cardinality restriction) -/

/-- Concrete strict OWL 2 DL ontology exercising a `DatatypeDefinition`, a
    `SubObjectPropertyOf` property chain, and an `ObjectMinCardinality` restriction. -/
def concreteStrictOntology : Ontology :=
  [ .datatypeDefinition "urn:example:PosInt"
      (.restriction (xsd "integer") [⟨xsd "minInclusive", ⟨"1", xsd "integer"⟩⟩]),
    .dataPropertyRange "urn:example:age" (.datatype "urn:example:PosInt"),
    .subObjectPropertyChain [.named "urn:example:hasParent", .named "urn:example:hasBrother"]
      (.named "urn:example:hasUncle"),
    .subClassOf (.named "urn:example:Parent")
      (.objectMin 1 (.named "urn:example:hasChild") (.named "urn:example:Person")) ]

private def concreteStrictPosIntRange : DataRange :=
  .restriction (xsd "integer") [⟨xsd "minInclusive", ⟨"1", xsd "integer"⟩⟩]

private def concreteStrictDefs : DatatypeDefs :=
  [("urn:example:PosInt", concreteStrictPosIntRange)]

private def concreteStrictProblem : Problem :=
  { tbox := [⟨.lit "urn:example:Parent" true,
      .min 1 ("urn:example:hasChild", false) (.lit "urn:example:Person" true)⟩]
    chains := [⟨[("urn:example:hasParent", false), ("urn:example:hasBrother", false)],
      "urn:example:hasUncle"⟩]
    dataRanges := [("urn:example:age", concreteStrictPosIntRange)] }

private def concreteStrictRank : Sabrina.RoleChains.Rank :=
  fun r => if r == "urn:example:hasUncle" then 1 else 0

private theorem not_startsWith_of_head_ne {s p : String} {c1 c2 : Char}
    (hs : s.toList.head? = some c1) (hp : p.toList.head? = some c2) (hne : c1 ≠ c2) :
    s.startsWith p = false := by
  cases hc : s.startsWith p
  · rfl
  · exfalso
    have hpre : p.toList <+: s.toList := by simpa using hc
    obtain ⟨t, ht⟩ := hpre
    cases hpl : p.toList with
    | nil => rw [hpl] at hp; cases hp
    | cons a as =>
      rw [hpl] at hp ht
      injection hp with ha; subst ha
      rw [← ht] at hs
      injection hs with heq
      exact hne heq.symm

private theorem isReservedPrefix_false_of_head_u {s : String} (hs : s.toList.head? = some 'u') :
    WellFormed.isReservedPrefix s = false := by
  have hne : ('u' : Char) ≠ 'h' := by decide
  simp only [WellFormed.isReservedPrefix,
    not_startsWith_of_head_ne hs (p := "http://www.w3.org/2002/07/owl#") (by decide) hne,
    not_startsWith_of_head_ne hs
      (p := "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (by decide) hne,
    not_startsWith_of_head_ne hs (p := "http://www.w3.org/2000/01/rdf-schema#") (by decide) hne,
    not_startsWith_of_head_ne hs (p := "http://www.w3.org/2001/XMLSchema#") (by decide) hne,
    Bool.or_false]

theorem concreteStrictOntology_strict : StrictOWL2DLOntology concreteStrictOntology := by
  have hnorm : normalizeWithDefs concreteStrictOntology =
      some (concreteStrictDefs, concreteStrictProblem) := rfl
  refine ⟨concreteStrictDefs, concreteStrictProblem, hnorm, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ax hax
    simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl
    · have hu : WellFormed.isReservedPrefix "urn:example:PosInt" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      have hr : WellFormed.checkDataRange concreteStrictDefs concreteStrictPosIntRange = true := by
        decide
      simpa [WellFormed.checkAxiom, concreteStrictPosIntRange, hu] using hr
    · have hu : WellFormed.isReservedPrefix "urn:example:age" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      have hr : WellFormed.checkDataRange concreteStrictDefs (.datatype "urn:example:PosInt") =
          true := by decide
      simp [WellFormed.checkAxiom, WellFormed.validDataPropIRI, hu, hr]
    · have h1 : WellFormed.isReservedPrefix "urn:example:hasParent" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      have h2 : WellFormed.isReservedPrefix "urn:example:hasBrother" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      have h3 : WellFormed.isReservedPrefix "urn:example:hasUncle" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      simp [WellFormed.checkAxiom, WellFormed.validObjProp, WellFormed.validObjPropIRI, h1, h2, h3]
    · have h1 : WellFormed.isReservedPrefix "urn:example:Parent" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      have h2 : WellFormed.isReservedPrefix "urn:example:hasChild" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      have h3 : WellFormed.isReservedPrefix "urn:example:Person" = false :=
        isReservedPrefix_false_of_head_u (by decide)
      simp [WellFormed.checkAxiom, WellFormed.checkClassExpr, WellFormed.validClassIRI,
        WellFormed.validObjProp, WellFormed.validObjPropIRI, h1, h2, h3]
  · intro ax hax
    have hall : concreteStrictOntology.all checkTopDataPropertyAxiom = true := by decide
    exact List.all_eq_true.mp hall ax hax
  · intro ax hax
    have hall : concreteStrictOntology.all checkNoForbiddenAnonAxiom = true := by decide
    exact List.all_eq_true.mp hall ax hax
  · decide
  · intro ax hax
    have hall : concreteStrictOntology.all checkValidPatternsAxiom = true := by decide
    exact List.all_eq_true.mp hall ax hax
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hall : concreteStrictProblem.allConcepts.all Concept.coreClasses = true := by decide
      exact List.all_eq_true.mp hall c hc
    · intro l hl
      have hall : concreteStrictProblem.allDataLiterals.all (fun x => (decodeLiteral x).isSome) =
          true := by decide
      exact List.all_eq_true.mp hall l hl
    · intro d hd
      have hall : concreteStrictProblem.allDataRanges.all
          Termination.WiderData.isWiderDataRange = true := by decide
      exact List.all_eq_true.mp hall d hd
    · decide
    · intro c hc
      simp only [concreteStrictProblem, List.mem_singleton] at hc
      subst hc; decide
    · refine Sabrina.RoleChains.exists_ranked_iff_acyclicDependencies.mp
        ⟨concreteStrictRank, ?_⟩
      apply Sabrina.RoleChains.checkRegular_sound
      decide

/-- **Non-vacuity**: `classifyOntologyFastRuntime_exists_correct_of_strict` and
    `consistencyFastRuntime_exists_correct_of_strict` apply to `concreteStrictOntology`
    (datatype definition + property chain + cardinality restriction). -/
theorem classifyOntologyFastRuntime_strict_nonvacuous
    (decls : List FunctionalSyntax.EntityDecl) (w : Nat) (aux : Option IRI)
    (pp : Bool) (strategy : Strategy) (out? : Option (List IRI)) :
    (∃ hier, classifyOntologyFastRuntime concreteStrictOntology decls w aux pp strategy out? =
        some hier ∧
      HierarchyCorrect realDatatypeMap concreteStrictOntology
        (out?.getD (collectOutputClasses concreteStrictOntology decls aux)) hier) ∧
    (∃ b, consistencyFastRuntime concreteStrictOntology w strategy = some b ∧
      (b = true ↔ Satisfiable realDatatypeMap concreteStrictOntology)) :=
  ⟨classifyOntologyFastRuntime_exists_correct_of_strict concreteStrictOntology_strict
      decls w aux pp strategy out?,
   consistencyFastRuntime_exists_correct_of_strict concreteStrictOntology_strict w strategy⟩

/-- **Non-vacuity for the W3C specification theorems**:
    `classifyOntologyFastRuntime_exists_correct_of_spec` and
    `consistencyFastRuntime_exists_correct_of_spec` apply to `concreteStrictOntology`. -/
theorem classifyOntologyFastRuntime_spec_nonvacuous
    (decls : List FunctionalSyntax.EntityDecl) (w : Nat) (aux : Option IRI)
    (pp : Bool) (strategy : Strategy) (out? : Option (List IRI)) :
    (∃ hier, classifyOntologyFastRuntime concreteStrictOntology decls w aux pp strategy out? =
        some hier ∧
      HierarchyCorrect realDatatypeMap concreteStrictOntology
        (out?.getD (collectOutputClasses concreteStrictOntology decls aux)) hier) ∧
    (∃ b, consistencyFastRuntime concreteStrictOntology w strategy = some b ∧
      (b = true ↔ Satisfiable realDatatypeMap concreteStrictOntology)) := by
  have hspec : SpecDL.OWL2DLRegular datatypeMap concreteStrictOntology :=
    SpecDL.concreteStrictOntology_OWL2DLRegular
  have hdu : SpecDL.NoBuiltinDisjointUnion concreteStrictOntology := by
    intro h cs hm; simp [concreteStrictOntology] at hm
  have hnd : SpecDL.NoDuplicateDatatypeDef concreteStrictOntology := by
    simp [SpecDL.NoDuplicateDatatypeDef, concreteStrictOntology]
  have hpat : SpecDL.PatternsReadable concreteStrictOntology := by
    intro ax hax
    simp only [concreteStrictOntology, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl
    · intro f hf
      simp only [List.mem_singleton] at hf; subst hf
      intro heq; exact absurd heq (by decide)
    · trivial
    · trivial
    · trivial
  exact ⟨classifyOntologyFastRuntime_exists_correct_of_spec hspec hdu hnd hpat
      decls w aux pp strategy out?,
    consistencyFastRuntime_exists_correct_of_spec hspec hdu hnd hpat w strategy⟩

end Sabrina.OWL2.Classifiers
