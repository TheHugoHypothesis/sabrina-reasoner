import Sabrina.Semantics.OWL2.SpecDL
import Proofs.Semantics.OWL2.SpecDL
import Proofs.Procedures.Classification.FastConsistencyComplete
import Proofs.Semantics.Data.Datatypes
import Proofs.Calculi.Tableau.SROIQD.Termination.HierarchyRank
import Proofs.Logics.RoleChains.RankedPaths

/-! Bridge from the independent W3C OWL 2 DL specification (`OWL2DLRegular datatypeMap`)
    to SABRINA's exact SROIQD admission predicate (`Classification.Admitted`).

    Main theorem: `admitted_of_spec`:
    `OWL2DLRegular datatypeMap o → NoBuiltinDisjointUnion o → NoDuplicateDatatypeDef o →
      PatternsReadable o → Classification.Admitted o`.

    Each of the three extra hypotheses is a separate named predicate corresponding to
    a known temporary restriction in SABRINA:
    1. `NoBuiltinDisjointUnion o`: no `DisjointUnion` headed by `owl:Thing`/`owl:Nothing`
       (fixed on `rules-model-search`).
    2. `NoDuplicateDatatypeDef o`: no two list entries defining the same datatype IRI
       (fixed on `rules-model-search`).
    3. `PatternsReadable o`: every `xsd:pattern` facet value is accepted by
       `Datatypes.parseCompleteRegex` (should disappear once `Datatypes.applicableFacet`
       validates `xsd:pattern` values). -/

namespace Sabrina.OWL2.SpecDL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes (datatypeMap supportedDatatype decodeLiteral
  checkApplicableFacet applicableFacet checkApplicableFacet_iff
  findDatatype integerBounds orderFacet lengthFacet isStringSubtype xsd rdf
  owlReal owlRational parseCompleteRegex parseNamePattern NamePattern)
open Sabrina.OWL2.DataRanges (lowerSmallRanges lowerEnumerationRestriction
  compileBaseSolvedRange isNumericLengthFacet namePatternRange)
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.Classification (Admitted)
open Sabrina.OWL2.RoleHierarchy.Unified
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.ALC (OrientedRole RoleTheory converse)
open Sabrina.RoleChains (Chain ChainShape DependencyPath HasAcyclicDependencies
  weakDependencies strictDependencies chainShape_iff)
open Sabrina.RoleChains.SimpleRoles (Reachable builtinRoles)
open Sabrina.RoleChains.TransitivePaths (flipWord)

/-! ### 1. Named Temporary Hypotheses -/

/-- Temporary exclusion (fixed on `rules-model-search`): no `DisjointUnion` axiom in `o`
    is headed by `owl:Thing` or `owl:Nothing`. Currently `Normalize.addAxiom` emits
    `.lit h true` instead of `.top`/`.bottom`, violating `Concept.coreClasses`. -/
def NoBuiltinDisjointUnion (o : Ontology) : Prop :=
  ∀ h cs, .disjointUnion h cs ∈ o → h ≠ thing ∧ h ≠ nothing

/-- Temporary exclusion (fixed on `rules-model-search`): no two list entries of `o`
    define the same datatype IRI. Currently `Normalize.collectDefs` rejects repeated
    identical `DatatypeDefinition` axioms even though OWL 2 treats axioms as a set. -/
def NoDuplicateDatatypeDef (o : Ontology) : Prop :=
  (o.filterMap fun | .datatypeDefinition d _ => some d | _ => none).Nodup

/-- Every `xsd:pattern` facet bound decodes to a plain string accepted by
    `Datatypes.parseCompleteRegex`. -/
def PatternsReadableFacet (f : Facet) : Prop :=
  f.name = xsd "pattern" →
    ∃ pat re, decodeLiteral f.bound = some (.plainLiteral pat "") ∧
      parseCompleteRegex pat = some re

/-- Every `xsd:pattern` facet inside a `DataRange` is accepted by `parseCompleteRegex`. -/
def PatternsReadableDataRange : DataRange → Prop
  | .datatype _ | .oneOf _ => True
  | .complement r => PatternsReadableDataRange r
  | .intersection a b | .union a b =>
      PatternsReadableDataRange a ∧ PatternsReadableDataRange b
  | .restriction _ fs => ∀ f ∈ fs, PatternsReadableFacet f

/-- Every `xsd:pattern` facet inside a `ClassExpr` is accepted by `parseCompleteRegex`. -/
def PatternsReadableClassExpr : ClassExpr → Prop
  | .named _ | .oneOf _ | .objectValue _ _ | .objectSelf _ | .dataValue _ _ => True
  | .complement c | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
      PatternsReadableClassExpr c
  | .intersection a b | .union a b =>
      PatternsReadableClassExpr a ∧ PatternsReadableClassExpr b
  | .dataSome _ dr | .dataAll _ dr
  | .dataMin _ _ dr | .dataMax _ _ dr | .dataExact _ _ dr =>
      PatternsReadableDataRange dr

/-- Every `xsd:pattern` facet inside an `Axiom` is accepted by `parseCompleteRegex`. -/
def PatternsReadableAxiom : Axiom → Prop
  | .subClassOf a b => PatternsReadableClassExpr a ∧ PatternsReadableClassExpr b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs =>
      ∀ c ∈ cs, PatternsReadableClassExpr c
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ =>
      PatternsReadableClassExpr c
  | .dataPropertyRange _ dr | .datatypeDefinition _ dr =>
      PatternsReadableDataRange dr
  | _ => True

/-- Temporary hypothesis: every `xsd:pattern` value occurring in `o` is accepted by
    `Datatypes.parseCompleteRegex`. This should disappear once `Datatypes.applicableFacet`
    (in `datatypeMap`) checks `xsd:pattern` values. -/
def PatternsReadable (o : Ontology) : Prop :=
  ∀ ax ∈ o, PatternsReadableAxiom ax

/-! ### 2. Datatype Definition Collection and Acyclic Unfolding -/

private theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l₂, hnd, hsub => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hna (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_length_le_of_subset hnd' hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem lookup_isSome_iff_mem_keys {defs : DatatypeDefs} {d : IRI} :
    (defs.lookup d).isSome = true ↔ d ∈ defs.map Prod.fst := by
  induction defs with
  | nil => simp [List.lookup]
  | cons kv rest ih =>
    simp only [List.lookup, List.map_cons, List.mem_cons]
    by_cases h : d = kv.1
    · subst h; simp
    · have hb : (d == kv.1) = false := beq_false_of_ne h
      simp [hb, h, ih]

private theorem collectDefs_of_aux :
    ∀ (o : Ontology),
      (∀ d body, .datatypeDefinition d body ∈ o →
        d ≠ literalDatatype ∧ supportedDatatype d = false) →
      NoDuplicateDatatypeDef o →
      ∃ defs, collectDefs o = some defs ∧
        (defs.map Prod.fst).Nodup ∧
        (∀ d body, defs.lookup d = some body ↔ .datatypeDefinition d body ∈ o)
  | [], _, _ =>
    ⟨[], rfl, List.nodup_nil, fun _ _ => by simp [List.lookup]⟩
  | ax :: tail, hvalid, hdup => by
    cases ax with
    | datatypeDefinition d' b' =>
      have hdup' : d' ∉ (tail.filterMap fun | .datatypeDefinition d _ => some d | _ => none) ∧
          NoDuplicateDatatypeDef tail := by
        simpa [NoDuplicateDatatypeDef, List.filterMap_cons, List.nodup_cons] using hdup
      have hvalidTail : ∀ d body, .datatypeDefinition d body ∈ tail →
          d ≠ literalDatatype ∧ supportedDatatype d = false :=
        fun d b hm => hvalid d b (List.mem_cons_of_mem _ hm)
      obtain ⟨tailDefs, ht, hnd, hmem⟩ := collectDefs_of_aux tail hvalidTail hdup'.2
      have hv' := hvalid d' b' (List.mem_cons_self ..)
      have hcond : (d' == literalDatatype || supportedDatatype d') = false := by
        simp [beq_false_of_ne hv'.1, hv'.2]
      have hnotTail : ∀ b, .datatypeDefinition d' b ∉ tail := fun b hm =>
        hdup'.1 (List.mem_filterMap.mpr ⟨.datatypeDefinition d' b, hm, rfl⟩)
      have hnone : tailDefs.lookup d' = none := by
        cases hl : tailDefs.lookup d' with
        | none => rfl
        | some b => exact (hnotTail b ((hmem d' b).mp hl)).elim
      refine ⟨(d', b') :: tailDefs, ?_, ?_, ?_⟩
      · simp [collectDefs, hcond, ht, hnone]
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd⟩
        have hs := lookup_isSome_iff_mem_keys.mpr hm
        rw [hnone] at hs; cases hs
      · intro d body
        simp only [List.lookup, List.mem_cons]
        by_cases hdd : d = d'
        · subst hdd
          simp only [beq_self_eq_true, Option.some.injEq, Axiom.datatypeDefinition.injEq,
            true_and]
          exact ⟨fun he => Or.inl he.symm,
            fun h => h.elim Eq.symm (fun hm => (hnotTail body hm).elim)⟩
        · have hb : (d == d') = false := beq_false_of_ne hdd
          simp only [hb, Axiom.datatypeDefinition.injEq]
          exact ⟨fun hl => Or.inr ((hmem d body).mp hl),
            fun h => h.elim (fun ⟨he, _⟩ => (hdd he).elim) ((hmem d body).mpr)⟩
    | _ =>
      have hdupTail : NoDuplicateDatatypeDef tail := by
        simpa [NoDuplicateDatatypeDef, List.filterMap_cons] using hdup
      have hvalidTail : ∀ d body, .datatypeDefinition d body ∈ tail →
          d ≠ literalDatatype ∧ supportedDatatype d = false :=
        fun d b hm => hvalid d b (List.mem_cons_of_mem _ hm)
      obtain ⟨tailDefs, ht, hnd, hmem⟩ := collectDefs_of_aux tail hvalidTail hdupTail
      refine ⟨tailDefs, ?_, hnd, ?_⟩
      · simpa [collectDefs] using ht
      · intro d body
        rw [hmem d body, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun he => by cases he) id⟩

private theorem collectDefs_of_spec {o : Ontology}
    (hdt : DatatypeRestrictions o) (hdup : NoDuplicateDatatypeDef o) :
    ∃ defs, collectDefs o = some defs ∧
      (defs.map Prod.fst).Nodup ∧
      (∀ d body, defs.lookup d = some body ↔ .datatypeDefinition d body ∈ o) := by
  apply collectDefs_of_aux o _ hdup
  intro d body hm
  have hocc : DatatypeOccursIn d o := ⟨_, hm, Or.inl rfl⟩
  rcases hdt.1 d hocc with ⟨_, _, hnd⟩ | ⟨_, _, hnd⟩ | ⟨hne, hnb, _⟩
  · exact (hnd ⟨body, hm⟩).elim
  · exact (hnd ⟨body, hm⟩).elim
  · refine ⟨hne, ?_⟩
    cases hs : supportedDatatype d with
    | false => rfl
    | true => exact (hnb ((inOWL2DatatypeMap_iff_builtin d).mpr hs)).elim

private theorem expandOnce_preserves {defs : DatatypeDefs} {o : Ontology}
    (hvalDefs : ∀ d b, defs.lookup d = some b → ValidDataRange datatypeMap b)
    (hpatDefs : ∀ d b, defs.lookup d = some b → PatternsReadableDataRange b)
    (hoccDefs : ∀ d b, defs.lookup d = some b →
      ∀ dt, DatatypeOccursInDataRange dt b → DatatypeOccursIn dt o) :
    ∀ (r : DataRange),
      ValidDataRange datatypeMap r →
      PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ValidDataRange datatypeMap (expandOnce defs r) ∧
      PatternsReadableDataRange (expandOnce defs r) ∧
      (∀ dt, DatatypeOccursInDataRange dt (expandOnce defs r) → DatatypeOccursIn dt o)
  | .datatype d, hv, hp, ho => by
    simp only [expandOnce]
    cases hl : defs.lookup d with
    | none => exact ⟨hv, hp, ho⟩
    | some body => exact ⟨hvalDefs d body hl, hpatDefs d body hl, hoccDefs d body hl⟩
  | .complement r, hv, hp, ho => expandOnce_preserves hvalDefs hpatDefs hoccDefs r hv hp ho
  | .intersection a b, ⟨hva, hvb⟩, ⟨hpa, hpb⟩, ho => by
    have ha := expandOnce_preserves hvalDefs hpatDefs hoccDefs a hva hpa
      (fun dt h => ho dt (Or.inl h))
    have hb := expandOnce_preserves hvalDefs hpatDefs hoccDefs b hvb hpb
      (fun dt h => ho dt (Or.inr h))
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, fun dt h => h.elim (ha.2.2 dt) (hb.2.2 dt)⟩
  | .union a b, ⟨hva, hvb⟩, ⟨hpa, hpb⟩, ho => by
    have ha := expandOnce_preserves hvalDefs hpatDefs hoccDefs a hva hpa
      (fun dt h => ho dt (Or.inl h))
    have hb := expandOnce_preserves hvalDefs hpatDefs hoccDefs b hvb hpb
      (fun dt h => ho dt (Or.inr h))
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, fun dt h => h.elim (ha.2.2 dt) (hb.2.2 dt)⟩
  | .oneOf ls, hv, hp, ho => ⟨hv, hp, ho⟩
  | .restriction t fs, hv, hp, ho => ⟨hv, hp, ho⟩

private theorem expandRange_preserves {defs : DatatypeDefs} {o : Ontology}
    (hvalDefs : ∀ d b, defs.lookup d = some b → ValidDataRange datatypeMap b)
    (hpatDefs : ∀ d b, defs.lookup d = some b → PatternsReadableDataRange b)
    (hoccDefs : ∀ d b, defs.lookup d = some b →
      ∀ dt, DatatypeOccursInDataRange dt b → DatatypeOccursIn dt o) :
    ∀ (k : Nat) (r : DataRange),
      ValidDataRange datatypeMap r →
      PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ValidDataRange datatypeMap (expandRange defs k r) ∧
      PatternsReadableDataRange (expandRange defs k r) ∧
      (∀ dt, DatatypeOccursInDataRange dt (expandRange defs k r) → DatatypeOccursIn dt o)
  | 0, _, hv, hp, ho => ⟨hv, hp, ho⟩
  | k + 1, r, hv, hp, ho => by
    have h1 := expandOnce_preserves hvalDefs hpatDefs hoccDefs r hv hp ho
    exact expandRange_preserves hvalDefs hpatDefs hoccDefs k (expandOnce defs r) h1.1 h1.2.1 h1.2.2

/-- A strictly descending chain of `k + 1` defined datatypes with respect to `ltD`,
    starting at a datatype occurring in `r`. -/
private def HasDefChain (defs : DatatypeDefs) (ltD : IRI → IRI → Prop)
    (k : Nat) (r : DataRange) : Prop :=
  ∃ xs : List IRI,
    xs.length = k + 1 ∧
    (∀ x ∈ xs, (defs.lookup x).isSome = true) ∧
    (∃ hd tl, xs = hd :: tl ∧ DatatypeOccursInDataRange hd r) ∧
    xs.Pairwise (fun a b => ltD b a)

private theorem hasDefChain_zero {defs : DatatypeDefs} {ltD : IRI → IRI → Prop}
    {r : DataRange} (h : hasDefinedDatatype defs r = true) :
    HasDefChain defs ltD 0 r := by
  induction r with
  | datatype d =>
    refine ⟨[d], rfl, fun x hx => ?_, ⟨d, [], rfl, rfl⟩, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx]; exact h
  | complement r ih => exact ih h
  | intersection a b iha ihb =>
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := iha ha
      exact ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, Or.inl hocc⟩, hpw⟩
    · obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := ihb hb
      exact ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, Or.inr hocc⟩, hpw⟩
  | union a b iha ihb =>
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := iha ha
      exact ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, Or.inl hocc⟩, hpw⟩
    · obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := ihb hb
      exact ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, Or.inr hocc⟩, hpw⟩
  | oneOf _ => simp [hasDefinedDatatype] at h
  | restriction t fs =>
    refine ⟨[t], rfl, fun x hx => ?_, ⟨t, [], rfl, Or.inl rfl⟩, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx]; exact h

private theorem hasDefChain_step {defs : DatatypeDefs} {ltD : IRI → IRI → Prop}
    (htr : ∀ a b c, ltD a b → ltD b c → ltD a c)
    (hord : ∀ d b, defs.lookup d = some b → ∀ dt1, DatatypeOccursInDataRange dt1 b → ltD dt1 d)
    (hres : ∀ d, InOWL2DatatypeMap d → defs.lookup d = none)
    {k : Nat} :
    ∀ (r : DataRange), ValidDataRange datatypeMap r →
      HasDefChain defs ltD k (expandOnce defs r) →
      HasDefChain defs ltD (k + 1) r
  | .datatype d, _, hch => by
    cases hl : defs.lookup d with
    | none =>
      have hch' : HasDefChain defs ltD k (.datatype d) := by
        simpa [expandOnce, hl] using hch
      obtain ⟨xs, _, hdef, ⟨hd, tl, rfl, hocc⟩, _⟩ := hch'
      simp only [DatatypeOccursInDataRange] at hocc
      subst hocc
      have := hdef d (List.mem_cons_self ..)
      rw [hl] at this; cases this
    | some body =>
      have hch' : HasDefChain defs ltD k body := by
        simpa [expandOnce, hl] using hch
      obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := hch'
      have hltHd : ltD hd d := hord d body hl hd hocc
      refine ⟨d :: hd :: tl, by simp [hlen], ?_, ⟨d, hd :: tl, rfl, rfl⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [hl]
        · exact hdef x hx'
      · rw [List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hltHd
        · exact htr y hd d ((List.pairwise_cons.mp hpw).1 y hy') hltHd
  | .complement r, hv, hch => hasDefChain_step htr hord hres r hv hch
  | .intersection a b, ⟨hva, hvb⟩, hch => by
    obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := hch
    rcases hocc with ha | hb
    · obtain ⟨ys, hyl, hyd, ⟨yhd, ytl, rfl, hyo⟩, ypw⟩ :=
        hasDefChain_step htr hord hres a hva ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, ha⟩, hpw⟩
      exact ⟨yhd :: ytl, hyl, hyd, ⟨yhd, ytl, rfl, Or.inl hyo⟩, ypw⟩
    · obtain ⟨ys, hyl, hyd, ⟨yhd, ytl, rfl, hyo⟩, ypw⟩ :=
        hasDefChain_step htr hord hres b hvb ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, hb⟩, hpw⟩
      exact ⟨yhd :: ytl, hyl, hyd, ⟨yhd, ytl, rfl, Or.inr hyo⟩, ypw⟩
  | .union a b, ⟨hva, hvb⟩, hch => by
    obtain ⟨xs, hlen, hdef, ⟨hd, tl, rfl, hocc⟩, hpw⟩ := hch
    rcases hocc with ha | hb
    · obtain ⟨ys, hyl, hyd, ⟨yhd, ytl, rfl, hyo⟩, ypw⟩ :=
        hasDefChain_step htr hord hres a hva ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, ha⟩, hpw⟩
      exact ⟨yhd :: ytl, hyl, hyd, ⟨yhd, ytl, rfl, Or.inl hyo⟩, ypw⟩
    · obtain ⟨ys, hyl, hyd, ⟨yhd, ytl, rfl, hyo⟩, ypw⟩ :=
        hasDefChain_step htr hord hres b hvb ⟨hd :: tl, hlen, hdef, ⟨hd, tl, rfl, hb⟩, hpw⟩
      exact ⟨yhd :: ytl, hyl, hyd, ⟨yhd, ytl, rfl, Or.inr hyo⟩, ypw⟩
  | .oneOf ls, ⟨_, hls⟩, hch => by
    obtain ⟨xs, _, hdef, ⟨hd, tl, rfl, ⟨l, hl, hdt⟩⟩, _⟩ := hch
    have hnone := hres hd (hdt ▸ (hls l hl).1)
    have := hdef hd (List.mem_cons_self ..)
    rw [hnone] at this; cases this
  | .restriction t fs, ⟨ht, _, hfs⟩, hch => by
    obtain ⟨xs, _, hdef, ⟨hd, tl, rfl, hocc⟩, _⟩ := hch
    have hnone : defs.lookup hd = none := by
      rcases hocc with rfl | ⟨f, hf, hdt⟩
      · exact hres t ht
      · exact hres hd (hdt ▸ (hfs f hf).1.1)
    have := hdef hd (List.mem_cons_self ..)
    rw [hnone] at this; cases this

private theorem hasDefChain_expandRange {defs : DatatypeDefs} {o : Ontology}
    {ltD : IRI → IRI → Prop}
    (htr : ∀ a b c, ltD a b → ltD b c → ltD a c)
    (hord : ∀ d b, defs.lookup d = some b → ∀ dt1, DatatypeOccursInDataRange dt1 b → ltD dt1 d)
    (hres : ∀ d, InOWL2DatatypeMap d → defs.lookup d = none)
    (hvalDefs : ∀ d b, defs.lookup d = some b → ValidDataRange datatypeMap b)
    (hpatDefs : ∀ d b, defs.lookup d = some b → PatternsReadableDataRange b)
    (hoccDefs : ∀ d b, defs.lookup d = some b →
      ∀ dt, DatatypeOccursInDataRange dt b → DatatypeOccursIn dt o) :
    ∀ (k : Nat) (r : DataRange),
      ValidDataRange datatypeMap r →
      PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      hasDefinedDatatype defs (expandRange defs k r) = true →
      HasDefChain defs ltD k r
  | 0, _, _, _, _, h => hasDefChain_zero h
  | k + 1, r, hv, hp, ho, h => by
    have h1 := expandOnce_preserves hvalDefs hpatDefs hoccDefs r hv hp ho
    have ih := hasDefChain_expandRange htr hord hres hvalDefs hpatDefs hoccDefs k
      (expandOnce defs r) h1.1 h1.2.1 h1.2.2 h
    exact hasDefChain_step htr hord hres r hv ih

private theorem hasDefinedDatatype_expandRange_false {defs : DatatypeDefs} {o : Ontology}
    {ltD : IRI → IRI → Prop}
    (hirr : ∀ dt, ¬ ltD dt dt)
    (htr : ∀ a b c, ltD a b → ltD b c → ltD a c)
    (hord : ∀ d b, defs.lookup d = some b → ∀ dt1, DatatypeOccursInDataRange dt1 b → ltD dt1 d)
    (hres : ∀ d, InOWL2DatatypeMap d → defs.lookup d = none)
    (hvalDefs : ∀ d b, defs.lookup d = some b → ValidDataRange datatypeMap b)
    (hpatDefs : ∀ d b, defs.lookup d = some b → PatternsReadableDataRange b)
    (hoccDefs : ∀ d b, defs.lookup d = some b →
      ∀ dt, DatatypeOccursInDataRange dt b → DatatypeOccursIn dt o)
    {k : Nat} (hk : defs.length ≤ k) {r : DataRange}
    (hv : ValidDataRange datatypeMap r) (hp : PatternsReadableDataRange r)
    (ho : ∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) :
    hasDefinedDatatype defs (expandRange defs k r) = false := by
  cases h : hasDefinedDatatype defs (expandRange defs k r) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨xs, hlen, hdef, _, hpw⟩ :=
      hasDefChain_expandRange htr hord hres hvalDefs hpatDefs hoccDefs k r hv hp ho h
    have hnd : xs.Nodup := hpw.imp fun {a b} (hne : ltD b a) (heq : a = b) =>
      hirr a (heq ▸ hne)
    have hsub : ∀ x ∈ xs, x ∈ defs.map Prod.fst :=
      fun x hx => lookup_isSome_iff_mem_keys.mp (hdef x hx)
    have hle := nodup_length_le_of_subset hnd hsub
    rw [hlen, List.length_map] at hle
    omega

/-! ### 3. `isWiderDataRange` on Unfolded and Lowered Data Ranges -/

/-- A `DataRange` whose `.datatype` leaves are all `rdfs:Literal` or in the
    33-datatype OWL 2 datatype map. -/
private def NoDefinedLeaves : DataRange → Prop
  | .datatype d => d = literalDatatype ∨ InOWL2DatatypeMap d
  | .complement r => NoDefinedLeaves r
  | .intersection a b | .union a b => NoDefinedLeaves a ∧ NoDefinedLeaves b
  | .oneOf _ | .restriction _ _ => True

private theorem noDefinedLeaves_of_hasDefined_false {defs : DatatypeDefs} {o : Ontology}
    (hdt : DatatypeRestrictions o)
    (hmem : ∀ d b, defs.lookup d = some b ↔ .datatypeDefinition d b ∈ o) :
    ∀ (r : DataRange),
      hasDefinedDatatype defs r = false →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      NoDefinedLeaves r
  | .datatype d, hnd, ho => by
    rcases hdt.1 d (ho d rfl) with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨body, hm, _⟩⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · have hl := (hmem d body).mpr hm
      simp [hasDefinedDatatype, hl] at hnd
  | .complement r, hnd, ho => noDefinedLeaves_of_hasDefined_false hdt hmem r hnd ho
  | .intersection a b, hnd, ho => by
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at hnd
    exact ⟨noDefinedLeaves_of_hasDefined_false hdt hmem a hnd.1 (fun t h => ho t (Or.inl h)),
      noDefinedLeaves_of_hasDefined_false hdt hmem b hnd.2 (fun t h => ho t (Or.inr h))⟩
  | .union a b, hnd, ho => by
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at hnd
    exact ⟨noDefinedLeaves_of_hasDefined_false hdt hmem a hnd.1 (fun t h => ho t (Or.inl h)),
      noDefinedLeaves_of_hasDefined_false hdt hmem b hnd.2 (fun t h => ho t (Or.inr h))⟩
  | .oneOf _, _, _ => trivial
  | .restriction _ _, _, _ => trivial

private theorem isWiderExactAtom_datatype_of_inMap {t : IRI} (ht : InOWL2DatatypeMap t) :
    isWiderExactAtom (.datatype t) = true := by
  have hall : owl2DatatypeMapIRIs.all (fun x => isWiderExactAtom (.datatype x)) = true := by decide
  exact List.all_eq_true.mp hall t ht

private theorem isWiderExactAtom_datatype_literal :
    isWiderExactAtom (.datatype literalDatatype) = true := by decide

private theorem isWider_restriction_of_valid {t : IRI} {fs : List Facet}
    (ht : InOWL2DatatypeMap t) (hne : fs ≠ [])
    (hfs : ∀ f ∈ fs, ValidLiteral datatypeMap f.bound ∧ datatypeMap.validFacet t f)
    (hpat : ∀ f ∈ fs, PatternsReadableFacet f) :
    isWiderDataRange (.restriction t fs) = true := by
  have hsup : supportedDatatype t = true := (inOWL2DatatypeMap_iff_builtin t).mp ht
  obtain ⟨dt, hfind⟩ := Option.isSome_iff_exists.mp hsup
  have hmem_t : t ∈ owl2DatatypeMapIRIs := ht
  cases dt with
  | boolean =>
    cases fs with
    | nil => exact (hne rfl).elim
    | cons f rest =>
      obtain ⟨_, v, _, happ⟩ := (hfs f (List.mem_cons_self ..)).2
      simp [datatypeMap, applicableFacet, hfind] at happ
  | xmlLiteral =>
    cases fs with
    | nil => exact (hne rfl).elim
    | cons f rest =>
      obtain ⟨_, v, _, happ⟩ := (hfs f (List.mem_cons_self ..)).2
      simp [datatypeMap, applicableFacet, hfind] at happ
  | integer bounds =>
    have hnum : (numericBase t).isSome = true := by
      have hall : owl2DatatypeMapIRIs.all
          (fun x => match findDatatype x with
            | some (.integer _) => (numericBase x).isSome
            | _ => true) = true := by decide
      have h1 := List.all_eq_true.mp hall t hmem_t
      rw [hfind] at h1; exact h1
    simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, Bool.or_eq_true]
    refine Or.inl (Or.inl (Or.inl ?_))
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hnum, fun f hf => ?_⟩
    obtain ⟨_, v, hdec, happ⟩ := (hfs f hf).2
    change decodeLiteral f.bound = some v at hdec
    simp only [datatypeMap, applicableFacet, hfind] at happ
    cases v with
    | number b =>
      simp only [isOrderFacet, ratFacetBounds, hdec]
      cases ho : orderFacet f.name with
      | none => simp [ho] at happ
      | some ord => cases ord <;> rfl
    | _ => exact False.elim happ
  | decimal | rational | real =>
    have hnum : (numericBase t).isSome = true := by
      have hall : owl2DatatypeMapIRIs.all
          (fun x => match findDatatype x with
            | some .decimal | some .rational | some .real => (numericBase x).isSome
            | _ => true) = true := by decide
      have h1 := List.all_eq_true.mp hall t hmem_t
      rw [hfind] at h1; exact h1
    simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, Bool.or_eq_true]
    refine Or.inl (Or.inl (Or.inl ?_))
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hnum, fun f hf => ?_⟩
    obtain ⟨_, v, hdec, happ⟩ := (hfs f hf).2
    change decodeLiteral f.bound = some v at hdec
    simp only [datatypeMap, applicableFacet, hfind] at happ
    cases v with
    | number b =>
      simp only [isOrderFacet, ratFacetBounds, hdec]
      cases ho : orderFacet f.name with
      | none => simp [ho] at happ
      | some ord => cases ord <;> rfl
    | _ => exact False.elim happ
  | float | double | dateTime _ =>
    have hord : isOrderedDatatype t = true := by
      have hall : owl2DatatypeMapIRIs.all
          (fun x => match findDatatype x with
            | some .float | some .double | some (.dateTime _) => isOrderedDatatype x
            | _ => true) = true := by decide
      have h1 := List.all_eq_true.mp hall t hmem_t
      rw [hfind] at h1; exact h1
    simp only [isWiderDataRange, isWiderExactAtom, isOrderedExactAtom, Bool.or_eq_true]
    refine Or.inl (Or.inr ?_)
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hord, fun f hf => ?_⟩
    obtain ⟨_, v, hdec, happ⟩ := (hfs f hf).2
    change decodeLiteral f.bound = some v at hdec
    rw [hdec]
    exact (checkApplicableFacet_iff t f.name v).mpr happ
  | hexBinary | base64Binary =>
    have hbin : (t == xsd "hexBinary" || t == xsd "base64Binary") = true := by
      have hall : owl2DatatypeMapIRIs.all
          (fun x => match findDatatype x with
            | some .hexBinary | some .base64Binary =>
                x == xsd "hexBinary" || x == xsd "base64Binary"
            | _ => true) = true := by decide
      have h1 := List.all_eq_true.mp hall t hmem_t
      rw [hfind] at h1; exact h1
    have hbin5 : (t == xsd "string" || t == rdf "PlainLiteral" || t == xsd "anyURI" ||
        t == xsd "hexBinary" || t == xsd "base64Binary") = true := by
      rcases Bool.or_eq_true_iff.mp hbin with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, Bool.or_eq_true]
    refine Or.inl (Or.inl (Or.inr ?_))
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hbin5, fun f hf => ?_⟩
    obtain ⟨_, v, hdec, happ⟩ := (hfs f hf).2
    change decodeLiteral f.bound = some v at hdec
    simp only [datatypeMap, applicableFacet, hfind] at happ
    cases v with
    | number q =>
      obtain ⟨hden, hnn, hlf⟩ := happ
      simp only [isLenFacet, lenFacetBounds, hdec]
      cases hl : lengthFacet f.name with
      | none => simp [hl] at hlf
      | some lf => cases lf <;> simp [hden, hnn]
    | _ => exact False.elim happ
  | str _ | anyURI =>
    have hlex : isLexicalDatatype t = true := by
      have hall : owl2DatatypeMapIRIs.all
          (fun x => match findDatatype x with
            | some (.str _) | some .anyURI => isLexicalDatatype x
            | _ => true) = true := by decide
      have h1 := List.all_eq_true.mp hall t hmem_t
      rw [hfind] at h1; exact h1
    simp only [isWiderDataRange, isWiderExactAtom, isStringFacetExactAtom, Bool.or_eq_true]
    refine Or.inr ?_
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hlex, fun f hf => ?_⟩
    obtain ⟨_, v, hdec, happ⟩ := (hfs f hf).2
    change decodeLiteral f.bound = some v at hdec
    simp only [isStringFacetSupported, hdec, Bool.and_eq_true]
    refine ⟨(checkApplicableFacet_iff t f.name v).mpr happ, ?_⟩
    by_cases hfp : f.name = xsd "pattern"
    · simp only [hfp, beq_self_eq_true, ↓reduceIte]
      obtain ⟨pat, re, hdec', hparse⟩ := hpat f hf hfp
      rw [hdec] at hdec'; injection hdec' with hv; subst hv
      simp [hparse]
    · simp [beq_false_of_ne hfp]

private theorem isWiderDataRange_of_valid :
    ∀ (r : DataRange),
      ValidDataRange datatypeMap r →
      PatternsReadableDataRange r →
      NoDefinedLeaves r →
      isWiderDataRange r = true
  | .datatype d, _, _, hnd => by
    rcases hnd with rfl | hm
    · exact isWiderExactAtom_datatype_literal
    · exact isWiderExactAtom_datatype_of_inMap hm
  | .complement r, hv, hp, hnd => isWiderDataRange_of_valid r hv hp hnd
  | .intersection a b, ⟨hva, hvb⟩, ⟨hpa, hpb⟩, ⟨hna, hnb⟩ => by
    simp [isWiderDataRange, isWiderDataRange_of_valid a hva hpa hna,
      isWiderDataRange_of_valid b hvb hpb hnb]
  | .union a b, ⟨hva, hvb⟩, ⟨hpa, hpb⟩, ⟨hna, hnb⟩ => by
    simp [isWiderDataRange, isWiderDataRange_of_valid a hva hpa hna,
      isWiderDataRange_of_valid b hvb hpb hnb]
  | .oneOf ls, ⟨_, hls⟩, _, _ => by
    simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, Bool.or_eq_true]
    refine Or.inl (Or.inl (List.all_eq_true.mpr fun l hl => ?_))
    obtain ⟨v, hv⟩ := (hls l hl).2
    change decodeLiteral l = some v at hv
    rw [hv]; rfl
  | .restriction t fs, ⟨ht, hne, hfs⟩, hp, _ =>
    isWider_restriction_of_valid ht hne hfs hp

/-! #### Preservation of `isWiderDataRange` under `lowerSmallRanges` -/

private theorem elim_bool_rec_sub {p : DataRange → Prop} {P : Prop} {b : Bool}
    {f0 : false.Reflects P → Subtype p} {f1 : true.Reflects P → Subtype p} {hb : b.Reflects P}
    (h0 : ∀ h, isWiderDataRange (f0 h).1 = true)
    (h1 : ∀ h, isWiderDataRange (f1 h).1 = true) :
    isWiderDataRange
      (Bool.rec (motive := fun x => x.Reflects P → Subtype p) f0 f1 b hb).1 = true := by
  cases b with
  | false => exact h0 hb
  | true => exact h1 hb

private theorem elim_bool_rec_opt {α : Type} {P : Prop} {b : Bool}
    {f0 : false.Reflects P → Option α} {f1 : true.Reflects P → Option α} {hb : b.Reflects P}
    {x : α} (h : Bool.rec (motive := fun x => x.Reflects P → Option α) f0 f1 b hb = some x)
    {Q : Prop}
    (h0 : ∀ hp, f0 hp = some x → Q) (h1 : ∀ hp, f1 hp = some x → Q) : Q := by
  cases b with
  | false => exact h0 hb h
  | true => exact h1 hb h

private theorem elim_option_getD {α : Type} {Q : α → Prop} {opt : Option α} {d : α}
    (hsome : ∀ x, opt = some x → Q x) (hnone : Q d) : Q (opt.getD d) := by
  cases opt with
  | none => exact hnone
  | some x => exact hsome x rfl

private theorem isWider_oneOf_empty : isWiderDataRange (.oneOf []) = true := by decide
private theorem isWider_oneOf_emptyStr :
    isWiderDataRange (.oneOf [⟨"", xsd "string"⟩]) = true := by decide
private theorem isWider_namePatternRange (p : NamePattern) :
    isWiderDataRange (namePatternRange p) = true := by cases p <;> decide

private theorem isWider_lowerEnumerationRestriction (ls : List Literal) (r : DataRange)
    (hls : ∀ l ∈ ls, (decodeLiteral l).isSome = true) (hr : isWiderDataRange r = true) :
    isWiderDataRange (lowerEnumerationRestriction ls r).1 = true := by
  unfold lowerEnumerationRestriction
  split
  · split
    · simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, List.all_eq_true,
        Bool.or_eq_true]
      exact Or.inl (Or.inl fun l hl => hls l (List.mem_filter.mp hl).1)
    · simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, hr,
        Bool.and_true, Bool.or_eq_true, List.all_eq_true]
      exact Or.inl (Or.inl hls)
  · simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, hr,
      Bool.and_true, Bool.or_eq_true, List.all_eq_true]
    exact Or.inl (Or.inl hls)

private theorem isWider_datatype_of_isStringSubtype {t : IRI} (ht : isStringSubtype t = true) :
    isWiderDataRange (.datatype t) = true := by
  have hsup : supportedDatatype t = true := by
    unfold isStringSubtype at ht
    unfold supportedDatatype
    cases hf : findDatatype t <;> simp [hf] at ht ⊢
  exact isWiderExactAtom_datatype_of_inMap ((inOWL2DatatypeMap_iff_builtin t).mpr hsup)

private theorem isWider_string_of_stringSubtype {t : IRI} {fs : List Facet}
    (ht : isStringSubtype t = true) (h : isWiderDataRange (.restriction t fs) = true) :
    isWiderDataRange (.restriction (xsd "string") fs) = true := by
  have hkind : ∃ kind, findDatatype t = some (.str kind) ∧ kind ≠ .plainLiteral := by
    unfold isStringSubtype at ht
    cases hf : findDatatype t with
    | none => simp [hf] at ht
    | some dt =>
      cases dt with
      | str kind =>
        cases kind <;> simp [hf] at ht
        all_goals exact ⟨_, rfl, by intro h; cases h⟩
      | _ => simp [hf] at ht
  obtain ⟨kind, hfind, hnePlain⟩ := hkind
  have hnotBase : base_isWiderExactAtom (.restriction t fs) = false := by
    have hnotNum : (numericBase t).isSome = false := by
      have hall : owl2DatatypeMapIRIs.all (fun x =>
          if isStringSubtype x then !(numericBase x).isSome else true) = true := by decide
      have hsup : supportedDatatype t = true := by simp [supportedDatatype, hfind]
      have h1 := List.all_eq_true.mp hall t ((inOWL2DatatypeMap_iff_builtin t).mpr hsup)
      simpa [ht] using h1
    have hnot5 : (t == xsd "string" || t == rdf "PlainLiteral" || t == xsd "anyURI" ||
        t == xsd "hexBinary" || t == xsd "base64Binary") = false := by
      have hall : owl2DatatypeMapIRIs.all (fun x =>
          if isStringSubtype x then
            !(x == xsd "string" || x == rdf "PlainLiteral" || x == xsd "anyURI" ||
              x == xsd "hexBinary" || x == xsd "base64Binary")
          else true) = true := by decide
      have hsup : supportedDatatype t = true := by simp [supportedDatatype, hfind]
      have h1 := List.all_eq_true.mp hall t ((inOWL2DatatypeMap_iff_builtin t).mpr hsup)
      simpa [ht] using h1
    simp [base_isWiderExactAtom, hnotNum, hnot5]
  have hnotOrd : isOrderedExactAtom (.restriction t fs) = false := by
    have hall : owl2DatatypeMapIRIs.all (fun x =>
        if isStringSubtype x then !isOrderedDatatype x else true) = true := by decide
    have hsup : supportedDatatype t = true := by simp [supportedDatatype, hfind]
    have h1 := List.all_eq_true.mp hall t ((inOWL2DatatypeMap_iff_builtin t).mpr hsup)
    have ho : isOrderedDatatype t = false := by simpa [ht] using h1
    simp [isOrderedExactAtom, ho]
  simp only [isWiderDataRange, isWiderExactAtom, hnotBase, hnotOrd, Bool.false_or,
    isStringFacetExactAtom, Bool.and_eq_true, List.all_eq_true] at h
  simp only [isWiderDataRange, isWiderExactAtom, isStringFacetExactAtom, Bool.or_eq_true]
  refine Or.inr (Bool.and_eq_true_iff.mpr ⟨by decide, List.all_eq_true.mpr fun f hf => ?_⟩)
  have hsf := h.2 f hf
  simp only [isStringFacetSupported] at hsf ⊢
  cases hdec : decodeLiteral f.bound with
  | none => simp [hdec] at hsf
  | some bound =>
    simp only [hdec, Bool.and_eq_true] at hsf ⊢
    refine ⟨?_, hsf.2⟩
    have hfindStr : findDatatype (xsd "string") = some (.str .string) := rfl
    have hca := hsf.1
    simp only [checkApplicableFacet, hfind, hfindStr] at hca ⊢
    cases kind with
    | plainLiteral => exact (hnePlain rfl).elim
    | _ => cases bound <;> exact hca

private theorem isWider_restriction_mem {t : IRI} {fs : List Facet} {f : Facet}
    (h : isWiderDataRange (.restriction t fs) = true) (hf : f ∈ fs) :
    isWiderDataRange (.restriction t [f]) = true := by
  simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom, isOrderedExactAtom,
    isStringFacetExactAtom, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_singleton] at h ⊢
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (Or.inl ⟨h1, fun _ e => e ▸ h2 f hf⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨h1, fun _ e => e ▸ h2 f hf⟩))
  · exact Or.inl (Or.inr ⟨h1, fun _ e => e ▸ h2 f hf⟩)
  · exact Or.inr ⟨h1, fun _ e => e ▸ h2 f hf⟩

local macro "solve_lowerSmall" h:ident : tactic =>
  `(tactic| (
    conv => lhs; arg 1; arg 1; whnf
    cases compileBaseSolvedRange _ with
    | none => exact $h
    | some solved =>
      dsimp only
      refine elim_bool_rec_sub ?_ ?_
      · intro _
        cases solved with
        | stringInterval iv =>
          dsimp only
          refine elim_bool_rec_sub ?_ ?_
          · intro _; exact $h
          · intro _
            refine elim_bool_rec_sub ?_ ?_
            · intro _; exact isWider_oneOf_empty
            · intro _; exact isWider_oneOf_emptyStr
        | _ => exact $h
      · intro _; exact isWider_oneOf_empty))

local macro "solve_lowerRestriction" h:ident : tactic =>
  `(tactic| (
    conv => lhs; arg 1; arg 1; whnf
    refine elim_bool_rec_sub ?_ ?_
    · intro _; solve_lowerSmall $h
    · intro hsub
      refine elim_bool_rec_sub ?_ ?_
      · intro _; solve_lowerSmall $h
      · intro _
        have hwStr := isWider_string_of_stringSubtype hsub $h
        apply Bool.and_eq_true_iff.mpr
        refine ⟨isWider_datatype_of_isStringSubtype hsub, ?_⟩
        solve_lowerSmall hwStr))

private theorem isWider_lowerSmallRanges :
    ∀ (r : DataRange), isWiderDataRange r = true →
      isWiderDataRange (lowerSmallRanges r).1 = true
  | .datatype _, h => h
  | .oneOf _, h => h
  | .complement r, h => isWider_lowerSmallRanges r h
  | .union a b, h => by
    simp only [isWiderDataRange, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr
      ⟨isWider_lowerSmallRanges a h.1, isWider_lowerSmallRanges b h.2⟩
  | .intersection a b, h => by
    simp only [isWiderDataRange, Bool.and_eq_true] at h
    have ha := isWider_lowerSmallRanges a h.1
    have hb := isWider_lowerSmallRanges b h.2
    unfold lowerSmallRanges
    dsimp only
    generalize (lowerSmallRanges a).1 = a' at ha ⊢
    generalize (lowerSmallRanges b).1 = b' at hb ⊢
    conv => lhs; arg 1; arg 1; whnf
    cases a' with
    | oneOf ls =>
      apply isWider_lowerEnumerationRestriction ls b' _ hb
      simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom,
        isOrderedExactAtom, isStringFacetExactAtom, Bool.or_false, List.all_eq_true] at ha
      exact ha
    | _ =>
      cases b' with
      | oneOf ls =>
        apply isWider_lowerEnumerationRestriction ls _ _ ha
        simp only [isWiderDataRange, isWiderExactAtom, base_isWiderExactAtom,
          isOrderedExactAtom, isStringFacetExactAtom, Bool.or_false, List.all_eq_true] at hb
        exact hb
      | _ => exact Bool.and_eq_true_iff.mpr ⟨ha, hb⟩
  | .restriction t fs, h => by
    unfold lowerSmallRanges
    conv => lhs; arg 1; arg 1; whnf
    refine elim_bool_rec_sub ?_ ?_
    · intro _; solve_lowerRestriction h
    · intro hx
      have hx' : ((t == xsd "string") || isStringSubtype t) = true := hx
      have hdtT : isWiderDataRange (.datatype t) = true := by
        rcases Bool.or_eq_true_iff.mp hx' with heq | hsub
        · rw [beq_iff_eq.mp heq]; decide
        · exact isWider_datatype_of_isStringSubtype hsub
      split
      · rename_i h_any
        refine elim_option_getD (Q := fun r => isWiderDataRange (Subtype.val r) = true) ?_ ?_
        · have hfs : ∀ f ∈ fs, isWiderDataRange (.restriction t [f]) = true :=
            fun f hf => isWider_restriction_mem h hf
          clear h h_any
          induction fs with
          | nil =>
            intro res hres
            conv at hres => lhs; whnf
            injection hres with hres; subst hres
            exact hdtT
          | cons f rest ih =>
            intro res hres
            conv at hres => lhs; whnf
            obtain ⟨head, hhead, hbind⟩ := Option.bind_eq_some_iff.mp hres
            obtain ⟨tail, htail, hresEq⟩ := Option.bind_eq_some_iff.mp hbind
            injection hresEq with hresEq; subst hresEq
            simp only [isWiderDataRange, Bool.and_eq_true]
            refine ⟨?_, ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) tail htail⟩
            have hwf : isWiderDataRange (.restriction t [f]) = true :=
              hfs f (List.mem_cons_self ..)
            conv at hhead => lhs; whnf
            refine elim_bool_rec_opt hhead ?_ ?_
            · intro _ hlen
              cases hnf : isNumericLengthFacet f with
              | false => simp [hnf] at hlen
              | true =>
                simp only [hnf, ↓reduceIte, Option.some.injEq] at hlen
                subst hlen
                solve_lowerRestriction hwf
            · intro _ hpat'
              split at hpat'
              · obtain ⟨np, _, hheadEq⟩ := Option.bind_eq_some_iff.mp hpat'
                injection hheadEq with hheadEq; subst hheadEq
                exact isWider_namePatternRange np.1
              · cases hpat'
        · solve_lowerRestriction h
      · solve_lowerRestriction h

/-! ### 4. Unfolding an Ontology and Normalizing into a `Problem` -/

private def ofOriented : OrientedRole → ObjectProperty
  | (r, false) => .named r
  | (r, true) => .inverse r

private theorem ofOriented_toOriented (r : ObjectProperty) : ofOriented (toOriented r) = r := by
  cases r <;> rfl

private theorem ofOriented_converse (r : OrientedRole) :
    ofOriented (converse r) = (ofOriented r).converse := by
  rcases r with ⟨n, _ | _⟩ <;> rfl

private theorem rolePath_converse {o : Ontology} {r s : ObjectProperty}
    (hp : RolePath o r s) : RolePath o r.converse s.converse := by
  induction hp with
  | refl _ => exact .refl _
  | step hs => exact .step (.conv hs)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem composite_converse {o : Ontology} {r : ObjectProperty}
    (hc : Composite o r) : Composite o r.converse := by
  have hcc : r.converse.converse = r := by cases r <;> rfl
  rcases hc with (rfl | rfl | rfl | rfl) | ⟨rs, hm, hl⟩ | ⟨rs, hm, hl⟩ | hm | hm
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl ⟨rs, hcc.symm ▸ hm, hl⟩))
  · exact Or.inr (Or.inl ⟨rs, hm, hl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hcc.symm ▸ hm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))

private theorem simpleRole_converse {o : Ontology} {r : ObjectProperty}
    (hs : SimpleRole o r) : SimpleRole o r.converse := by
  intro r' hp hc
  have hp' := rolePath_converse hp
  have hr : r.converse.converse = r := by cases r <;> rfl
  rw [hr] at hp'
  exact hs r'.converse hp' (composite_converse hc)

/-- Post-unfolding invariants of a `ClassExpr` coming from `o`. -/
private def UnfoldedClassOK (o : Ontology) : ClassExpr → Prop
  | .named _ | .oneOf _ | .objectValue _ _ => True
  | .complement c | .objectSome _ c | .objectAll _ c => UnfoldedClassOK o c
  | .intersection a b | .union a b => UnfoldedClassOK o a ∧ UnfoldedClassOK o b
  | .objectSelf r => SimpleRole o r
  | .objectMin _ r c | .objectMax _ r c | .objectExact _ r c =>
      SimpleRole o r ∧ UnfoldedClassOK o c
  | .dataSome _ dr | .dataAll _ dr
  | .dataMin _ _ dr | .dataMax _ _ dr | .dataExact _ _ dr =>
      isWiderDataRange dr = true
  | .dataValue _ l => (decodeLiteral l).isSome = true

private theorem unfoldClassExpr_ok {o : Ontology} {defs : DatatypeDefs}
    (hDR : ∀ r, ValidDataRange datatypeMap r → PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ∃ r', unfoldDataRange defs r = some r' ∧ isWiderDataRange r' = true) :
    ∀ (c : ClassExpr),
      ValidClassExpr datatypeMap c →
      PatternsReadableClassExpr c →
      (∀ dt, DatatypeOccursInClassExpr dt c → DatatypeOccursIn dt o) →
      SimpleRolesInClassExpr o c →
      ∃ c', unfoldClassExpr defs c = some c' ∧ UnfoldedClassOK o c'
  | .named _, _, _, _, _ => ⟨_, rfl, trivial⟩
  | .oneOf _, _, _, _, _ => ⟨_, rfl, trivial⟩
  | .objectValue _ _, _, _, _, _ => ⟨_, rfl, trivial⟩
  | .objectSelf _, _, _, _, hs => ⟨_, rfl, hs⟩
  | .complement c, hv, hp, ho, hs => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv hp ho hs
    exact ⟨.complement c', by simp [unfoldClassExpr, hc'], hok⟩
  | .intersection a b, ⟨hva, hvb⟩, ⟨hpa, hpb⟩, ho, ⟨hsa, hsb⟩ => by
    obtain ⟨a', ha', hoka⟩ := unfoldClassExpr_ok hDR a hva hpa (fun dt h => ho dt (Or.inl h)) hsa
    obtain ⟨b', hb', hokb⟩ := unfoldClassExpr_ok hDR b hvb hpb (fun dt h => ho dt (Or.inr h)) hsb
    exact ⟨.intersection a' b', by simp [unfoldClassExpr, ha', hb'], ⟨hoka, hokb⟩⟩
  | .union a b, ⟨hva, hvb⟩, ⟨hpa, hpb⟩, ho, ⟨hsa, hsb⟩ => by
    obtain ⟨a', ha', hoka⟩ := unfoldClassExpr_ok hDR a hva hpa (fun dt h => ho dt (Or.inl h)) hsa
    obtain ⟨b', hb', hokb⟩ := unfoldClassExpr_ok hDR b hvb hpb (fun dt h => ho dt (Or.inr h)) hsb
    exact ⟨.union a' b', by simp [unfoldClassExpr, ha', hb'], ⟨hoka, hokb⟩⟩
  | .objectSome r c, ⟨_, hv⟩, hp, ho, hs => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv hp ho hs
    exact ⟨.objectSome r c', by simp [unfoldClassExpr, hc'], hok⟩
  | .objectAll r c, ⟨_, hv⟩, hp, ho, hs => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv hp ho hs
    exact ⟨.objectAll r c', by simp [unfoldClassExpr, hc'], hok⟩
  | .objectMin n r c, ⟨_, hv⟩, hp, ho, ⟨hsr, hsc⟩ => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv hp ho hsc
    exact ⟨.objectMin n r c', by simp [unfoldClassExpr, hc'], ⟨hsr, hok⟩⟩
  | .objectMax n r c, ⟨_, hv⟩, hp, ho, ⟨hsr, hsc⟩ => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv hp ho hsc
    exact ⟨.objectMax n r c', by simp [unfoldClassExpr, hc'], ⟨hsr, hok⟩⟩
  | .objectExact n r c, ⟨_, hv⟩, hp, ho, ⟨hsr, hsc⟩ => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv hp ho hsc
    exact ⟨.objectExact n r c', by simp [unfoldClassExpr, hc'], ⟨hsr, hok⟩⟩
  | .dataSome dp dr, ⟨_, hv⟩, hp, ho, _ => by
    obtain ⟨dr', hdr', hw⟩ := hDR dr hv hp ho
    exact ⟨.dataSome dp dr', by simp [unfoldClassExpr, hdr'], hw⟩
  | .dataAll dp dr, ⟨_, hv⟩, hp, ho, _ => by
    obtain ⟨dr', hdr', hw⟩ := hDR dr hv hp ho
    exact ⟨.dataAll dp dr', by simp [unfoldClassExpr, hdr'], hw⟩
  | .dataMin n dp dr, ⟨_, hv⟩, hp, ho, _ => by
    obtain ⟨dr', hdr', hw⟩ := hDR dr hv hp ho
    exact ⟨.dataMin n dp dr', by simp [unfoldClassExpr, hdr'], hw⟩
  | .dataMax n dp dr, ⟨_, hv⟩, hp, ho, _ => by
    obtain ⟨dr', hdr', hw⟩ := hDR dr hv hp ho
    exact ⟨.dataMax n dp dr', by simp [unfoldClassExpr, hdr'], hw⟩
  | .dataExact n dp dr, ⟨_, hv⟩, hp, ho, _ => by
    obtain ⟨dr', hdr', hw⟩ := hDR dr hv hp ho
    exact ⟨.dataExact n dp dr', by simp [unfoldClassExpr, hdr'], hw⟩
  | .dataValue dp l, ⟨_, _, ⟨v, hv⟩⟩, _, _, _ => by
    change decodeLiteral l = some v at hv
    exact ⟨.dataValue dp l, rfl, by change (decodeLiteral l).isSome = true; rw [hv]; rfl⟩

private theorem mapM_unfoldClassExpr_ok {o : Ontology} {defs : DatatypeDefs}
    (hDR : ∀ r, ValidDataRange datatypeMap r → PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ∃ r', unfoldDataRange defs r = some r' ∧ isWiderDataRange r' = true) :
    ∀ (cs : List ClassExpr),
      (∀ c ∈ cs, ValidClassExpr datatypeMap c) →
      (∀ c ∈ cs, PatternsReadableClassExpr c) →
      (∀ c ∈ cs, ∀ dt, DatatypeOccursInClassExpr dt c → DatatypeOccursIn dt o) →
      (∀ c ∈ cs, SimpleRolesInClassExpr o c) →
      ∃ cs', cs.mapM (unfoldClassExpr defs) = some cs' ∧ ∀ c' ∈ cs', UnfoldedClassOK o c'
  | [], _, _, _, _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | c :: rest, hv, hp, ho, hs => by
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c (hv c (List.mem_cons_self ..))
      (hp c (List.mem_cons_self ..)) (ho c (List.mem_cons_self ..)) (hs c (List.mem_cons_self ..))
    obtain ⟨rest', hrest', hokr⟩ := mapM_unfoldClassExpr_ok hDR rest
      (fun a ha => hv a (List.mem_cons_of_mem _ ha))
      (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      (fun a ha => ho a (List.mem_cons_of_mem _ ha))
      (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    refine ⟨c' :: rest', by simp [List.mapM_cons, hc', hrest'], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hok
    · exact hokr x hx'

/-- Post-unfolding invariants of a non-`DatatypeDefinition` axiom coming from `o`. -/
private def UnfoldedAxiomOK (o : Ontology) : Axiom → Prop
  | .subClassOf a b => UnfoldedClassOK o a ∧ UnfoldedClassOK o b
  | .equivalentClasses cs | .disjointClasses cs => ∀ c ∈ cs, UnfoldedClassOK o c
  | .disjointUnion h cs => h ≠ thing ∧ h ≠ nothing ∧ ∀ c ∈ cs, UnfoldedClassOK o c
  | .subObjectProperty r s => .subObjectProperty r s ∈ o
  | .subObjectPropertyChain rs s => 2 ≤ rs.length ∧ .subObjectPropertyChain rs s ∈ o
  | .equivalentObjectProperties rs => .equivalentObjectProperties rs ∈ o
  | .disjointObjectProperties rs => ∀ r ∈ rs, SimpleRole o r
  | .inverseObjectProperties r s => .inverseObjectProperties r s ∈ o
  | .objectPropertyDomain _ c | .objectPropertyRange _ c
  | .dataPropertyDomain _ c | .hasKey c _ _ | .classAssertion c _ => UnfoldedClassOK o c
  | .functionalObjectProperty r | .inverseFunctionalObjectProperty r
  | .irreflexiveObjectProperty r | .asymmetricObjectProperty r => SimpleRole o r
  | .symmetricObjectProperty r => .symmetricObjectProperty r ∈ o
  | .transitiveObjectProperty r => .transitiveObjectProperty r ∈ o
  | .dataPropertyRange _ dr => isWiderDataRange dr = true
  | .dataAssertion _ _ l | .negativeDataAssertion _ _ l => (decodeLiteral l).isSome = true
  | .datatypeDefinition _ _ => False
  | .reflexiveObjectProperty _ | .subDataProperty _ _ | .equivalentDataProperties _
  | .disjointDataProperties _ | .functionalDataProperty _ | .sameIndividuals _
  | .differentIndividuals _ | .objectAssertion _ _ _ | .negativeObjectAssertion _ _ _ => True

private theorem unfoldAxiom_ok {o : Ontology} {defs : DatatypeDefs}
    (hDR : ∀ r, ValidDataRange datatypeMap r → PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ∃ r', unfoldDataRange defs r = some r' ∧ isWiderDataRange r' = true)
    (hdu : NoBuiltinDisjointUnion o)
    {ax : Axiom} (hmem : ax ∈ o)
    (hv : ValidAxiom datatypeMap ax) (hp : PatternsReadableAxiom ax)
    (hs : SimpleRolesInAxiom o ax) :
    ∃ opt, unfoldAxiom defs ax = some opt ∧ ∀ ax', opt = some ax' → UnfoldedAxiomOK o ax' := by
  cases ax with
  | datatypeDefinition _ _ => exact ⟨none, rfl, fun _ h => by cases h⟩
  | subClassOf a b =>
    obtain ⟨a', ha', hoka⟩ := unfoldClassExpr_ok hDR a hv.1 hp.1
      (fun dt h => ⟨_, hmem, Or.inl h⟩) hs.1
    obtain ⟨b', hb', hokb⟩ := unfoldClassExpr_ok hDR b hv.2 hp.2
      (fun dt h => ⟨_, hmem, Or.inr h⟩) hs.2
    exact ⟨some (.subClassOf a' b'), by simp [unfoldAxiom, ha', hb'],
      fun _ h => by injection h with h; subst h; exact ⟨hoka, hokb⟩⟩
  | equivalentClasses cs =>
    obtain ⟨cs', hcs', hok⟩ := mapM_unfoldClassExpr_ok hDR cs hv.2 hp
      (fun c hc dt h => ⟨_, hmem, c, hc, h⟩) hs
    exact ⟨some (.equivalentClasses cs'), by simp [unfoldAxiom, hcs'],
      fun _ h => by injection h with h; subst h; exact hok⟩
  | disjointClasses cs =>
    obtain ⟨cs', hcs', hok⟩ := mapM_unfoldClassExpr_ok hDR cs hv.2 hp
      (fun c hc dt h => ⟨_, hmem, c, hc, h⟩) hs
    exact ⟨some (.disjointClasses cs'), by simp [unfoldAxiom, hcs'],
      fun _ h => by injection h with h; subst h; exact hok⟩
  | disjointUnion h cs =>
    obtain ⟨cs', hcs', hok⟩ := mapM_unfoldClassExpr_ok hDR cs hv.2.2 hp
      (fun c hc dt h => ⟨_, hmem, c, hc, h⟩) hs
    have ⟨hT, hN⟩ := hdu h cs hmem
    exact ⟨some (.disjointUnion h cs'), by simp [unfoldAxiom, hcs'],
      fun _ e => by injection e with e; subst e; exact ⟨hT, hN, hok⟩⟩
  | subObjectProperty r s =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hmem⟩
  | subObjectPropertyChain rs s =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact ⟨hv.1, hmem⟩⟩
  | equivalentObjectProperties rs =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hmem⟩
  | disjointObjectProperties rs =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hs⟩
  | inverseObjectProperties r s =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hmem⟩
  | objectPropertyDomain r c =>
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv.2 hp (fun dt h => ⟨_, hmem, h⟩) hs
    exact ⟨some (.objectPropertyDomain r c'), by simp [unfoldAxiom, hc'],
      fun _ e => by injection e with e; subst e; exact hok⟩
  | objectPropertyRange r c =>
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv.2 hp (fun dt h => ⟨_, hmem, h⟩) hs
    exact ⟨some (.objectPropertyRange r c'), by simp [unfoldAxiom, hc'],
      fun _ e => by injection e with e; subst e; exact hok⟩
  | functionalObjectProperty r =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hs⟩
  | inverseFunctionalObjectProperty r =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hs⟩
  | irreflexiveObjectProperty r =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hs⟩
  | asymmetricObjectProperty r =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hs⟩
  | symmetricObjectProperty r =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hmem⟩
  | transitiveObjectProperty r =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; exact hmem⟩
  | dataPropertyDomain dp c =>
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv.2 hp (fun dt h => ⟨_, hmem, h⟩) hs
    exact ⟨some (.dataPropertyDomain dp c'), by simp [unfoldAxiom, hc'],
      fun _ e => by injection e with e; subst e; exact hok⟩
  | dataPropertyRange dp dr =>
    obtain ⟨dr', hdr', hw⟩ := hDR dr hv.2 hp (fun dt h => ⟨_, hmem, h⟩)
    exact ⟨some (.dataPropertyRange dp dr'), by simp [unfoldAxiom, hdr'],
      fun _ e => by injection e with e; subst e; exact hw⟩
  | hasKey c rs ds =>
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv.1 hp (fun dt h => ⟨_, hmem, h⟩) hs
    exact ⟨some (.hasKey c' rs ds), by simp [unfoldAxiom, hc'],
      fun _ e => by injection e with e; subst e; exact hok⟩
  | classAssertion c a =>
    obtain ⟨c', hc', hok⟩ := unfoldClassExpr_ok hDR c hv.1 hp (fun dt h => ⟨_, hmem, h⟩) hs
    exact ⟨some (.classAssertion c' a), by simp [unfoldAxiom, hc'],
      fun _ e => by injection e with e; subst e; exact hok⟩
  | dataAssertion dp a l =>
    obtain ⟨v, hdec⟩ := hv.2.2.2
    change decodeLiteral l = some v at hdec
    exact ⟨some _, rfl, fun _ e => by
      injection e with e; subst e; change (decodeLiteral l).isSome = true; rw [hdec]; rfl⟩
  | negativeDataAssertion dp a l =>
    obtain ⟨v, hdec⟩ := hv.2.2.2
    change decodeLiteral l = some v at hdec
    exact ⟨some _, rfl, fun _ e => by
      injection e with e; subst e; change (decodeLiteral l).isSome = true; rw [hdec]; rfl⟩
  | reflexiveObjectProperty _ | subDataProperty _ _ | equivalentDataProperties _
  | disjointDataProperties _ | functionalDataProperty _ | sameIndividuals _
  | differentIndividuals _ | objectAssertion _ _ _ | negativeObjectAssertion _ _ _ =>
    exact ⟨some _, rfl, fun _ e => by injection e with e; subst e; trivial⟩

private theorem mapM_unfoldAxiom_ok {o : Ontology} {defs : DatatypeDefs}
    (hDR : ∀ r, ValidDataRange datatypeMap r → PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ∃ r', unfoldDataRange defs r = some r' ∧ isWiderDataRange r' = true)
    (hdu : NoBuiltinDisjointUnion o)
    (hv : StructurallyValid datatypeMap o) (hp : PatternsReadable o)
    (hs : SimpleRoleRestrictions o) :
    ∀ (xs : Ontology), (∀ ax ∈ xs, ax ∈ o) →
      ∃ opts, xs.mapM (unfoldAxiom defs) = some opts ∧
        ∀ ax' ∈ opts.filterMap id, UnfoldedAxiomOK o ax'
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | ax :: rest, hsub => by
    have hmem : ax ∈ o := hsub ax (List.mem_cons_self ..)
    obtain ⟨opt, hopt, hok⟩ := unfoldAxiom_ok hDR hdu hmem (hv ax hmem) (hp ax hmem) (hs ax hmem)
    obtain ⟨opts, hopts, hokr⟩ := mapM_unfoldAxiom_ok hDR hdu hv hp hs rest
      (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
    refine ⟨opt :: opts, by simp [List.mapM_cons, hopt, hopts], fun ax' hax' => ?_⟩
    rcases opt with _ | a
    · exact hokr ax' (by simpa [List.filterMap_cons] using hax')
    · simp only [List.filterMap_cons, id_eq, List.mem_cons] at hax'
      rcases hax' with rfl | hm'
      · exact hok ax' rfl
      · exact hokr ax' hm'

/-! ### 5. Normalized `Problem` Invariants (`ProblemOK`) -/

private theorem Concept.dual_coreClasses : ∀ c : Concept, c.dual.coreClasses = c.coreClasses
  | .top | .bottom | .lit _ _ | .nom _ _ | .self _ _
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _ | .dataMax _ _ _ => rfl
  | .dataMin n _ _ => by cases n <;> rfl
  | .conj a b | .disj a b => by
      simp [Concept.dual, Concept.coreClasses, dual_coreClasses a, dual_coreClasses b]
  | .some _ c | .all _ c => by
      simp [Concept.dual, Concept.coreClasses, dual_coreClasses c]
  | .min n _ c => by cases n <;> simp [Concept.dual, Concept.coreClasses]
  | .max _ _ c => rfl

private theorem Concept.dual_dataLiteralsOf :
    ∀ c : Concept, c.dual.dataLiteralsOf = c.dataLiteralsOf
  | .top | .bottom | .lit _ _ | .nom _ _ | .self _ _
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _ | .dataMax _ _ _ => rfl
  | .dataMin n _ _ => by cases n <;> rfl
  | .conj a b | .disj a b => by
      simp [Concept.dual, Concept.dataLiteralsOf, dual_dataLiteralsOf a, dual_dataLiteralsOf b]
  | .some _ c | .all _ c => by
      simp [Concept.dual, Concept.dataLiteralsOf, dual_dataLiteralsOf c]
  | .min n _ c => by cases n <;> simp [Concept.dual, Concept.dataLiteralsOf]
  | .max _ _ c => rfl

private theorem Concept.dual_dataRangesOf_wider :
    ∀ c : Concept, (∀ d ∈ c.dataRangesOf, isWiderDataRange d = true) →
      ∀ d ∈ c.dual.dataRangesOf, isWiderDataRange d = true
  | .top, _, _, h | .bottom, _, _, h | .lit _ _, _, _, h | .nom _ _, _, _, h
  | .self _ _, _, _, h | .dataValue _ _ _, _, _, h => nomatch h
  | .dataSome _ _, h, d, hd | .dataAll _ _, h, d, hd => by
      simp only [Concept.dual, Concept.dataRangesOf, List.mem_singleton] at hd
      subst hd
      dsimp only [isWiderDataRange]
      exact h _ (by simp [Concept.dataRangesOf])
  | .dataMin n _ _, h, d, hd => by
      cases n with
      | zero =>
        simp only [Concept.dual, Concept.dataRangesOf, List.nil_append, List.mem_singleton] at hd
        subst hd; exact h _ (List.mem_singleton_self _)
      | succ k =>
        simp only [Concept.dual, Concept.dataRangesOf, List.mem_singleton] at hd
        subst hd; exact h _ (List.mem_singleton_self _)
  | .dataMax _ _ _, h, d, hd => by
      simp only [Concept.dual, Concept.dataRangesOf, List.mem_singleton] at hd
      subst hd
      exact h _ (List.mem_singleton_self _)
  | .conj a b, h, d, hd | .disj a b, h, d, hd => by
      simp only [Concept.dual, Concept.dataRangesOf, List.mem_append] at hd
      rcases hd with ha | hb
      · exact dual_dataRangesOf_wider a
          (fun x hx => h x (List.mem_append_left _ hx)) d ha
      · exact dual_dataRangesOf_wider b
          (fun x hx => h x (List.mem_append_right _ hx)) d hb
  | .some _ c, h, d, hd | .all _ c, h, d, hd =>
      dual_dataRangesOf_wider c h d hd
  | .min n _ c, h, d, hd => by
      cases n with
      | zero =>
        simp only [Concept.dual, Concept.dataRangesOf, List.nil_append] at hd
        exact h d hd
      | succ k => exact h d hd
  | .max _ _ c, h, d, hd => h d hd

private theorem Concept.dual_countedRoles :
    ∀ c : Concept, ∀ r ∈ c.dual.countedRoles, r ∈ c.countedRoles
  | .top | .bottom | .lit _ _ | .nom _ _ | .dataSome _ _ | .dataAll _ _
  | .dataValue _ _ _ | .dataMax _ _ _ | .self _ _ => fun _ h => h
  | .dataMin n _ _ => fun _ h => by cases n <;> exact h
  | .conj a b | .disj a b => fun r hr => by
      simp only [Concept.dual, Concept.countedRoles, List.mem_append] at hr ⊢
      exact hr.elim (Or.inl ∘ dual_countedRoles a r) (Or.inr ∘ dual_countedRoles b r)
  | .some _ c | .all _ c => fun r hr => dual_countedRoles c r hr
  | .min n _ c => fun r hr => by
      cases n with
      | zero =>
        simp only [Concept.dual, Concept.countedRoles, List.nil_append] at hr
        exact hr
      | succ k => exact hr
  | .max _ _ c => fun r hr => hr

private abbrev PureNomConcept (c : Concept) : Prop :=
  c.coreClasses = true ∧
  c.dataLiteralsOf = [] ∧
  c.dataRangesOf = [] ∧
  c.countedRoles = []

private theorem pureNomConcept_disj {a b : Concept} (ha : PureNomConcept a) (hb : PureNomConcept b) :
    PureNomConcept (.disj a b) := by
  simp [PureNomConcept, Concept.coreClasses, Concept.dataLiteralsOf,
    Concept.dataRangesOf, Concept.countedRoles, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

private theorem disjPairs_pureNom :
    ∀ cs : List Concept, (∀ c ∈ cs, PureNomConcept c) →
      ∀ c ∈ Concept.disjPairs cs, PureNomConcept c
  | [], _, _, h => nomatch h
  | [a], hcs, c, hc => hcs c (by simpa [Concept.disjPairs] using hc)
  | a :: b :: rest, hcs, c, hc => by
    simp only [Concept.disjPairs, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact pureNomConcept_disj (hcs a (by simp)) (hcs b (by simp))
    · exact disjPairs_pureNom rest (fun x hx => hcs x (by simp [hx])) c hrest

private theorem foldl_disj_pureNom :
    ∀ (cs : List Concept) (acc : Concept),
      PureNomConcept acc → (∀ c ∈ cs, PureNomConcept c) →
      PureNomConcept (cs.foldl .disj acc)
  | [], _, hacc, _ => hacc
  | c :: rest, acc, hacc, hcs =>
    foldl_disj_pureNom rest (.disj acc c)
      (pureNomConcept_disj hacc (hcs c (by simp)))
      (fun x hx => hcs x (by simp [hx]))

private theorem disjBalancedAux_pureNom :
    ∀ (fuel : Nat) (cs : List Concept),
      (∀ c ∈ cs, PureNomConcept c) → PureNomConcept (Concept.disjBalancedAux fuel cs)
  | _, [], _ => by
    simp [PureNomConcept, Concept.disjBalancedAux, Concept.coreClasses,
      Concept.dataLiteralsOf, Concept.dataRangesOf, Concept.countedRoles]
  | _, [c], hcs => by simpa [Concept.disjBalancedAux] using hcs c (by simp)
  | 0, c :: c2 :: rest, hcs => by
    simp only [Concept.disjBalancedAux]
    exact foldl_disj_pureNom (c2 :: rest) c (hcs c (by simp)) (fun x hx => hcs x (by simp [hx]))
  | fuel + 1, c :: c2 :: rest, hcs => by
    simp only [Concept.disjBalancedAux]
    exact disjBalancedAux_pureNom fuel (Concept.disjPairs (c :: c2 :: rest))
      (disjPairs_pureNom (c :: c2 :: rest) hcs)

private theorem oneOfRight_pureNom (inds : List Individual) : PureNomConcept (Concept.oneOfRight inds) := by
  induction inds with
  | nil => simp [PureNomConcept, Concept.oneOfRight, Concept.coreClasses,
      Concept.dataLiteralsOf, Concept.dataRangesOf, Concept.countedRoles]
  | cons a rest ih =>
    cases rest with
    | nil => simp [PureNomConcept, Concept.oneOfRight, Concept.coreClasses,
        Concept.dataLiteralsOf, Concept.dataRangesOf, Concept.countedRoles]
    | cons b tl =>
      exact pureNomConcept_disj
        (by simp [PureNomConcept, Concept.coreClasses, Concept.dataLiteralsOf,
          Concept.dataRangesOf, Concept.countedRoles])
        ih

private theorem Concept.oneOf_ok (inds : List Individual) :
    (Concept.oneOf inds).coreClasses = true ∧
    (Concept.oneOf inds).dataLiteralsOf = [] ∧
    (Concept.oneOf inds).dataRangesOf = [] ∧
    (Concept.oneOf inds).countedRoles = [] := by
  unfold Concept.oneOf
  split
  · exact oneOfRight_pureNom inds
  · exact disjBalancedAux_pureNom inds.length (inds.map fun a => .nom a true) fun c hc => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      simp [PureNomConcept, Concept.coreClasses, Concept.dataLiteralsOf,
        Concept.dataRangesOf, Concept.countedRoles]

private def ConceptOK (o : Ontology) (c : Concept) : Prop :=
  c.coreClasses = true ∧
  (∀ l ∈ c.dataLiteralsOf, (decodeLiteral l).isSome = true) ∧
  (∀ d ∈ c.dataRangesOf, isWiderDataRange d = true) ∧
  (∀ r ∈ c.countedRoles, SimpleRole o (ofOriented r))

private theorem conceptOK_top (o : Ontology) : ConceptOK o .top :=
  ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem conceptOK_bottom (o : Ontology) : ConceptOK o .bottom :=
  ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem normClassExpr_ok {o : Ontology} :
    ∀ (c : ClassExpr), UnfoldedClassOK o c → ConceptOK o (normClassExpr c)
  | .named s, _ => by
    unfold normClassExpr
    by_cases hT : s = thing
    · subst hT; simp [ConceptOK, Concept.coreClasses, Concept.dataLiteralsOf,
        Concept.dataRangesOf, Concept.countedRoles]
    · by_cases hN : s = nothing
      · subst hN
        have hNT : (nothing == thing) = false := by decide
        simp [hNT, ConceptOK, Concept.coreClasses, Concept.dataLiteralsOf,
          Concept.dataRangesOf, Concept.countedRoles]
      · have hbT : (s == thing) = false := beq_false_of_ne hT
        have hbN : (s == nothing) = false := beq_false_of_ne hN
        simp [hbT, hbN, ConceptOK, Concept.coreClasses, isCoreClassIRI, hT, hN,
          Concept.dataLiteralsOf, Concept.dataRangesOf, Concept.countedRoles]
  | .complement c, h => by
    obtain ⟨hc, hl, hd, hr⟩ := normClassExpr_ok c h
    exact ⟨by simp only [normClassExpr]; rw [Concept.dual_coreClasses]; exact hc,
      fun l hlm => hl l (by
        simp only [normClassExpr] at hlm; rwa [Concept.dual_dataLiteralsOf] at hlm),
      Concept.dual_dataRangesOf_wider _ hd,
      fun r hrm => hr r (Concept.dual_countedRoles _ r hrm)⟩
  | .intersection a b, ⟨ha, hb⟩ | .union a b, ⟨ha, hb⟩ => by
    obtain ⟨hca, hla, hda, hra⟩ := normClassExpr_ok a ha
    obtain ⟨hcb, hlb, hdb, hrb⟩ := normClassExpr_ok b hb
    refine ⟨by simp [normClassExpr, Concept.coreClasses, hca, hcb],
      fun l hl => ?_, fun d hd => ?_, fun r hr => ?_⟩
    · exact (List.mem_append.mp hl).elim (hla l) (hlb l)
    · exact (List.mem_append.mp hd).elim (hda d) (hdb d)
    · exact (List.mem_append.mp hr).elim (hra r) (hrb r)
  | .oneOf inds, _ => by
    have ⟨h1, h2, h3, h4⟩ := Concept.oneOf_ok inds
    exact ⟨h1, (fun _ hl => by simp only [normClassExpr] at hl; rw [h2] at hl; cases hl),
      (fun _ hd => by simp only [normClassExpr] at hd; rw [h3] at hd; cases hd),
      (fun _ hr => by simp only [normClassExpr] at hr; rw [h4] at hr; cases hr)⟩
  | .objectSome _ c, h | .objectAll _ c, h => normClassExpr_ok c h
  | .objectValue _ _, _ =>
    ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | .objectSelf r, hs =>
    ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
      fun x hx => by
        simp only [normClassExpr, Concept.countedRoles, List.mem_singleton] at hx
        subst hx; rw [ofOriented_toOriented]; exact hs⟩
  | .objectMin _ r c, ⟨hsr, hsc⟩ | .objectMax _ r c, ⟨hsr, hsc⟩ => by
    obtain ⟨hc, hl, hd, hr⟩ := normClassExpr_ok c hsc
    refine ⟨hc, hl, hd, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [ofOriented_toOriented]; exact hsr
    · exact hr x hx'
  | .objectExact _ r c, ⟨hsr, hsc⟩ => by
    obtain ⟨hc, hl, hd, hr⟩ := normClassExpr_ok c hsc
    refine ⟨by simp [normClassExpr, Concept.exact, Concept.coreClasses, hc],
      fun l hl' => (List.mem_append.mp hl').elim (hl l) (hl l),
      fun d hd' => (List.mem_append.mp hd').elim (hd d) (hd d),
      fun x hx => ?_⟩
    simp only [normClassExpr, Concept.exact, Concept.countedRoles, List.mem_append,
      List.mem_cons] at hx
    rcases hx with (rfl | hx') | (rfl | hx')
    · rw [ofOriented_toOriented]; exact hsr
    · exact hr x hx'
    · rw [ofOriented_toOriented]; exact hsr
    · exact hr x hx'
  | .dataSome _ dr, hw | .dataAll _ dr, hw
  | .dataMin _ _ dr, hw | .dataMax _ _ dr, hw =>
    ⟨rfl, (fun _ h => nomatch h),
      (fun d hd => by
        simp only [normClassExpr, Concept.dataRangesOf, List.mem_singleton] at hd
        subst hd; exact isWider_lowerSmallRanges dr hw),
      (fun _ h => nomatch h)⟩
  | .dataExact _ _ dr, hw =>
    ⟨rfl, (fun _ h => nomatch h),
      (fun d hd => by
        simp only [normClassExpr, Concept.dataExact, Concept.dataRangesOf, List.mem_append,
          List.mem_singleton] at hd
        rcases hd with rfl | rfl <;> exact isWider_lowerSmallRanges dr hw),
      (fun _ h => nomatch h)⟩
  | .dataValue _ l, hl =>
    ⟨rfl,
      (fun x hx => by
        simp only [normClassExpr, Concept.dataLiteralsOf, List.mem_singleton] at hx
        subst hx; exact hl),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem uniteConcepts_ok {o : Ontology} :
    ∀ (cs : List Concept), (∀ c ∈ cs, ConceptOK o c) → ConceptOK o (uniteConcepts cs)
  | [], _ => conceptOK_bottom o
  | c :: rest, h => by
    obtain ⟨hc, hl, hd, hr⟩ := h c (List.mem_cons_self ..)
    obtain ⟨hcr, hlr, hdr, hrr⟩ :=
      uniteConcepts_ok rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨by change (Concept.disj c (uniteConcepts rest)).coreClasses = true
              simp [Concept.coreClasses, hc, hcr],
      fun l hm => (List.mem_append.mp hm).elim (hl l) (hlr l),
      fun d hm => (List.mem_append.mp hm).elim (hd d) (hdr d),
      fun r hm => (List.mem_append.mp hm).elim (hr r) (hrr r)⟩

private theorem allPairs_mem {α : Type} {xs : List α} {a b : α} (h : (a, b) ∈ allPairs xs) :
    a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => simp [allPairs] at h
  | cons x rest ih =>
    simp only [allPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, he⟩ | h'
    · injection he with h1 h2; subst h1 h2
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h').1, List.mem_cons_of_mem _ (ih h').2⟩

/-- Origin of a normalized `Chain` inside `p.chains`. -/
private def ChainOrigin (o : Ontology) (c : Chain) : Prop :=
  2 ≤ c.body.length ∧
  ((∃ rs s, .subObjectPropertyChain rs s ∈ o ∧ 2 ≤ rs.length ∧ c = normalizeChain rs s) ∨
   (∃ rn, (.transitiveObjectProperty (.named rn) ∈ o ∨
           .transitiveObjectProperty (.inverse rn) ∈ o) ∧
          c = RoleChains.Chain.named [rn, rn] rn))

/-- Invariants maintained across `addAxiom` during `normalize o'`. -/
private structure ProblemOK (o : Ontology) (p : Problem) : Prop where
  root : p.root = .top
  tbox : ∀ q ∈ p.tbox, ConceptOK o q.sub ∧ ConceptOK o q.sup
  keys : ∀ k ∈ p.keys, ConceptOK o k.cls
  classAssertions : ∀ ac ∈ p.classAssertions, ConceptOK o ac.2
  dataRanges : ∀ rd ∈ p.dataRanges, isWiderDataRange rd.2 = true
  dataAssertions : ∀ dal ∈ p.dataAssertions, (decodeLiteral dal.2.2).isSome = true
  negDataAssertions : ∀ dal ∈ p.negDataAssertions, (decodeLiteral dal.2.2).isSome = true
  irreflexive : ∀ rn ∈ p.chars.irreflexive, SimpleRole o (.named rn)
  asymmetric : ∀ rn ∈ p.chars.asymmetric, SimpleRole o (.named rn)
  disjoint : ∀ rs ∈ p.chars.disjoint,
    SimpleRole o (ofOriented rs.1) ∧ SimpleRole o (ofOriented rs.2)
  rules : ∀ rs ∈ p.rules, RoleStep o (ofOriented rs.1) (ofOriented rs.2)
  chains : ∀ c ∈ p.chains, ChainOrigin o c

private theorem problemOK_empty (o : Ontology) : ProblemOK o {} :=
  ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem simpleRole_named_of_objProp {o : Ontology} {r : ObjectProperty}
    (hs : SimpleRole o r) : SimpleRole o (.named (objPropName r)) := by
  cases r with
  | named rn => exact hs
  | inverse rn => exact simpleRole_converse hs

private theorem addAxiom_ok {o : Ontology} {p : Problem} (hp : ProblemOK o p)
    {ax : Axiom} (hax : UnfoldedAxiomOK o ax) :
    ∃ p', addAxiom p ax = some p' ∧ ProblemOK o p' := by
  cases ax with
  | datatypeDefinition _ _ => exact hax.elim
  | subClassOf a b =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨normClassExpr_ok a hax.1, normClassExpr_ok b hax.2⟩
    · exact hp.tbox q hq'
  | equivalentClasses cs =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_append.mp hq with hnew | hold
    · obtain ⟨⟨na, nb⟩, hpab, hq'⟩ := List.mem_flatMap.mp hnew
      have ⟨ha, hb⟩ := allPairs_mem hpab
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl
      · exact ⟨normClassExpr_ok a (hax a ha'), normClassExpr_ok b (hax b hb')⟩
      · exact ⟨normClassExpr_ok b (hax b hb'), normClassExpr_ok a (hax a ha')⟩
    · exact hp.tbox q hold
  | disjointClasses cs =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_append.mp hq with hnew | hold
    · obtain ⟨⟨na, nb⟩, hpab, rfl⟩ := List.mem_map.mp hnew
      have ⟨ha, hb⟩ := allPairs_mem hpab
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
      obtain ⟨hca, hla, hda, hra⟩ := normClassExpr_ok a (hax a ha')
      obtain ⟨hcb, hlb, hdb, hrb⟩ := normClassExpr_ok b (hax b hb')
      refine ⟨⟨by simp [Concept.coreClasses, hca, hcb],
        fun l hl => (List.mem_append.mp hl).elim (hla l) (hlb l),
        fun d hd => (List.mem_append.mp hd).elim (hda d) (hdb d),
        fun r hr => (List.mem_append.mp hr).elim (hra r) (hrb r)⟩,
        conceptOK_bottom o⟩
    · exact hp.tbox q hold
  | disjointUnion h cs =>
    have hlitOK : ConceptOK o (normClassExpr (.named h)) := by
      rw [show normClassExpr (.named h) = .lit h true by simp [normClassExpr, hax.1, hax.2.1]]
      exact ⟨by simp [Concept.coreClasses, isCoreClassIRI, hax.1, hax.2.1],
        (fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    have hncsOK : ∀ nc ∈ cs.map normClassExpr, ConceptOK o nc := by
      intro nc hnc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hnc
      exact normClassExpr_ok c (hax.2.2 c hc)
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with ((rfl | hsub) | hdisj) | hold
    · exact ⟨hlitOK, uniteConcepts_ok (cs.map normClassExpr) hncsOK⟩
    · obtain ⟨nc, hnc, rfl⟩ := List.mem_map.mp hsub
      exact ⟨hncsOK nc hnc, hlitOK⟩
    · obtain ⟨⟨na, nb⟩, hpab, rfl⟩ := List.mem_map.mp hdisj
      have ⟨ha, hb⟩ := allPairs_mem hpab
      obtain ⟨hca, hla, hda, hra⟩ := hncsOK na ha
      obtain ⟨hcb, hlb, hdb, hrb⟩ := hncsOK nb hb
      refine ⟨⟨by simp [Concept.coreClasses, hca, hcb],
        fun l hl => (List.mem_append.mp hl).elim (hla l) (hlb l),
        fun d hd => (List.mem_append.mp hd).elim (hda d) (hdb d),
        fun r hr => (List.mem_append.mp hr).elim (hra r) (hrb r)⟩,
        conceptOK_bottom o⟩
    · exact hp.tbox q hold
  | subObjectProperty r s =>
    simp only [addAxiom]
    split
    · exact ⟨p, rfl, hp⟩
    · refine ⟨_, rfl, { hp with rules := fun e he => ?_ }⟩
      rcases List.mem_cons.mp he with rfl | he'
      · rw [ofOriented_toOriented, ofOriented_toOriented]
        exact .sub hax
      · exact hp.rules e he'
  | subObjectPropertyChain rs s =>
    have hnotLt : ¬ rs.length < 2 := Nat.not_lt.mpr hax.1
    refine ⟨{ p with chains := normalizeChain rs s :: p.chains },
      by simp only [addAxiom, ite_eq_right hnotLt], { hp with chains := fun c hc => ?_ }⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine ⟨?_, Or.inl ⟨rs, s, hax.2, hax.1, rfl⟩⟩
      cases s with
      | named rn => simpa [normalizeChain] using hax.1
      | inverse rn => simpa [normalizeChain, flipWord] using hax.1
    · exact hp.chains c hc'
  | equivalentObjectProperties rs =>
    refine ⟨_, rfl, { hp with rules := fun e he => ?_ }⟩
    rcases List.mem_append.mp he with hnew | hold
    · obtain ⟨⟨r, s⟩, hprs, he'⟩ := List.mem_flatMap.mp hnew
      have ⟨hr, hs⟩ := allPairs_mem hprs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl
      · rw [ofOriented_toOriented, ofOriented_toOriented]; exact .equiv hax hr hs
      · rw [ofOriented_toOriented, ofOriented_toOriented]; exact .equiv hax hs hr
    · exact hp.rules e hold
  | disjointObjectProperties rs =>
    refine ⟨_, rfl, { hp with disjoint := fun e he => ?_ }⟩
    rcases List.mem_append.mp he with hnew | hold
    · obtain ⟨⟨r, s⟩, hprs, rfl⟩ := List.mem_map.mp hnew
      have ⟨hr, hs⟩ := allPairs_mem hprs
      rw [ofOriented_toOriented, ofOriented_toOriented]
      exact ⟨hax r hr, hax s hs⟩
    · exact hp.disjoint e hold
  | inverseObjectProperties r s =>
    refine ⟨_, rfl, { hp with rules := fun e he => ?_ }⟩
    rcases List.mem_cons.mp he with rfl | he'
    · rw [ofOriented_toOriented, ofOriented_toOriented]; exact .invLR hax
    · rcases List.mem_cons.mp he' with rfl | he''
      · rw [ofOriented_toOriented, ofOriented_toOriented]; exact .invRL hax
      · exact hp.rules e he''
  | objectPropertyDomain r c =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨conceptOK_top o, normClassExpr_ok c hax⟩
    · exact hp.tbox q hq'
  | objectPropertyRange r c =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨conceptOK_top o, normClassExpr_ok c hax⟩
    · exact hp.tbox q hq'
  | functionalObjectProperty r =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨conceptOK_top o,
        ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
          fun x hx => by
            simp only [Concept.countedRoles, List.mem_singleton] at hx
            subst hx; rw [ofOriented_toOriented]; exact hax⟩⟩
    · exact hp.tbox q hq'
  | inverseFunctionalObjectProperty r =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨conceptOK_top o,
        ⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
          fun x hx => by
            simp only [Concept.countedRoles, List.mem_singleton] at hx
            subst hx; rw [ofOriented_toOriented]; exact simpleRole_converse hax⟩⟩
    · exact hp.tbox q hq'
  | irreflexiveObjectProperty r =>
    refine ⟨_, rfl, { hp with irreflexive := fun rn hrn => ?_ }⟩
    rcases List.mem_cons.mp hrn with rfl | hrn'
    · exact simpleRole_named_of_objProp hax
    · exact hp.irreflexive rn hrn'
  | symmetricObjectProperty r =>
    refine ⟨_, rfl, { hp with rules := fun e he => ?_ }⟩
    rcases List.mem_cons.mp he with rfl | he'
    · cases r with
      | named rn => exact .conv (.symm hax)
      | inverse rn => exact .symm hax
    · exact hp.rules e he'
  | asymmetricObjectProperty r =>
    refine ⟨_, rfl, { hp with asymmetric := fun rn hrn => ?_ }⟩
    rcases List.mem_cons.mp hrn with rfl | hrn'
    · exact simpleRole_named_of_objProp hax
    · exact hp.asymmetric rn hrn'
  | transitiveObjectProperty r =>
    refine ⟨_, rfl, { hp with chains := fun c hc => ?_ }⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · refine ⟨Nat.le_refl 2, Or.inr ⟨objPropName r, ?_, rfl⟩⟩
      cases r with
      | named rn => exact Or.inl hax
      | inverse rn => exact Or.inr hax
    · exact hp.chains c hc'
  | dataPropertyDomain dp c =>
    refine ⟨_, rfl, { hp with tbox := fun q hq => ?_ }⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨⟨rfl, (fun _ h => nomatch h),
          (fun d hd => by
            simp only [Concept.dataRangesOf, List.mem_singleton] at hd
            subst hd; exact isWiderExactAtom_datatype_literal),
          (fun _ h => nomatch h)⟩,
        normClassExpr_ok c hax⟩
    · exact hp.tbox q hq'
  | dataPropertyRange dp dr =>
    refine ⟨_, rfl, { hp with dataRanges := fun rd hrd => ?_ }⟩
    rcases List.mem_cons.mp hrd with rfl | hrd'
    · exact isWider_lowerSmallRanges dr hax
    · exact hp.dataRanges rd hrd'
  | hasKey c rs ds =>
    refine ⟨_, rfl, { hp with keys := fun k hk => ?_ }⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact normClassExpr_ok c hax
    · exact hp.keys k hk'
  | classAssertion c a =>
    refine ⟨_, rfl, { hp with classAssertions := fun ac hac => ?_ }⟩
    rcases List.mem_cons.mp hac with rfl | hac'
    · exact normClassExpr_ok c hax
    · exact hp.classAssertions ac hac'
  | dataAssertion dp a l =>
    refine ⟨_, rfl, { hp with dataAssertions := fun dal hdal => ?_ }⟩
    rcases List.mem_cons.mp hdal with rfl | hdal'
    · exact hax
    · exact hp.dataAssertions dal hdal'
  | negativeDataAssertion dp a l =>
    refine ⟨_, rfl, { hp with negDataAssertions := fun dal hdal => ?_ }⟩
    rcases List.mem_cons.mp hdal with rfl | hdal'
    · exact hax
    · exact hp.negDataAssertions dal hdal'
  | subDataProperty _ _ =>
    simp only [addAxiom]
    split
    · exact ⟨p, rfl, hp⟩
    · exact ⟨_, rfl, ⟨hp.root, hp.tbox, hp.keys, hp.classAssertions, hp.dataRanges,
        hp.dataAssertions, hp.negDataAssertions, hp.irreflexive, hp.asymmetric,
        hp.disjoint, hp.rules, hp.chains⟩⟩
  | objectAssertion r _ _ =>
    cases r <;> exact ⟨_, rfl, ⟨hp.root, hp.tbox, hp.keys, hp.classAssertions, hp.dataRanges,
      hp.dataAssertions, hp.negDataAssertions, hp.irreflexive, hp.asymmetric,
      hp.disjoint, hp.rules, hp.chains⟩⟩
  | negativeObjectAssertion r _ _ =>
    cases r <;> exact ⟨_, rfl, ⟨hp.root, hp.tbox, hp.keys, hp.classAssertions, hp.dataRanges,
      hp.dataAssertions, hp.negDataAssertions, hp.irreflexive, hp.asymmetric,
      hp.disjoint, hp.rules, hp.chains⟩⟩
  | reflexiveObjectProperty _ | equivalentDataProperties _ | disjointDataProperties _
  | functionalDataProperty _ | sameIndividuals _ | differentIndividuals _ =>
    exact ⟨_, rfl, ⟨hp.root, hp.tbox, hp.keys, hp.classAssertions, hp.dataRanges,
      hp.dataAssertions, hp.negDataAssertions, hp.irreflexive, hp.asymmetric,
      hp.disjoint, hp.rules, hp.chains⟩⟩

private theorem foldlM_addAxiom_ok {o : Ontology} :
    ∀ (xs : Ontology) {acc : Problem},
      ProblemOK o acc → (∀ ax ∈ xs, UnfoldedAxiomOK o ax) →
      ∃ p, xs.foldlM addAxiom acc = some p ∧ ProblemOK o p
  | [], acc, hacc, _ => ⟨acc, rfl, hacc⟩
  | ax :: rest, acc, hacc, hxs => by
    obtain ⟨acc', h1, hacc'⟩ := addAxiom_ok hacc (hxs ax (List.mem_cons_self ..))
    obtain ⟨p, hp, hpok⟩ := foldlM_addAxiom_ok rest hacc'
      (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
    exact ⟨p, by simp [List.foldlM_cons, h1, hp], hpok⟩

/-! ### 6. Simplicity and Regularity of the Normalized `Problem` -/

private theorem problemOK_allConcepts {o : Ontology} {p : Problem} (hp : ProblemOK o p) :
    ∀ c ∈ p.allConcepts, ConceptOK o c := by
  intro c hc
  simp only [Problem.allConcepts, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_map, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ((⟨q, hq, rfl | rfl⟩ | ⟨k, hk, rfl⟩) | ⟨ac, hac, rfl⟩)
  · rw [hp.root]; exact conceptOK_top o
  · exact (hp.tbox q hq).1
  · exact (hp.tbox q hq).2
  · exact hp.keys k hk
  · exact hp.classAssertions ac hac

private theorem problemOK_checkSimpleWithTop {o : Ontology} {p : Problem} (hp : ProblemOK o p) :
    p.checkSimpleWithTop = true := by
  apply checkSimple_implies_checkSimpleWithTop
  rw [Problem.checkSimple_iff]
  have hreach : ∀ {a b : OrientedRole}, Reachable p.rules a b →
      RolePath o (ofOriented a) (ofOriented b) := by
    intro a b hr
    induction hr with
    | refl => exact .refl _
    | step hs =>
      rcases List.mem_append.mp hs with h1 | h2
      · exact .step (hp.rules _ h1)
      · obtain ⟨⟨r, s⟩, hrs, heq⟩ := List.mem_map.mp h2
        injection heq with h1' h2'
        rw [← h1', ← h2', ofOriented_converse, ofOriented_converse]
        exact .step (.conv (hp.rules _ hrs))
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have hcomp : ∀ {s : OrientedRole}, RoleChains.SimpleRoles.Composite p.chains s →
      Composite o (ofOriented s) := by
    intro s hc
    rcases hc with hb | ⟨c, hcm, _, hhd⟩
    · simp only [builtinRoles, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases s with ⟨n, _ | _⟩ <;> rcases hb with h1 | h2
      · change n = topObjectProperty at h1; exact Or.inl (Or.inl (by simp [ofOriented, h1]))
      · change n = bottomObjectProperty at h2
        exact Or.inl (Or.inr (Or.inr (Or.inl (by simp [ofOriented, h2]))))
      · change n = topObjectProperty at h1
        exact Or.inl (Or.inr (Or.inl (by simp [ofOriented, h1])))
      · change n = bottomObjectProperty at h2
        exact Or.inl (Or.inr (Or.inr (Or.inr (by simp [ofOriented, h2]))))
    · obtain ⟨_, horg⟩ := hp.chains c hcm
      rcases horg with ⟨rs, h, hm, hlen, rfl⟩ | ⟨rn, hm, rfl⟩
      · cases h with
        | named rn =>
          simp only [normalizeChain] at hhd
          rcases s with ⟨sn, _ | _⟩
          · dsimp only at hhd; subst hhd
            exact Or.inr (Or.inl ⟨rs, hm, by omega⟩)
          · dsimp only at hhd; subst hhd
            exact Or.inr (Or.inr (Or.inl ⟨rs, hm, by omega⟩))
        | inverse rn =>
          simp only [normalizeChain] at hhd
          rcases s with ⟨sn, _ | _⟩
          · dsimp only at hhd; subst hhd
            exact Or.inr (Or.inr (Or.inl ⟨rs, hm, by omega⟩))
          · dsimp only at hhd; subst hhd
            exact Or.inr (Or.inl ⟨rs, hm, by omega⟩)
      · dsimp only [RoleChains.Chain.named] at hhd
        rcases s with ⟨sn, _ | _⟩
        · dsimp only at hhd; subst hhd
          rcases hm with hm | hm
          · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
        · dsimp only at hhd; subst hhd
          rcases hm with hm | hm
          · exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
  have hsim : ∀ r ∈ p.simpleRoles, SimpleRole o (ofOriented r) := by
    intro r hr
    simp only [Problem.simpleRoles, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((h1 | ⟨q, hq, h2⟩) | ⟨k, hk, h3⟩) | ⟨ac, hac, h4⟩) |
        ⟨rn, hrn, rfl⟩) | ⟨rs, hrs, h5⟩
    · rw [hp.root] at h1; cases h1
    · rcases h2 with h2 | h2
      · exact (hp.tbox q hq).1.2.2.2 r h2
      · exact (hp.tbox q hq).2.2.2.2 r h2
    · exact (hp.keys k hk).2.2.2 r h3
    · exact (hp.classAssertions ac hac).2.2.2 r h4
    · exact hrn.elim (hp.irreflexive rn) (hp.asymmetric rn)
    · rcases h5 with rfl | rfl
      · exact (hp.disjoint rs hrs).1
      · exact (hp.disjoint rs hrs).2
  intro r hr s hs hc
  exact hsim r hr (ofOriented s) (hreach hs) (hcomp hc)

private theorem shape_flip {head : OrientedRole} {body lower : List OrientedRole}
    (h : ChainShape head body lower) :
    ChainShape (converse head) (flipWord body) (flipWord lower) := by
  cases h with
  | transitive => exact .transitive
  | plain body => exact .plain (flipWord body)
  | left =>
    rw [show head :: lower = [head] ++ lower by rfl, RoleChains.RankedPaths.flipWord_append]
    exact .right (flipWord lower)
  | right =>
    rw [RoleChains.RankedPaths.flipWord_append]
    exact .left (flipWord lower)

private theorem problemOK_acyclicHierarchy {o : Ontology} {p : Problem}
    (hp : ProblemOK o p) (hreg : HierarchyRegular o) :
    AcyclicOWL2DLHierarchy p.rules p.chains := by
  classical
  refine ⟨fun c hc => (hp.chains c hc).1, ?_⟩
  obtain ⟨lt, hirr, htr, hinv, _, hL, hR, hch⟩ := hreg
  have hinv_iff : ∀ (a : IRI) (sa : Bool) (s : ObjectProperty),
      lt (ofOriented (a, sa)) s ↔ lt (.named a) s := fun a sa s => by
    cases sa
    · exact Iff.rfl
    · exact (hinv (.named a) s).symm
  have hchainLower : ∀ c ∈ ordinaryChains p.chains,
      ∃ rest : List OrientedRole,
        ChainShape (c.head, false) c.body rest ∧
        ∃ sb : Bool, ∀ r ∈ rest, lt (.named r.1) (ofOriented (c.head, sb)) := by
    intro c hc
    have hmem := (List.mem_filter.mp hc).1
    have hcore : isCoreObjPropIRI c.head = true :=
      (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).1
    have hnotTop : c.head ≠ topObjectProperty := by
      simp only [isCoreObjPropIRI, Bool.and_eq_true, bne_iff_ne] at hcore
      exact hcore.1
    obtain ⟨_, horg⟩ := hp.chains c hmem
    rcases horg with ⟨rs, s, hax, hlen, rfl⟩ | ⟨rn, _, rfl⟩
    · have hcond := hch rs s hax hlen
      have hneTop : s ≠ .named topObjectProperty := by
        intro heq; subst heq; exact hnotTop rfl
      have h4 : (∃ rest, ChainShape (toOriented s) (rs.map toOriented) rest ∧
          ∀ r ∈ rest, lt (ofOriented r) s) := by
        apply chainShape_iff.mpr
        rcases hcond with htop | rfl | hall | ⟨tail, rfl, htail⟩ | ⟨init, rfl, hinit⟩
        · exact (hneTop htop).elim
        · exact Or.inl rfl
        · refine Or.inr (Or.inl fun r hr => ?_)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
          rw [ofOriented_toOriented]; exact hall x hx
        · refine Or.inr (Or.inr (Or.inl ⟨tail.map toOriented, rfl, fun r hr => ?_⟩))
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
          rw [ofOriented_toOriented]; exact htail x hx
        · refine Or.inr (Or.inr (Or.inr ⟨init.map toOriented, by simp, fun r hr => ?_⟩))
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
          rw [ofOriented_toOriented]; exact hinit x hx
      obtain ⟨rest, hshape, hltRest⟩ := h4
      cases s with
      | named rn =>
        refine ⟨rest, hshape, false, fun r hr => ?_⟩
        exact (hinv_iff r.1 r.2 (.named rn)).mp (hltRest r hr)
      | inverse rn =>
        refine ⟨flipWord rest, shape_flip hshape, true, fun r hr => ?_⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hr)
        exact (hinv_iff u.1 u.2 (.inverse rn)).mp (hltRest u hu)
    · exact ⟨[], .transitive, false, (fun _ h => nomatch h)⟩
  let lower : Chain → List OrientedRole := fun c =>
    if h : c ∈ ordinaryChains p.chains then Classical.choose (hchainLower c h) else []
  have hlowerSpec (c : Chain) (hc : c ∈ ordinaryChains p.chains) :
      ChainShape (c.head, false) c.body (lower c) ∧
      ∃ sb : Bool, ∀ r ∈ lower c, lt (.named r.1) (ofOriented (c.head, sb)) := by
    simp only [lower, dite_eq_left hc]
    exact Classical.choose_spec (hchainLower c hc)
  refine ⟨lower, fun c hc => ⟨(hp.chains c (List.mem_filter.mp hc).1).1, (hlowerSpec c hc).1⟩, ?_⟩
  have hwalk : ∀ {i : Bool} {a b : String},
      DependencyPath (weakDependencies (ordinaryRules p.rules))
        (strictDependencies (ordinaryChains p.chains) lower) i a b →
      if i then ∃ sb : Bool, lt (.named a) (ofOriented (b, sb))
      else ∀ sa : Bool, ∃ sb : Bool, RolePath o (ofOriented (a, sa)) (ofOriented (b, sb)) := by
    intro i a b path
    induction path with
    | refl v => exact fun sa => ⟨sa, .refl _⟩
    | weak hw =>
      obtain ⟨⟨r, s⟩, hrs, heq⟩ := List.mem_map.mp hw
      injection heq with ha hb; subst ha hb
      have hstep := hp.rules (r, s) (List.mem_filter.mp hrs).1
      intro sa
      by_cases hsign : sa = r.2
      · subst hsign; exact ⟨s.2, .step hstep⟩
      · have hconvR : (r.1, sa) = converse r := by
          rcases r with ⟨rn, _ | _⟩ <;> cases sa <;> first | rfl | exact (hsign rfl).elim
        have hconvS : (s.1, !s.2) = converse s := by rcases s with ⟨sn, _ | _⟩ <;> rfl
        rw [hconvR, ofOriented_converse]
        refine ⟨!s.2, ?_⟩
        rw [hconvS, ofOriented_converse]
        exact .step (.conv hstep)
    | strict hs =>
      obtain ⟨c, hc, hrMem⟩ := List.mem_flatMap.mp hs
      obtain ⟨r, hr, heq⟩ := List.mem_map.mp hrMem
      injection heq with ha hb; subst ha hb
      obtain ⟨sb, hsb⟩ := (hlowerSpec c hc).2
      exact ⟨sb, hsb r hr⟩
    | @trans i j a b c _ _ iha ihb =>
      cases i <;> cases j <;> simp only [Bool.false_or, Bool.true_or, ↓reduceIte,
        Bool.false_eq_true] at iha ihb ⊢
      · intro sa
        obtain ⟨sb, hab⟩ := iha sa
        obtain ⟨sc, hbc⟩ := ihb sb
        exact ⟨sc, .trans hab hbc⟩
      · obtain ⟨sb, hab⟩ := iha false
        obtain ⟨sc, hbc⟩ := ihb
        exact ⟨sc, hL _ _ _ hab ((hinv_iff b sb (ofOriented (c, sc))).mpr hbc)⟩
      · obtain ⟨sb, hab⟩ := iha
        obtain ⟨sc, hbc⟩ := ihb sb
        exact ⟨sc, hR _ _ _ hab hbc⟩
      · obtain ⟨sb, hab⟩ := iha
        obtain ⟨sc, hbc⟩ := ihb
        exact ⟨sc, htr _ _ _ hab ((hinv_iff b sb (ofOriented (c, sc))).mpr hbc)⟩
  intro x hcyc
  obtain ⟨sb, hlt⟩ := hwalk hcyc
  cases sb with
  | false => exact hirr (.named x) hlt
  | true => exact hirr (.inverse x) ((hinv (.named x) (.inverse x)).mp hlt)

/-! ### 7. Main Theorem: `OWL2DLRegular datatypeMap o → Admitted o` -/

private theorem lookup_of_mem_nodup :
    ∀ {defs : DatatypeDefs}, (defs.map Prod.fst).Nodup →
      ∀ {d b}, (d, b) ∈ defs → defs.lookup d = some b
  | [], _, _, _, hm => nomatch hm
  | kv :: rest, hnd, d, b, hm => by
    obtain ⟨hnotIn, hndRest⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simp [List.lookup]
    · have hne : d ≠ kv.1 := fun e => by
        subst e; exact hnotIn (List.mem_map.mpr ⟨(kv.1, b), hm', rfl⟩)
      simp only [List.lookup, beq_false_of_ne hne]
      exact lookup_of_mem_nodup hndRest hm'

/-- Every ontology satisfying the independent regular W3C OWL 2 DL specification
    `OWL2DLRegular datatypeMap o` (plus the three named temporary hypotheses) is
    admitted by SABRINA's exact SROIQD decision procedure (`Classification.Admitted`). -/
theorem admitted_of_spec {o : Ontology}
    (hspec : OWL2DLRegular datatypeMap o)
    (hdu : NoBuiltinDisjointUnion o)
    (hdup : NoDuplicateDatatypeDef o)
    (hpat : PatternsReadable o) :
    Admitted o := by
  obtain ⟨hstr, _, hdt, hsim, hreg, _⟩ := hspec
  obtain ⟨defs, hcollect, hndDefs, hmemDefs⟩ := collectDefs_of_spec hdt hdup
  obtain ⟨ltD, hirrD, htrD, hordD⟩ := hdt.2
  have hvalDefs : ∀ d b, defs.lookup d = some b → ValidDataRange datatypeMap b :=
    fun d b hl => (hstr _ ((hmemDefs d b).mp hl)).2
  have hpatDefs : ∀ d b, defs.lookup d = some b → PatternsReadableDataRange b :=
    fun d b hl => hpat _ ((hmemDefs d b).mp hl)
  have hoccDefs : ∀ d b, defs.lookup d = some b →
      ∀ dt, DatatypeOccursInDataRange dt b → DatatypeOccursIn dt o :=
    fun d b hl dt hocc => ⟨_, (hmemDefs d b).mp hl, Or.inr hocc⟩
  have hordDefs : ∀ d b, defs.lookup d = some b →
      ∀ dt1, DatatypeOccursInDataRange dt1 b → ltD dt1 d :=
    fun d b hl dt1 hocc => hordD d b ((hmemDefs d b).mp hl) dt1 hocc
  have hresDefs : ∀ d, InOWL2DatatypeMap d → defs.lookup d = none := by
    intro d hd
    cases hl : defs.lookup d with
    | none => rfl
    | some b =>
      have hm := (hmemDefs d b).mp hl
      rcases hdt.1 d ⟨_, hm, Or.inl rfl⟩ with ⟨_, hnb, _⟩ | ⟨_, _, hnd⟩ | ⟨_, hnb, _⟩
      · exact (hnb hd).elim
      · exact (hnd ⟨b, hm⟩).elim
      · exact (hnb hd).elim
  have hacycDefs : defsAcyclic defs = true := by
    simp only [defsAcyclic, List.all_eq_true, Bool.not_eq_true']
    intro ⟨d, b⟩ hdb
    have hlu : defs.lookup d = some b := lookup_of_mem_nodup hndDefs hdb
    exact hasDefinedDatatype_expandRange_false hirrD htrD hordDefs hresDefs
      hvalDefs hpatDefs hoccDefs (Nat.le_refl _)
      (hvalDefs d b hlu) (hpatDefs d b hlu) (hoccDefs d b hlu)
  have hDR : ∀ r, ValidDataRange datatypeMap r → PatternsReadableDataRange r →
      (∀ dt, DatatypeOccursInDataRange dt r → DatatypeOccursIn dt o) →
      ∃ r', unfoldDataRange defs r = some r' ∧ isWiderDataRange r' = true := by
    intro r hv hp ho
    have hnd := hasDefinedDatatype_expandRange_false hirrD htrD hordDefs hresDefs
      hvalDefs hpatDefs hoccDefs (Nat.le_succ defs.length) hv hp ho
    have hpres := expandRange_preserves hvalDefs hpatDefs hoccDefs (defs.length + 1) r hv hp ho
    have hleaves := noDefinedLeaves_of_hasDefined_false hdt hmemDefs _ hnd hpres.2.2
    refine ⟨expandRange defs (defs.length + 1) r, by simp [unfoldDataRange, hnd],
      isWiderDataRange_of_valid _ hpres.1 hpres.2.1 hleaves⟩
  obtain ⟨opts, hopts, hokOpts⟩ := mapM_unfoldAxiom_ok hDR hdu hstr hpat hsim o (fun _ h => h)
  obtain ⟨p, hnorm, hpok⟩ := foldlM_addAxiom_ok (opts.filterMap id) (problemOK_empty o) hokOpts
  have hnormDefs : normalizeWithDefs o = some (defs, p) := by
    simp only [normalizeWithDefs, unfoldOntology, hcollect, hacycDefs, ↓reduceIte,
      Option.bind_some, hopts, Option.map_some, normalize, hnorm]
  refine ⟨defs, p, hnormDefs, hpok.root, ⟨?_, ?_, ?_,
    problemOK_checkSimpleWithTop hpok, problemOK_acyclicHierarchy hpok hreg⟩⟩
  · intro c hc
    exact (problemOK_allConcepts hpok c hc).1
  · intro l hl
    simp only [Problem.allDataLiterals, List.mem_eraseDups, List.mem_append,
      List.mem_flatMap, List.mem_map] at hl
    rcases hl with (⟨c, hc, hlc⟩ | ⟨dal, hdal, rfl⟩) | ⟨dal, hdal, rfl⟩
    · exact (problemOK_allConcepts hpok c hc).2.1 l hlc
    · exact hpok.dataAssertions dal hdal
    · exact hpok.negDataAssertions dal hdal
  · intro d hd
    simp only [Problem.allDataRanges, List.mem_append, List.mem_flatMap, List.mem_map] at hd
    rcases hd with ⟨c, hc, hdc⟩ | ⟨rd, hrd, rfl⟩
    · exact (problemOK_allConcepts hpok c hc).2.2.1 d hdc
    · exact hpok.dataRanges rd hrd

end Sabrina.OWL2.SpecDL
