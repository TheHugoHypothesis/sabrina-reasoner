import Sabrina.Services.ABox.OpenServices
import Sabrina.Strategy.Pipeline.FastRuntimeSound

/-!
# Complete property assertions

A materialization whose engine did not check its property assertions is completed here, whatever
engine wrote it. An entailed assertion holds in every model, so with one verified model of the
document only the assertions that hold in it and are not written can be missing (`missing`). They
are decided together: if the document is consistent with the negations of all of them, none is
entailed; otherwise the list is halved, down to single facts, and the entailed ones are added
(`decideAll`).

`fill_complete` proves the result complete (`SWRLAssertionsComplete`) when every candidate was
decided, and `fill_sound` proves every added fact.
-/

namespace Sabrina.OWL2.AssertionFill

open Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.Materialize Sabrina.OWL2.MaterializeCertify
open Sabrina.OWL2.OpenServices (Ent)
open Sabrina.OWL2.SROIQD (SROIQDModel)
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.FunctionalSyntax (EntityDecl)

/-! ## 1. Deciding facts together -/

def objAx (r a b : IRI) : Axiom := .objectAssertion (.named r) (.named a) (.named b)
def datAx (p a : IRI) (l : Literal) : Axiom := .dataAssertion p (.named a) l

/-- A property assertion between named individuals. -/
def IsFact (φ : Axiom) : Prop := (∃ r a b, φ = objAx r a b) ∨ ∃ p a l, φ = datAx p a l

def negate : Axiom → Axiom
  | .objectAssertion r a b => .negativeObjectAssertion r a b
  | .dataAssertion p a l => .negativeDataAssertion p a l
  | ax => ax

theorem negate_holds {d : DatatypeMap} (i : Interpretation d) {φ : Axiom} (h : IsFact φ) :
    axiomHolds i (negate φ) ↔ ¬ axiomHolds i φ := by
  rcases h with ⟨r, a, b, rfl⟩ | ⟨p, a, l, rfl⟩ <;> exact Iff.rfl

theorem IsFact.anonDocs {φ : Axiom} (h : IsFact φ) : axiomAnonDocs φ = [] := by
  rcases h with ⟨r, a, b, rfl⟩ | ⟨p, a, l, rfl⟩ <;> rfl

/-- The entailed ones among `φs`, and whether all were decided. `sat ns` is the consistency of
    the document with the axioms `ns`. -/
def decideAll (sat : Ontology → Option Bool) : Nat → List Axiom → List Axiom × Bool
  | _, [] => ([], true)
  | 0, _ => ([], false)
  | n + 1, φ :: φs =>
    match sat ((φ :: φs).map negate) with
    | some true => ([], true)
    | r =>
      if φs.isEmpty then if r == some false then ([φ], true) else ([], false)
      else
        let k := (φ :: φs).length / 2
        let a := decideAll sat n ((φ :: φs).take k)
        let b := decideAll sat n ((φ :: φs).drop k)
        (a.1 ++ b.1, a.2 && b.2)

section Decide
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

/-- `sat` decides consistency with further axioms. -/
def SatSpec (N : List IRI) (o : Ontology) (rules : List SWRLRule) (sat : Ontology → Option Bool) :
    Prop :=
  ∀ ns b, sat ns = some b →
    (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N (ns ++ o) rules)

/-- A model of the negations refutes every fact. -/
theorem not_ent_of_sat {φs : List Axiom} (hf : ∀ φ ∈ φs, IsFact φ)
    (h : SatisfiableWithRules realDatatypeMap realBuiltinSem N (φs.map negate ++ o) rules)
    {φ : Axiom} (hφ : φ ∈ φs) : ¬ Ent N o rules φ := by
  obtain ⟨i, assign, hs, hr⟩ := h
  intro hE
  obtain ⟨a2, h2⟩ := hE i ⟨assign, fun ax hax => hs ax (List.mem_append_right _ hax), hr⟩
  refine (negate_holds _ (hf φ hφ)).mp
    (hs _ (List.mem_append_left _ (List.mem_map_of_mem hφ))) ?_
  exact (axiomHolds_withAnonymous_agree i fun d hd => by simp [(hf φ hφ).anonDocs] at hd).mp
    (h2 φ (List.mem_singleton_self _))

/-- A fact whose negation is inconsistent with the document is entailed. -/
theorem ent_of_unsat {φ : Axiom} (hf : IsFact φ)
    (h : ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N ([negate φ] ++ o) rules) :
    Ent N o rules φ := by
  rintro i ⟨assign, hs, hr⟩
  refine ⟨assign, fun a ha => Classical.byContradiction fun hn => h ⟨i, assign, fun ax hax => ?_, hr⟩⟩
  rw [List.mem_singleton.mp ha] at hn
  rcases List.mem_append.mp hax with hax | hax
  · rw [List.mem_singleton.mp hax]; exact (negate_holds _ hf).mpr hn
  · exact hs ax hax

theorem decideAll_spec {sat : Ontology → Option Bool} (hsat : SatSpec N o rules sat) :
    ∀ (n : Nat) (φs : List Axiom), (∀ φ ∈ φs, IsFact φ) →
      (∀ φ ∈ (decideAll sat n φs).1, φ ∈ φs ∧ Ent N o rules φ) ∧
      ((decideAll sat n φs).2 = true → ∀ φ ∈ φs, Ent N o rules φ → φ ∈ (decideAll sat n φs).1)
  | n, [], _ => by cases n <;> simp [decideAll]
  | 0, φ :: φs, _ => by simp [decideAll]
  | n + 1, φ :: φs, hf => by
    unfold decideAll
    split
    · rename_i hs
      refine ⟨fun _ h => (nomatch h), fun _ ψ hψ hE => ?_⟩
      exact absurd hE (not_ent_of_sat hf ((hsat _ _ hs).mp rfl) hψ)
    · split
      · rename_i he
        have he : φs = [] := List.isEmpty_iff.mp he
        subst he
        split
        · rename_i hs
          have hE := ent_of_unsat (hf φ (.head _)) fun h => by
            have := (hsat _ _ (beq_iff_eq.mp hs)).mpr h; cases this
          exact ⟨fun ψ hψ => ⟨hψ, List.mem_singleton.mp hψ ▸ hE⟩, fun _ ψ hψ _ => hψ⟩
        · exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩
      · dsimp only
        have ha := decideAll_spec hsat n ((φ :: φs).take ((φ :: φs).length / 2))
          fun ψ hψ => hf ψ (List.mem_of_mem_take hψ)
        have hb := decideAll_spec hsat n ((φ :: φs).drop ((φ :: φs).length / 2))
          fun ψ hψ => hf ψ (List.mem_of_mem_drop hψ)
        refine ⟨fun ψ hψ => ?_, fun h ψ hψ hE => ?_⟩
        · rcases List.mem_append.mp hψ with h | h
          · exact ⟨List.mem_of_mem_take (ha.1 ψ h).1, (ha.1 ψ h).2⟩
          · exact ⟨List.mem_of_mem_drop (hb.1 ψ h).1, (hb.1 ψ h).2⟩
        · have h := Bool.and_eq_true_iff.mp h
          rw [← List.take_append_drop ((φ :: φs).length / 2) (φ :: φs)] at hψ
          rcases List.mem_append.mp hψ with hψ | hψ
          · exact List.mem_append_left _ (ha.2 h.1 ψ hψ hE)
          · exact List.mem_append_right _ (hb.2 h.2 ψ hψ hE)

end Decide

/-! ## 2. The candidates: what holds in a model and is not written -/

def group {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) : Std.HashMap α (List β) :=
  xs.foldl (fun m kv => m.insert kv.1 (kv.2 :: m.getD kv.1 [])) {}

theorem mem_group {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {xs : List (α × β)} {k : α} {v : β} : v ∈ (group xs).getD k [] ↔ (k, v) ∈ xs := by
  have h : ∀ (l : List (α × β)) (acc : Std.HashMap α (List β)),
      v ∈ (l.foldl (fun m kv => m.insert kv.1 (kv.2 :: m.getD kv.1 [])) acc).getD k [] ↔
        v ∈ acc.getD k [] ∨ (k, v) ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      intro acc
      rw [List.foldl_cons, ih]
      simp only [Std.HashMap.getD_insert, List.mem_cons, Prod.mk.injEq]
      by_cases hk : k0 = k
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, true_and]
        constructor
        · rintro ((h | h) | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inl (.inr h)
          · exact .inl (.inl h)
          · exact .inr h
      · simp [beq_false_of_ne hk, Ne.symm hk]
  simpa [group] using h xs {}

def objKey? : Axiom → Option (IRI × IRI × IRI)
  | .objectAssertion (.named r) (.named a) (.named b) => some (r, a, b)
  | _ => none

def datKey? : Axiom → Option ((IRI × IRI) × Value)
  | .dataAssertion p (.named a) l => (decodeLiteral l).map ((p, a), ·)
  | _ => none

theorem objKey?_eq {ax : Axiom} {r a b : IRI} (h : objKey? ax = some (r, a, b)) :
    ax = objAx r a b := by
  unfold objKey? at h
  split at h
  · cases h; rfl
  · cases h

theorem datKey?_eq {ax : Axiom} {p a : IRI} {v : Value} (h : datKey? ax = some ((p, a), v)) :
    ∃ l, decodeLiteral l = some v ∧ ax = datAx p a l := by
  unfold datKey? at h
  split at h
  · rename_i l
    obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ⟨l, hw, rfl⟩
  · cases h

/-- The assertions over `ps`, `dps` and `inds` that hold in `m` and are not in `known`; a data
    value counts as known under any of its literals. The flag says that every value has one. -/
def missing (m : SROIQDModel) (known : List Axiom) (ps dps inds : List IRI) : List Axiom × Bool :=
  let nom := nomIdx m
  let named := group (inds.map fun a => ((nom[a]?).getD 0, a))
  let edges := group (m.graph.edges.map fun e => (e.1, (e.2.1.val, e.2.2.val)))
  let data := group (m.dataEdges.map fun e => (e.1, (e.2.1.val, e.2.2)))
  let knownObj := Std.HashSet.ofList (known.filterMap objKey?)
  let knownDat := group (known.filterMap datKey?)
  let objs := ps.flatMap fun r => (edges.getD r []).flatMap fun uv =>
    (named.getD uv.1 []).flatMap fun a =>
      ((named.getD uv.2 []).filter fun b => !knownObj.contains (r, a, b)).map (objAx r a)
  let vals := dps.flatMap fun p => (data.getD p []).flatMap fun uv =>
    ((named.getD uv.1 []).filter fun a => !(knownDat.getD (p, a) []).contains uv.2).map
      fun a => (p, a, uv.2)
  let dats := vals.map fun c => (DataModelCheck.valueToLiteralChecked? c.2.2).map (datAx c.1 c.2.1)
  (objs ++ dats.filterMap id, dats.all Option.isSome)

theorem missing_facts {m : SROIQDModel} {known : List Axiom} {ps dps inds : List IRI} :
    ∀ φ ∈ (missing m known ps dps inds).1, IsFact φ := by
  intro φ hφ
  simp only [missing, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    id_eq, exists_eq_right] at hφ
  rcases hφ with ⟨r, -, uv, -, a, -, b, -, rfl⟩ | ⟨c, -, hc⟩
  · exact .inl ⟨r, a, b, rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact .inr ⟨_, _, l, rfl⟩

theorem missing_obj {m : SROIQDModel} {known : List Axiom} {ps dps inds : List IRI} {r a b : IRI}
    (hr : r ∈ ps) (ha : a ∈ inds) (hb : b ∈ inds)
    (he : (r, m.nomVal a, m.nomVal b) ∈ m.graph.edges) (hk : objAx r a b ∉ known) :
    objAx r a b ∈ (missing m known ps dps inds).1 := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr
    ⟨((m.nomVal a).val, (m.nomVal b).val), mem_group.mpr (List.mem_map.mpr ⟨_, he, rfl⟩),
      List.mem_flatMap.mpr ⟨a, mem_group.mpr (List.mem_map.mpr ⟨a, ha, by rw [nomIdx_val]⟩),
        List.mem_map.mpr ⟨b, List.mem_filter.mpr
          ⟨mem_group.mpr (List.mem_map.mpr ⟨b, hb, by rw [nomIdx_val]⟩), ?_⟩, rfl⟩⟩⟩⟩)
  simp only [Std.HashSet.contains_ofList, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.mem_filterMap, not_exists, not_and]
  exact fun ax hax h => hk (objKey?_eq h ▸ hax)

theorem missing_dat {m : SROIQDModel} {known : List Axiom} {ps dps inds : List IRI} {p a : IRI}
    {v : Value} (hp : p ∈ dps) (ha : a ∈ inds) (he : (p, m.nomVal a, v) ∈ m.dataEdges)
    (hall : (missing m known ps dps inds).2 = true) :
    ∃ l, decodeLiteral l = some v ∧
      (datAx p a l ∈ known ∨ datAx p a l ∈ (missing m known ps dps inds).1) := by
  by_cases hk : v ∈ (group (known.filterMap datKey?)).getD (p, a) []
  · obtain ⟨ax, hax, h⟩ := List.mem_filterMap.mp (mem_group.mp hk)
    obtain ⟨l, hl, rfl⟩ := datKey?_eq h
    exact ⟨l, hl, .inl hax⟩
  · have hv : (DataModelCheck.valueToLiteralChecked? v).map (datAx p a) ∈
        ((dps.flatMap fun p => ((group (m.dataEdges.map fun e => (e.1, (e.2.1.val, e.2.2)))).getD
          p []).flatMap fun uv => (((group (inds.map fun a => (((nomIdx m)[a]?).getD 0, a))).getD
            uv.1 []).filter fun a =>
              !((group (known.filterMap datKey?)).getD (p, a) []).contains uv.2).map
          fun a => (p, a, uv.2)).map fun c =>
            (DataModelCheck.valueToLiteralChecked? c.2.2).map (datAx c.1 c.2.1)) := by
      refine List.mem_map.mpr ⟨(p, a, v), List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr
        ⟨((m.nomVal a).val, v), mem_group.mpr (List.mem_map.mpr ⟨_, he, rfl⟩),
          List.mem_map.mpr ⟨a, List.mem_filter.mpr
            ⟨mem_group.mpr (List.mem_map.mpr ⟨a, ha, by rw [nomIdx_val]⟩), ?_⟩, rfl⟩⟩⟩, rfl⟩
      simpa using hk
    obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall _ hv)
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hφ
    exact ⟨l, DataModelCheck.decodeLiteral_of_valueToLiteralChecked? hl, .inr
      (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hv, hφ⟩))⟩

/-! ## 3. Filling a materialization -/

section Fill
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

/-- What fails in `m`, however the defined datatypes are read, is not entailed. -/
def ModelSpec (N : List IRI) (o : Ontology) (rules : List SWRLRule) (m : SROIQDModel) : Prop :=
  ∀ φ, axiomAnonDocs φ = [] → Ontology.realFree [φ] = true → φ.readsNoDatatype →
    (∀ defs hlit hbi, ¬ axiomHolds (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) φ) →
    ¬ Ent N o rules φ

/-- The object properties of `o` and those only the rules name. -/
def objProps (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) : List IRI :=
  if opts.includeObjectPropertyAssertions then
    OpenServices.withNew (collectNamedObjectProperties o decls) (OpenServices.ruleObjProps rules)
  else []

/-- The data properties of `o` and those only the rules name. -/
def dataProps (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) : List IRI :=
  if opts.includeDataPropertyAssertions then
    OpenServices.withNew (namedDataProperties o decls) (OpenServices.ruleDataProps rules)
  else []

/-- The property assertions to add to `out`, and whether they are then all written. -/
def fill (N : List IRI) (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (m : SROIQDModel) (sat : Ontology → Option Bool)
    (out : List Axiom) : List Axiom × Bool :=
  let c := missing m (o ++ out) (objProps o decls rules opts) (dataProps o decls rules opts)
    (OpenServices.withNew (Classification.collectNamedIndividuals o decls) N)
  let d := Observability.timed "assertions.decide"
    (fun _ => decideAll sat (c.1.length.log2 + 2) c.1)
    (fun d => [("candidates", .nat c.1.length), ("entailed", .nat d.1.length), ("decided", .bool d.2)])
  (d.1.eraseDups, c.2 && d.2)

theorem fill_sound {decls : List EntityDecl} {opts : MaterializeOptions} {m : SROIQDModel}
    {sat : Ontology → Option Bool} {out : List Axiom} (hs : SatSpec N o rules sat) :
    ∀ ax ∈ (fill N o decls rules opts m sat out).1, Ent N o rules ax := fun ax hax =>
  ((decideAll_spec hs _ _ missing_facts).1 ax (List.mem_eraseDups.mp hax)).2

/-- Data assertions with literals of the same value say the same. -/
theorem ent_of_same_value {p a : IRI} {l l' : Literal} {v : Value} (h : decodeLiteral l = some v)
    (h' : decodeLiteral l' = some v) (hE : Ent N o rules (datAx p a l)) :
    Ent N o rules (datAx p a l') := by
  intro i hi
  obtain ⟨assign, hs⟩ := hE i hi
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  have hs := hs _ (List.mem_singleton_self _)
  show i.dataProperties p _ (i.literalValue l')
  rw [i.lexicalAgreement _ _ (realDatatypeMap_lexical l' v h'),
    ← i.lexicalAgreement _ _ (realDatatypeMap_lexical l v h)]
  exact hs

/-- **The filled property assertions are complete** when `fill` decided every candidate. -/
theorem fill_complete {decls : List EntityDecl} {opts : MaterializeOptions} {m : SROIQDModel}
    {sat : Ontology → Option Bool} {out : List Axiom} (hm : ModelSpec N o rules m)
    (hs : SatSpec N o rules sat) (h : (fill N o decls rules opts m sat out).2 = true) :
    SWRLAssertionsComplete N opts o decls rules (out ++ (fill N o decls rules opts m sat out).1) := by
  have h := Bool.and_eq_true_iff.mp h
  have done := (decideAll_spec hs _ _ missing_facts).2 h.2
  constructor
  · intro hopt r a b hr ha hb hE
    by_cases hk : objAx r a b ∈ o ++ out
    · rw [← List.append_assoc]; exact List.mem_append_left _ hk
    rw [← List.append_assoc]
    refine List.mem_append_right _ (List.mem_eraseDups.mpr
      (done _ (missing_obj (by rw [objProps, if_pos hopt]; exact OpenServices.mem_withNew hr)
        (OpenServices.mem_withNew ha) (OpenServices.mem_withNew hb) ?_ hk) hE))
    refine Classical.byContradiction fun hn => hm _ rfl rfl (fun _ _ _ _ => Iff.rfl) (fun defs hlit hbi hh => ?_) hE
    have hne := collectNamedObjectProperties_ne hr
    simp only [axiomHolds, objectHolds, hne.1, hne.2, ↓reduceIte, SROIQD.SROIQDModel.indVal,
      RoleChains.Graph.edge, List.contains_iff_mem] at hh
    exact hn hh
  · intro hopt p a l x hp ha hx hE
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp
      (show (decodeLiteral l).map Sum.inl = some x from hx)
    have hne := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
    have he : (p, m.nomVal a, v) ∈ m.dataEdges := by
      refine Classical.byContradiction fun hn => hm _ rfl
        (by simp [Ontology.realFree, Axiom.realFree, hne.1]) (fun _ _ _ _ => Iff.rfl) (fun defs hlit hbi hh => ?_) hE
      simp only [axiomHolds, hne.1, hne.2, ↓reduceIte, SROIQD.SROIQDModel.indVal, hv,
        Option.some.injEq, exists_eq_left', SROIQD.SROIQDModel.hasDataEdge, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨⟨p', w, v'⟩, hmem, ⟨rfl, rfl⟩, rfl⟩ := hh
      exact hn hmem
    obtain ⟨l', hl', hk | hc⟩ := missing_dat
      (by rw [dataProps, if_pos hopt]; exact OpenServices.mem_withNew hp)
      (OpenServices.mem_withNew ha) he h.1
    · exact ⟨l', realDatatypeMap_lexical l' v hl', by
        rw [← List.append_assoc]; exact List.mem_append_left _ hk⟩
    · exact ⟨l', realDatatypeMap_lexical l' v hl', by
        rw [← List.append_assoc]
        exact List.mem_append_right _ (List.mem_eraseDups.mpr
          (done _ hc (ent_of_same_value hv hl' hE)))⟩

/-- Adding facts keeps the class-level categories complete. -/
theorem core_mono {opts : MaterializeOptions} {decls : List EntityDecl} {out extra : List Axiom}
    (h : SWRLCoreComplete N opts o decls rules out) :
    SWRLCoreComplete N opts o decls rules (out ++ extra) := by
  have mono := fun {q : Ontology} => entails_hierarchyFacts_mono (d := realDatatypeMap) (q := q)
    (mem_hf_mono (o := o) (out := out) (extra := extra))
  exact
    { subClasses := fun h1 a b ha hb hE => mono (h.subClasses h1 a b ha hb hE)
      classAssertions := fun h1 a b ha hb hE => mono (h.classAssertions h1 a b ha hb hE)
      sameIndividuals := fun h1 a b ha hb hn hE => mono (h.sameIndividuals h1 a b ha hb hn hE)
      subObjectProperties := fun h1 a b ha hb hn hE =>
        mono (h.subObjectProperties h1 a b ha hb hn hE)
      subDataProperties := fun h1 a b ha hb hn hE =>
        ⟨mono (h.subDataProperties h1 a b ha hb hn hE).1, fun hall => by
          rw [← List.append_assoc]
          exact List.mem_append_left _ ((h.subDataProperties h1 a b ha hb hn hE).2 hall)⟩ }

end Fill

/-! ## 4. The model and the consistency check, without and with rules -/

/-- Without rules: the tableau model and the fast consistency check. -/
theorem modelSpec_free {N : List IRI} {o : Ontology} {m : SROIQDModel} {p : SROIQD.Problem}
    (h : Classifiers.proposeVerifiedModel o = some (m, p)) : ModelSpec N o [] m := by
  obtain ⟨defs, q, hn, hq⟩ := Classifiers.proposeVerifiedModel_modelOf h
  obtain ⟨hlit, hbi, hs⟩ := Normalize.normalizeWithDefs_satisfies_bwd hn _ hq
  intro φ hno _ _ hf hE
  have hD := (entails_real_iff_all o [φ]).mpr ((entailsWithRules_nil_iff _ _ _ _).mp hE)
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  obtain ⟨assign, hh⟩ := hD j (satisfies_models hs)
  have h2 := (axiomHolds_withAnonymous_agree j (a1 := fun d l => j.individuals (.anonymous d l))
    (a2 := assign) (fun d hd => by simp [hno] at hd)).mpr (hh φ (List.mem_singleton_self _))
  rw [Interpretation.withAnonymous_self'] at h2
  exact hf defs hlit hbi h2

def satFree (o : Ontology) (ns : Ontology) : Option Bool :=
  Classification.fastConsistencyCheck (ns ++ o)

theorem satSpec_free {N : List IRI} {o : Ontology} : SatSpec N o [] (satFree o) := fun _ _ h =>
  (Classification.fastConsistencyCheck_exact h).trans (satisfiableWithRules_nil_iff _ _ _).symm

/-- With rules: the case search. -/
def satRules (o : Ontology) (N : List IRI) (rules : List SWRLRule) (ns : Ontology) : Option Bool :=
  match openDecide (ns ++ o) N rules with
  | .sat _ _ => some true
  | .unsat => some false
  | .unknown => none

theorem satSpec_rules {N : List IRI} {o : Ontology} {rules : List SWRLRule} :
    SatSpec N o rules (satRules o N rules) := by
  intro ns b h
  unfold satRules at h
  split at h
  · rename_i hd; cases h; exact ⟨fun _ => openDecide_sat_sound hd, fun _ => rfl⟩
  · rename_i hd
    cases h
    exact ⟨fun h => (by cases h), fun hs => absurd hs (openDecide_unsat_sound hd)⟩
  · cases h

theorem modelSpec_rules {N : List IRI} {o : Ontology} {rules : List SWRLRule} {c : List Axiom}
    {m : SROIQDModel} (h : openDecide ([] ++ o) N rules = .sat c m) : ModelSpec N o rules m :=
  (OpenServices.refutes_of_openDecide h).2

/-! ## 5. The step -/

section Step
variable {N : List IRI} {o : Ontology} {rules rules' : List SWRLRule}

/-- `rules'` says what `rules` says. -/
def SameRules (N : List IRI) (rules rules' : List SWRLRule) : Prop :=
  ∀ i : Interpretation realDatatypeMap, (∀ r ∈ rules', satisfiesDLSafeRule realBuiltinSem N i r) ↔
    ∀ r ∈ rules, satisfiesDLSafeRule realBuiltinSem N i r

theorem modelSpec_same (hr : SameRules N rules rules') {m : SROIQDModel}
    (h : ModelSpec N o rules' m) : ModelSpec N o rules m := fun φ hno hrf hnd hf hE =>
  h φ hno hrf hnd hf fun i ⟨assign, hs, hrl⟩ => hE i ⟨assign, hs, (hr _).mp hrl⟩

theorem satSpec_same (hr : SameRules N rules rules') {sat : Ontology → Option Bool}
    (h : SatSpec N o rules' sat) : SatSpec N o rules sat := fun ns b hb =>
  (h ns b hb).trans ⟨fun ⟨i, a, hs, hrl⟩ => ⟨i, a, hs, (hr _).mp hrl⟩,
    fun ⟨i, a, hs, hrl⟩ => ⟨i, a, hs, (hr _).mpr hrl⟩⟩

theorem sameRules_rollup : SameRules N rules (rules.map rollupLocalDataVars) := fun i => by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun r _ => rollupLocalDataVars_real_holds_iff N i r

theorem satSpec_orElse {s t : Ontology → Option Bool} (hs : SatSpec N o rules s)
    (ht : SatSpec N o rules t) :
    SatSpec N o rules fun ns => (s ns).or (t ns) := by
  intro ns b h
  cases hv : s ns with
  | some b' => simp only [hv, Option.some_or, Option.some.injEq] at h; exact hs ns b (h ▸ hv)
  | none => simp only [hv, Option.none_or] at h; exact ht ns b h

/-- A model of the document and a consistency check for further axioms. -/
def Decider (N : List IRI) (o : Ontology) (rules : List SWRLRule) :=
  { d : SROIQDModel × (Ontology → Option Bool) // ModelSpec N o rules d.1 ∧ SatSpec N o rules d.2 }

def deciderBy (N : List IRI) (o : Ontology) (rules rules' : List SWRLRule)
    (hr : SameRules N rules rules') : Option (Decider N o rules) :=
  match h : openDecide ([] ++ o) N rules' with
  | .sat _ m => some ⟨(m, satRules o N rules'), modelSpec_same hr (modelSpec_rules h),
      satSpec_same hr satSpec_rules⟩
  | _ => none

/-- Without rules the tableau, else the case search, on the rules as given or with their local
    data variables rolled up. -/
def decider? (N : List IRI) (o : Ontology) (rules : List SWRLRule) : Option (Decider N o rules) :=
  let search := fun (_ : Unit) => match deciderBy N o rules rules fun _ => Iff.rfl with
    | some d => some d
    | none => deciderBy N o rules (rules.map rollupLocalDataVars) sameRules_rollup
  if hr : rules = [] then
    match h : Classifiers.proposeVerifiedModel o with
    | some (m, _) => some ⟨(m, fun ns => (satFree o ns).or (satRules o N rules ns)),
        hr ▸ modelSpec_free h, satSpec_orElse (hr ▸ satSpec_free) satSpec_rules⟩
    | none => search ()
  else search ()

/-- Complete the property assertions of a materialization `out` of a consistent document: the
    facts to add, and whether every entailed property assertion is then written. -/
def complete (N : List IRI) (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (out : List Axiom) : List Axiom × Bool :=
  if (objProps o decls rules opts).isEmpty && (dataProps o decls rules opts).isEmpty then ([], true)
  else match decider? N o rules with
    | some d => fill N o decls rules opts d.1.1 d.1.2 out
    | none => ([], false)

/-- **Every added assertion is entailed.** -/
theorem complete_sound {decls : List EntityDecl} {opts : MaterializeOptions} {out : List Axiom} :
    ∀ ax ∈ (complete N o decls rules opts out).1, Ent N o rules ax := by
  unfold complete
  split
  · exact fun _ h => nomatch h
  · split
    · rename_i d _; exact fill_sound d.2.2
    · exact fun _ h => nomatch h

/-- **Every entailed property assertion is written** when `complete` says so. -/
theorem complete_correct {decls : List EntityDecl} {opts : MaterializeOptions} {out : List Axiom}
    (h : (complete N o decls rules opts out).2 = true) :
    SWRLAssertionsComplete N opts o decls rules (out ++ (complete N o decls rules opts out).1) := by
  unfold complete at h ⊢
  split
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff, objProps, dataProps] at hc
    constructor
    · intro ho r a b hr
      have := OpenServices.mem_withNew (ys := OpenServices.ruleObjProps rules) hr
      rw [if_pos ho] at hc
      rw [hc.1] at this
      cases this
    · intro hd p a v x hp
      have := OpenServices.mem_withNew (ys := OpenServices.ruleDataProps rules) hp
      rw [if_pos hd] at hc
      rw [hc.2] at this
      cases this
  · rename_i hc
    rw [if_neg hc] at h
    split
    · rename_i d hd
      simp only [hd] at h
      exact fill_complete d.2.1 d.2.2 h
    · rename_i hd
      simp only [hd] at h
      cases h

end Step

end Sabrina.OWL2.AssertionFill
