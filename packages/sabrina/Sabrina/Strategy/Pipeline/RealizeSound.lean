import Sabrina.Strategy.Pipeline.FastRuntimeSound

/-! # Realization from a hierarchy is sound and complete

`realizeFromHierarchyWithModelRuntime` lists, for each named individual, its types among the
output classes. Types come from four places, each proved here:

* types known without a tableau call (`realizeEntailedTypes`): told types with their known
  superclasses, or the positive ABox closure, kept only where its derivation log checks
  (`checkClosureLog_sound`);
* candidates read off a verified model, pruned by checked countermodels: a class false at the
  individual's world in a model is not a type;
* the ⊥-module of the instance query, or a module of the individual's ABox neighborhood, decided by
  `fastConsistencyCheck`;
* superclasses of a found type, from the hierarchy. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile

/-! ## 1. Instance entailment -/

/-- `o ⊨ c(a)` for a named class and individual, under `datatypeMap`. -/
def Inst (o : Ontology) (c a : IRI) : Prop :=
  Entails datatypeMap o [.classAssertion (.named c) (.named a)]

theorem inst_intro {o : Ontology} {c a : IRI}
    (h : ∀ j : Interpretation datatypeMap, satisfies j o → j.classes c (j.individuals (.named a))) :
    Inst o c a := by
  rintro i ⟨assign, hs⟩
  exact ⟨assign, fun q hq => by rw [List.mem_singleton.mp hq]; exact h _ hs⟩

theorem inst_elim {o : Ontology} {c a : IRI} (h : Inst o c a) {j : Interpretation datatypeMap}
    (hs : satisfies j o) : j.classes c (j.individuals (.named a)) := by
  obtain ⟨assign, hq⟩ := h j (satisfies_models hs)
  exact hq _ (List.mem_singleton_self _)

theorem inst_of_mem {o : Ontology} {c a : IRI} (h : .classAssertion (.named c) (.named a) ∈ o) :
    Inst o c a :=
  inst_intro fun _ hs => hs _ h

theorem inst_sup {o : Ontology} {c b a : IRI} (h : Inst o c a) (hcb : Ent o c b) : Inst o b a :=
  inst_intro fun _ hs => ent_elim hcb hs (inst_elim h hs)

theorem inst_thing (o : Ontology) (a : IRI) : Inst o thing a :=
  inst_intro fun j _ => j.thingExt _

theorem inst_mono {o x : Ontology} (hx : ∀ ax ∈ x, ax ∈ o) {c a : IRI} (h : Inst x c a) :
    Inst o c a :=
  inst_intro fun _ hs => inst_elim h (fun ax hax => hs ax (hx ax hax))

/-- Every listed type is entailed. -/
def TypesSound (o : Ontology) (T : Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
  ∀ a c, c ∈ T.getD a {} → Inst o c a

/-- A model refutes the instances that are false at the individual's world. -/
theorem atom_of_inst {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m) {c a : IRI}
    (h : Inst o c a) (hcT : c ≠ thing) (hcN : c ≠ nothing) :
    m.graph.atom c (m.indVal (.named a)) = true := by
  obtain ⟨defs, p, hn, hmod⟩ := hm
  have := (normalizeWithDefs_entails_classAssertion_iff_models (fun _ ht => ht)
    (fun d => (DataRanges.lowerSmallRanges d).2) hn c a).mp h m.toInterpretation hmod
  simpa [SROIQDModel.toInterpretation, hcT, hcN] using this

/-- An instance check on a part of a real-free ontology is exact. -/
theorem fast_decides_inst {o x : Ontology} (ho : o.realFree = true) (hx : ∀ ax ∈ x, ax ∈ o)
    {c a : IRI} {e : Bool} (h : decidesInstance fastConsistencyCheck x c a = some e) :
    e = true ↔ Inst x c a := by
  refine decidesInstance_iff_on (fun hs => fastConsistencyCheck_sound_datatypeMap ?_ hs) h
  simp only [Ontology.realFreeUnfolded, Ontology.realFree, List.all_cons, Bool.or_eq_true,
    Bool.and_eq_true]
  left
  exact ⟨rfl, List.all_eq_true.mpr fun ax hax => List.all_eq_true.mp ho ax (hx ax hax)⟩

/-- An instance check accepted on a part of the ontology is entailed by the ontology, when the
    two datatype maps agree on it: `fastConsistencyCheck` is exact under `realDatatypeMap`
    (`fastConsistencyCheck_exact`), entailment is monotone, and `RealAgree.inst` returns to
    `datatypeMap`. -/
theorem inst_of_fast_sub {o x : Ontology} (hA : RealAgree o) (hx : ∀ ax ∈ x, ax ∈ o)
    {c a : IRI} (h : decidesInstance fastConsistencyCheck x c a = some true) : Inst o c a := by
  have hx' := (decidesInstance_iff_on (dm := realDatatypeMap)
    (fun hs => fastConsistencyCheck_exact hs) h).mp rfl
  exact (hA.inst c a).mpr fun i ⟨assign, hs⟩ => hx' i ⟨assign, fun ax hax => hs ax (hx ax hax)⟩

/-- On the module of the instance query, the check decides the instance for the whole
    ontology when the two datatype maps agree on it. -/
theorem fast_decides_inst_mod {o : Ontology} (hA : RealAgree o) (idx : LocalityIndex) {c a : IRI}
    {e : Bool} (h : decidesInstance fastConsistencyCheck (extractBotModuleWithIndex idx o
      (axiomSig (.classAssertion (.named c) (.named a)))).1 c a = some e) :
    e = true ↔ Inst o c a := by
  rw [decidesInstance_iff_on (dm := realDatatypeMap) (fun hs => fastConsistencyCheck_exact hs) h,
    ← (extractBotModuleWithIndex_valid idx o _).entails_iff (d := realDatatypeMap)
      (fun q hq => by rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _)]
  exact (hA.inst c a).symm

/-- The module of the instance query decides it for the whole ontology. -/
theorem module_inst_iff (idx : LocalityIndex) (o : Ontology) (c a : IRI) :
    Inst (extractBotModuleWithIndex idx o (axiomSig (.classAssertion (.named c) (.named a)))).1 c a ↔
      Inst o c a :=
  ((extractBotModuleWithIndex_valid idx o _).entails_iff
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact Sig.Subset.refl _)).symm

/-! ## 2. The hierarchy's superclasses and told types -/

theorem mem_hierSuperMap {hier : ClassHierarchy} {a b : IRI}
    (h : b ∈ (hierSuperMap hier).getD a []) : (a, b) ∈ hier.subsumptions := by
  unfold hierSuperMap at h
  have key : ∀ (L : List (IRI × IRI)) (m : Std.HashMap IRI (List IRI)),
      b ∈ (L.foldl (fun m ab => m.insert ab.1 (ab.2 :: m.getD ab.1 [])) m).getD a [] →
      b ∈ m.getD a [] ∨ (a, b) ∈ L := by
    intro L
    induction L with
    | nil => intro m h; exact .inl h
    | cons ab rest ih =>
      intro m h
      rcases ih _ h with h | h
      · rw [Std.HashMap.getD_insert] at h
        split at h
        · rename_i he
          have he' : ab.1 = a := beq_iff_eq.mp he
          rcases List.mem_cons.mp h with rfl | h
          · exact .inr (List.mem_cons.mpr (.inl (by rw [← he'])))
          · exact .inl (by rw [← he']; exact h)
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
  rcases key _ _ h with h | h
  · simp at h
  · exact h

/-- What the hierarchy gives the realizer: its subsumptions are entailed. -/
def SupersSound (o : Ontology) (superMap : Std.HashMap IRI (List IRI)) : Prop :=
  ∀ a b, b ∈ superMap.getD a [] → Ent o a b

theorem supersSound_of_hierarchy {o : Ontology} {NC : List IRI} {hier : ClassHierarchy}
    (hA : RealAgree o) (hh : HierarchyCorrect realDatatypeMap o NC hier)
    (hc : hier.consistent = true) : SupersSound o (hierSuperMap hier) := by
  intro a b hb
  have := ((hh.2 hc).2.2 a b).mp (mem_hierSuperMap hb)
  exact (hA.sub a b).mpr this.2.2

theorem toldTypesByInd_sound {o : Ontology} {superMap : Std.HashMap IRI (List IRI)}
    (hs : SupersSound o superMap) : TypesSound o (toldTypesByInd o superMap) := by
  unfold toldTypesByInd
  have key : ∀ (L : List Axiom), (∀ ax ∈ L, ax ∈ o) → ∀ (m : Std.HashMap IRI (Std.HashSet IRI)),
      TypesSound o m → TypesSound o (L.foldl (fun m ax => match ax with
        | .classAssertion (.named c) (.named ind) =>
          m.insert ind ((superMap.getD c []).foldl (fun s sup => s.insert sup) ((m.getD ind {}).insert c))
        | _ => m) m) := by
    intro L
    induction L with
    | nil => intro _ m h; exact h
    | cons ax rest ih =>
      intro hL m hm
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      have hax := hL ax (List.mem_cons_self ..)
      dsimp only
      split
      · rename_i c ind
        intro a d hd
        rw [Std.HashMap.getD_insert] at hd
        split at hd
        · rename_i he
          have he' : ind = a := beq_iff_eq.mp he
          subst he'
          have hc : Inst o c ind := inst_of_mem hax
          have inner : ∀ (S : List IRI) (s : Std.HashSet IRI), (∀ x ∈ S, Ent o c x) →
              (∀ x ∈ s, Inst o x ind) → ∀ x ∈ S.foldl (fun s sup => s.insert sup) s, Inst o x ind := by
            intro S
            induction S with
            | nil => intro s _ hs x hx; exact hs x hx
            | cons y ys ihS =>
              intro s hS hs
              apply ihS _ (fun x hx => hS x (List.mem_cons_of_mem _ hx))
              intro x hx
              rcases Std.HashSet.mem_insert.mp hx with hx | hx
              · have : y = x := beq_iff_eq.mp hx
                subst this
                exact inst_sup hc (hS y (List.mem_cons_self ..))
              · exact hs x hx
          apply inner _ _ (fun x hx => hs c x hx) _ d hd
          intro x hx
          rcases Std.HashSet.mem_insert.mp hx with hx | hx
          · have : c = x := beq_iff_eq.mp hx
            subst this; exact hc
          · exact hm ind x (by rw [Std.HashMap.getD_eq_getD_getElem?] at hx ⊢; exact hx)
        · exact hm a d hd
      · exact hm
  exact key o (fun _ h => h) {} (fun a c h => by simp at h)

/-! ## 3. The ego neighborhood is part of the ontology -/

/-- The index keeps only axioms of `o`. -/
def EgoSound (o : Ontology) (eidx : ABoxEgoIndex) : Prop :=
  (∀ ax ∈ eidx.tboxAxioms, ax ∈ o) ∧ (∀ pr ∈ eidx.aboxAxioms, pr.1 ∈ o)

theorem egoSound_build (o : Ontology) : EgoSound o (ABoxEgoIndex.build o) := by
  unfold ABoxEgoIndex.build
  let Inv (acc : Array Axiom × Array (Axiom × List IRI) × Std.HashMap IRI (List Nat) ×
      Std.HashMap IRI (List IRI)) : Prop :=
    (∀ ax ∈ acc.1, ax ∈ o) ∧ (∀ pr ∈ acc.2.1, pr.1 ∈ o)
  have key : ∀ (L : List Axiom), (∀ ax ∈ L, ax ∈ o) → ∀ acc, Inv acc → Inv (L.foldl egoBuildStep acc) := by
    intro L
    induction L with
    | nil => intro _ acc h; exact h
    | cons ax rest ih =>
      intro hL acc h
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      have hax := hL ax (List.mem_cons_self ..)
      unfold egoBuildStep
      split
      · refine ⟨fun x hx => ?_, h.2⟩
        rcases Array.mem_push.mp hx with hx | rfl
        · exact h.1 x hx
        · exact hax
      · refine ⟨h.1, fun pr hpr => ?_⟩
        rcases Array.mem_push.mp hpr with hpr | rfl
        · exact h.2 pr hpr
        · exact hax
  have := key o (fun _ h => h) (#[], #[], {}, {})
    ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  dsimp only
  exact ⟨fun ax hax => this.1 ax (Array.mem_toList_iff.mp hax), this.2⟩

theorem egoOntology_sub {o : Ontology} {eidx : ABoxEgoIndex} (he : EgoSound o eidx)
    (seeds : List IRI) : ∀ ax ∈ eidx.egoOntology seeds, ax ∈ o := by
  intro ax hax
  unfold ABoxEgoIndex.egoOntology at hax
  rcases List.mem_append.mp hax with h | h
  · exact he.1 ax h
  · unfold ABoxEgoIndex.localAbox at h
    rw [Std.HashSet.fold_eq_foldl_toList] at h
    generalize eidx.neighborhood seeds = ego at h
    let Inv (acc : Std.HashSet Nat × Array Axiom) : Prop := ∀ x ∈ acc.2, x ∈ o
    have inner : ∀ (L : List Nat) (acc : Std.HashSet Nat × Array Axiom), Inv acc →
        Inv (L.foldl (fun (acc : Std.HashSet Nat × Array Axiom) idx =>
          if !acc.1.contains idx then
            let seen := acc.1.insert idx
            match eidx.aboxAxioms[idx]? with
            | some (ax, inds) => if inds.all (ego.contains ·) then (seen, acc.2.push ax) else (seen, acc.2)
            | none => (seen, acc.2)
          else acc) acc) := by
      intro L
      induction L with
      | nil => intro acc h; exact h
      | cons k rest ih =>
        intro acc hacc
        apply ih
        dsimp only
        split
        · split
          · rename_i ax' inds hk
            split
            · intro x hx
              rcases Array.mem_push.mp hx with hx | rfl
              · exact hacc x hx
              · exact he.2 _ (Array.mem_of_getElem? hk)
            · exact hacc
          · exact hacc
        · exact hacc
    have outer : ∀ (L : List IRI) (acc : Std.HashSet Nat × Array Axiom), Inv acc →
        Inv (L.foldl (fun (acc : Std.HashSet Nat × Array Axiom) a =>
          (eidx.aboxByInd.getD a []).foldl (fun (acc : Std.HashSet Nat × Array Axiom) idx =>
            if !acc.1.contains idx then
              let seen := acc.1.insert idx
              match eidx.aboxAxioms[idx]? with
              | some (ax, inds) => if inds.all (ego.contains ·) then (seen, acc.2.push ax) else (seen, acc.2)
              | none => (seen, acc.2)
            else acc) acc) acc) := by
      intro L
      induction L with
      | nil => intro acc h; exact h
      | cons a rest ih => intro acc h; exact ih _ (inner _ _ h)
    exact outer _ _ (fun x hx => by simp at hx) ax (Array.mem_toList_iff.mp h)

/-! ## 4. Candidates from a model -/

theorem worldAtoms_fold_getElem? {m : SROIQDModel} (nset : Std.HashSet IRI) (j : Nat) :
    ∀ (L : List (String × m.graph.World)) (arr : Array (List IRI)),
      (L.foldl (fun arr cw => if nset.contains cw.1 then arr.modify cw.2.val (cw.1 :: ·) else arr)
        arr)[j]? =
      arr[j]?.map (fun l =>
        ((L.filter (fun cw => nset.contains cw.1 && cw.2.val == j)).map Prod.fst).reverse ++ l) := by
  intro L
  induction L with
  | nil => intro arr; simp
  | cons cw rest ih =>
    intro arr
    rw [List.foldl_cons, ih]
    by_cases hc : nset.contains cw.1 = true
    · by_cases hj : cw.2.val = j
      · simp [hc, hj, Array.getElem?_modify, Option.map_map, Function.comp_def]
      · simp [hc, hj, Array.getElem?_modify]
    · simp [hc]

theorem mem_worldAtomsOf {m : SROIQDModel} {nset : Std.HashSet IRI} {w : m.graph.World} {c : IRI} :
    c ∈ (worldAtomsOf m nset)[w.val]! ↔ c ∈ nset ∧ m.graph.atom c w = true := by
  unfold worldAtomsOf
  rw [getElem!_def, worldAtoms_fold_getElem?, Array.getElem?_replicate]
  simp only [w.isLt, ↓reduceIte, Option.map_some, List.append_nil, List.mem_reverse, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq, Sabrina.RoleChains.Graph.atom, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨c', w'⟩, ⟨hmem, hc, hw⟩, rfl⟩
    have : w' = w := Fin.ext hw
    subst this
    exact ⟨Std.HashSet.contains_iff_mem.mp hc, hmem⟩
  · rintro ⟨hc, hmem⟩
    exact ⟨(c, w), ⟨hmem, Std.HashSet.contains_iff_mem.mpr hc, rfl⟩, rfl⟩

theorem mem_residualCands {ent : Std.HashSet IRI} {atoms : List IRI} {c : IRI} :
    c ∈ residualCands ent atoms ↔ c ∈ atoms ∧ c ≠ thing ∧ ent.contains c = false := by
  unfold residualCands
  let Inv (S : IRI → Prop) (acc : Std.HashSet IRI × Array IRI) : Prop :=
    ∀ x, (x ∈ acc.1 ↔ x ∈ acc.2) ∧ (x ∈ acc.2 ↔ S x ∧ x ≠ thing ∧ ent.contains x = false)
  have key : ∀ (L : List IRI) (S : IRI → Prop) (acc : Std.HashSet IRI × Array IRI), Inv S acc →
      Inv (fun x => S x ∨ x ∈ L) (L.foldl (fun (acc : Std.HashSet IRI × Array IRI) c =>
        if c != thing && !ent.contains c && !acc.1.contains c then (acc.1.insert c, acc.2.push c)
        else acc) acc) := by
    intro L
    induction L with
    | nil => intro S acc h x; simpa using h x
    | cons y rest ih =>
      intro S acc h
      have h' := ih (fun x => S x ∨ x = y)
        (if y != thing && !ent.contains y && !acc.1.contains y then (acc.1.insert y, acc.2.push y)
          else acc) (by
        intro x
        split
        · rename_i hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨hyT, hyE⟩, hyS⟩ := hc
          rw [Std.HashSet.mem_insert, Array.mem_push, beq_iff_eq]
          have hx := h x
          constructor
          · constructor
            · rintro (rfl | hx1); exact .inr rfl; exact .inl (hx.1.mp hx1)
            · rintro (hx1 | rfl); exact .inr (hx.1.mpr hx1); exact .inl rfl
          · constructor
            · rintro (hx1 | rfl)
              · obtain ⟨hs, ht, he⟩ := hx.2.mp hx1; exact ⟨.inl hs, ht, he⟩
              · exact ⟨.inr rfl, hyT, hyE⟩
            · rintro ⟨hs | rfl, ht, he⟩
              · exact .inl (hx.2.mpr ⟨hs, ht, he⟩)
              · exact .inr rfl
        · rename_i hc
          have hx := h x
          refine ⟨hx.1, ⟨fun hx1 => ?_, fun ⟨hs, ht, he⟩ => ?_⟩⟩
          · obtain ⟨hs, ht, he⟩ := hx.2.mp hx1; exact ⟨.inl hs, ht, he⟩
          · rcases hs with hs | rfl
            · exact hx.2.mpr ⟨hs, ht, he⟩
            · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', not_and,
                Bool.not_eq_false] at hc
              have := hc ⟨ht, he⟩
              exact hx.1.mp (Std.HashSet.contains_iff_mem.mp this))
      intro x
      have := h' x
      rw [List.foldl_cons]
      simp only [List.mem_cons] at this ⊢
      constructor
      · exact this.1
      · rw [this.2]
        constructor
        · rintro ⟨(hs | rfl) | hr, ht, he⟩
          · exact ⟨.inl hs, ht, he⟩
          · exact ⟨.inr (.inl rfl), ht, he⟩
          · exact ⟨.inr (.inr hr), ht, he⟩
        · rintro ⟨hs | rfl | hr, ht, he⟩
          · exact ⟨.inl (.inl hs), ht, he⟩
          · exact ⟨.inl (.inr rfl), ht, he⟩
          · exact ⟨.inr hr, ht, he⟩
  have := (key atoms (fun _ => False) ({}, #[]) (fun x => by simp)) c
  rw [this.2]
  simp

/-- Residual candidates miss no entailed output type outside the known ones. -/
def ResOK (o : Ontology) (inds : List IRI) (nset : Std.HashSet IRI)
    (ent : Std.HashMap IRI (Std.HashSet IRI)) (r : Std.HashMap IRI (List IRI)) : Prop :=
  (∀ a c, c ∈ r.getD a [] → c ∈ nset) ∧
  (∀ a ∈ inds, ∀ c, c ∈ nset → c ≠ thing → (ent.getD a {}).contains c = false → Inst o c a →
    c ∈ r.getD a [])

theorem initialResiduals_ok {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m)
    {nset : Std.HashSet IRI} (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing)
    (ent : Std.HashMap IRI (Std.HashSet IRI)) (inds : List IRI) :
    ResOK o inds nset ent (initialResiduals ent (ModelIndex.build m) (worldAtomsOf m nset) inds).1 := by
  -- the candidates of one individual
  have hcand : ∀ a c, c ∈ nset → c ≠ thing → (ent.getD a {}).contains c = false → Inst o c a →
      c ∈ residualCands (ent.getD a {})
        (worldAtomsOf m nset)[((ModelIndex.build m).indVal (.named a)).val]! := by
    intro a c hc hT he hi
    rw [mem_residualCands, ModelIndex.indVal_eq, mem_worldAtomsOf]
    exact ⟨⟨hc, atom_of_inst hm hi hT (hNC c hc).2⟩, hT, he⟩
  have hsub : ∀ a c, c ∈ residualCands (ent.getD a {})
      (worldAtomsOf m nset)[((ModelIndex.build m).indVal (.named a)).val]! → c ∈ nset := by
    intro a c h
    rw [mem_residualCands, mem_worldAtomsOf] at h
    exact h.1.1
  unfold initialResiduals
  let Inv (S : IRI → Prop) (acc : Std.HashMap IRI (List IRI) × Nat) : Prop :=
    (∀ a c, c ∈ acc.1.getD a [] → c ∈ nset) ∧
    (∀ a, S a → ∀ c, c ∈ nset → c ≠ thing → (ent.getD a {}).contains c = false → Inst o c a →
      c ∈ acc.1.getD a [])
  have key : ∀ (L : List IRI) (S : IRI → Prop) acc, Inv S acc →
      Inv (fun a => S a ∨ a ∈ L) (L.foldl (fun acc ind =>
        let cands := residualCands (ent.getD ind {})
          (worldAtomsOf m nset)[((ModelIndex.build m).indVal (.named ind)).val]!
        if !cands.isEmpty then (acc.1.insert ind cands.toList, acc.2 + cands.size) else acc) acc) := by
    intro L
    induction L with
    | nil => intro S acc h; exact ⟨h.1, fun a ha => h.2 a (by simpa using ha)⟩
    | cons y rest ih =>
      intro S acc h
      have h' := ih (fun a => S a ∨ a = y)
        (let cands := residualCands (ent.getD y {})
          (worldAtomsOf m nset)[((ModelIndex.build m).indVal (.named y)).val]!
        if !cands.isEmpty then (acc.1.insert y cands.toList, acc.2 + cands.size) else acc) (by
        dsimp only
        split
        · refine ⟨fun a c hc => ?_, fun a ha c hc hT he hi => ?_⟩
          · rw [Std.HashMap.getD_insert] at hc
            split at hc
            · rename_i hya
              have : y = a := beq_iff_eq.mp hya
              subst this
              exact hsub y c (Array.mem_toList_iff.mp hc)
            · exact h.1 a c hc
          · rw [Std.HashMap.getD_insert]
            split
            · rename_i hya
              have : y = a := beq_iff_eq.mp hya
              subst this
              exact Array.mem_toList_iff.mpr (hcand y c hc hT he hi)
            · rename_i hya
              rcases ha with ha | rfl
              · exact h.2 a ha c hc hT he hi
              · simp at hya
        · rename_i hne
          refine ⟨h.1, fun a ha c hc hT he hi => ?_⟩
          rcases ha with ha | rfl
          · exact h.2 a ha c hc hT he hi
          · have hm := hcand a c hc hT he hi
            have := Array.isEmpty_iff.mp (by simpa using hne)
            rw [this] at hm
            simp at hm)
      rw [List.foldl_cons]
      refine ⟨h'.1, fun a ha => h'.2 a ?_⟩
      rcases ha with ha | ha
      · exact .inl (.inl ha)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact .inl (.inr rfl)
        · exact .inr ha
  have := key inds (fun _ => False) ({}, 0) ⟨fun a c h => by simp at h, fun a h => h.elim⟩
  exact ⟨this.1, fun a ha => this.2 a (.inr ha)⟩

theorem pruneResiduals_ok {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) {mNeg : SROIQDModel} (hc : checkModel p mNeg = true)
    {nset : Std.HashSet IRI} (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing)
    {ent : Std.HashMap IRI (Std.HashSet IRI)} {inds : List IRI} {r : Std.HashMap IRI (List IRI)}
    (hr : ResOK o inds nset ent r) : ResOK o inds nset ent (pruneResiduals mNeg inds r).1 := by
  have hm : ModelOf o mNeg := modelOf_of_checkModel hn hc
  unfold pruneResiduals
  have key : ∀ (L : List IRI) (acc : Std.HashMap IRI (List IRI) × Bool), ResOK o inds nset ent acc.1 →
      ResOK o inds nset ent (L.foldl (fun acc ind =>
        let cur := acc.1.getD ind []
        if !cur.isEmpty then
          let wn := (ModelIndex.build mNeg).indVal (.named ind)
          let kept := cur.filter fun c => (ModelIndex.build mNeg).atomSet.contains (c, wn)
          if kept.length < cur.length then (acc.1.insert ind kept, true) else acc
        else acc) acc).1 := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons y rest ih =>
      intro acc h
      apply ih
      dsimp only
      split
      · split
        · refine ⟨fun a c hc => ?_, fun a ha c hcn hT he hi => ?_⟩
          · rw [Std.HashMap.getD_insert] at hc
            split at hc
            · rename_i hya
              have : y = a := beq_iff_eq.mp hya
              subst this
              exact h.1 y c (List.mem_filter.mp hc).1
            · exact h.1 a c hc
          · rw [Std.HashMap.getD_insert]
            split
            · rename_i hya
              have : y = a := beq_iff_eq.mp hya
              subst this
              refine List.mem_filter.mpr ⟨h.2 y ha c hcn hT he hi, ?_⟩
              rw [PackedIndex.contains, ModelIndex.atomSet_eq, ModelIndex.indVal_eq]
              exact atom_of_inst hm hi hT (hNC c hcn).2
            · exact h.2 a ha c hcn hT he hi
        · exact h
      · exact h
  exact key inds (r, false) hr

theorem negativeModels_checked {p : Problem} {w : Nat} {hints : List (IRI × Concept)}
    {mNeg : SROIQDModel} (h : mNeg ∈ negativeModels p w hints) : checkModel p mNeg = true := by
  unfold negativeModels at h
  split at h
  · rename_i m' hm' _
    rw [List.mem_singleton.mp h]; exact hm'
  · rw [mapIndependent_eq] at h
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp h
    obtain ⟨ch, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨m', hm'⟩, -, he⟩ := Option.map_eq_some_iff.mp hxe
    cases he
    exact hm'

theorem residualRounds_ok {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) {nset : Std.HashSet IRI}
    (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing) {ent : Std.HashMap IRI (Std.HashSet IRI)}
    {inds : List IRI} (w : Nat) :
    ∀ (k : Nat) (r : Std.HashMap IRI (List IRI)), ResOK o inds nset ent r →
      ResOK o inds nset ent (residualRounds p w inds k r) := by
  intro k
  induction k with
  | zero => intro r h; exact h
  | succ k ih =>
    intro r h
    unfold residualRounds
    dsimp only
    have hpr : ResOK o inds nset ent (pruneByModels (negativeModels p w (residualHints inds r)) inds r).1 := by
      unfold pruneByModels
      have key : ∀ (L : List SROIQDModel), (∀ x ∈ L, checkModel p x = true) →
          ∀ (acc : Std.HashMap IRI (List IRI) × Bool), ResOK o inds nset ent acc.1 →
          ResOK o inds nset ent (L.foldl (fun acc mNeg =>
            let r := pruneResiduals mNeg inds acc.1
            (r.1, acc.2 || r.2)) acc).1 := by
        intro L
        induction L with
        | nil => intro _ acc h; exact h
        | cons x rest ihL =>
          intro hL acc h
          exact ihL (fun y hy => hL y (List.mem_cons_of_mem _ hy)) _
            (pruneResiduals_ok hn (hL x (List.mem_cons_self ..)) hNC h)
      exact key _ (fun x hx => negativeModels_checked hx) _ h
    split
    · exact h
    · split
      · exact h
      · split
        · exact hpr
        · exact ih _ hpr

theorem residualsFor_ok {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) {m : SROIQDModel} (hm : ModelOf o m)
    {nset : Std.HashSet IRI} (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing)
    (ent : Std.HashMap IRI (Std.HashSet IRI)) (inds : List IRI) (w : Nat) :
    ResOK o inds nset ent
      (residualsFor p w ent (ModelIndex.build m) (worldAtomsOf m nset) inds) := by
  unfold residualsFor
  dsimp only
  split
  · exact residualRounds_ok hn hNC w 4 _ (initialResiduals_ok hm hNC ent inds)
  · exact initialResiduals_ok hm hNC ent inds

/-! ## 5. One individual -/

theorem mem_filterSet {E nset : Std.HashSet IRI} {x : IRI} :
    x ∈ E.fold (fun s c => if nset.contains c then s.insert c else s) ({} : Std.HashSet IRI) ↔
      x ∈ E ∧ x ∈ nset := by
  rw [Std.HashSet.fold_eq_foldl_toList, ← Std.HashSet.mem_toList (m := E)]
  have key : ∀ (L : List IRI) (s : Std.HashSet IRI),
      x ∈ L.foldl (fun s c => if nset.contains c then s.insert c else s) s ↔
        x ∈ s ∨ (x ∈ L ∧ x ∈ nset) := by
    intro L
    induction L with
    | nil => intro s; simp
    | cons y rest ih =>
      intro s
      rw [List.foldl_cons, ih]
      by_cases hy : nset.contains y = true
      · simp only [hy, ↓reduceIte]
        rw [Std.HashSet.mem_insert, beq_iff_eq]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact .inr ⟨List.mem_cons_self .., Std.HashSet.contains_iff_mem.mp hy⟩
          · exact .inl h
          · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact .inl (.inr h)
          · rcases List.mem_cons.mp h1 with rfl | h1
            · exact .inl (.inl rfl)
            · exact .inr ⟨h1, h2⟩
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact .inl h
          · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact .inl h
          · rcases List.mem_cons.mp h1 with rfl | h1
            · exact absurd (Std.HashSet.contains_iff_mem.mpr h2) hy
            · exact .inr ⟨h1, h2⟩
  rw [key]
  simp

theorem mem_initTypes {E : Std.HashSet IRI} {x : IRI} :
    let init := E.fold (fun (acc : Std.HashSet IRI × Array IRI) c =>
      if !acc.1.contains c then (acc.1.insert c, acc.2.push c) else acc) ({}, #[])
    (x ∈ init.1 ↔ x ∈ E) ∧ (x ∈ init.2 ↔ x ∈ E) := by
  intro init
  have key : ∀ (L : List IRI) (acc : Std.HashSet IRI × Array IRI), (∀ y, y ∈ acc.1 ↔ y ∈ acc.2) →
      let r := L.foldl (fun (acc : Std.HashSet IRI × Array IRI) c =>
        if !acc.1.contains c then (acc.1.insert c, acc.2.push c) else acc) acc
      (∀ y, y ∈ r.1 ↔ y ∈ r.2) ∧ (x ∈ r.2 ↔ x ∈ acc.2 ∨ x ∈ L) := by
    intro L
    induction L with
    | nil => intro acc h; simp [h]
    | cons y rest ih =>
      intro acc h
      have hstep : ∀ z, z ∈ (if !acc.1.contains y then (acc.1.insert y, acc.2.push y) else acc).1 ↔
          z ∈ (if !acc.1.contains y then (acc.1.insert y, acc.2.push y) else acc).2 := by
        intro z
        split
        · rw [Std.HashSet.mem_insert, Array.mem_push, beq_iff_eq, h z]
          exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
        · exact h z
      obtain ⟨h1, h2⟩ := ih _ hstep
      refine ⟨h1, ?_⟩
      rw [List.foldl_cons, h2]
      split
      · rename_i hc
        rw [Array.mem_push]
        simp only [List.mem_cons]
        constructor
        · rintro ((h | rfl) | h); exact .inl h; exact .inr (.inl rfl); exact .inr (.inr h)
        · rintro (h | rfl | h); exact .inl (.inl h); exact .inl (.inr rfl); exact .inr h
      · rename_i hc
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
        simp only [List.mem_cons]
        constructor
        · rintro (h | h); exact .inl h; exact .inr (.inr h)
        · rintro (h | rfl | h)
          · exact .inl h
          · exact .inl ((h x).mp (Std.HashSet.contains_iff_mem.mp hc))
          · exact .inr h
  have hk := key E.toList ({}, #[]) (fun y => by simp)
  have he : init = E.toList.foldl (fun (acc : Std.HashSet IRI × Array IRI) c =>
      if !acc.1.contains c then (acc.1.insert c, acc.2.push c) else acc) ({}, #[]) := by
    simp only [init, Std.HashSet.fold_eq_foldl_toList]
  rw [he]
  have h2 := hk.2
  simp only [Std.HashSet.mem_toList, Array.not_mem_empty, false_or] at h2
  exact ⟨(hk.1 x).trans h2, h2⟩

/-- The realizer's state for one individual: types and known entailments are correct, and every
    settled class that is a type has been listed. -/
def StInv (o : Ontology) (nset : Std.HashSet IRI) (ind : IRI)
    (st : Std.HashSet IRI × Array IRI × Std.HashSet IRI) : Prop :=
  (∀ x ∈ st.2.1, x ∈ nset ∧ Inst o x ind) ∧ (∀ x ∈ st.2.2, x ∈ nset ∧ Inst o x ind) ∧
  (∀ x ∈ st.1, Inst o x ind → x ∈ st.2.1)

def StGrow (st st' : Std.HashSet IRI × Array IRI × Std.HashSet IRI) : Prop :=
  (∀ x ∈ st.1, x ∈ st'.1) ∧ (∀ x ∈ st.2.1, x ∈ st'.2.1)

theorem StGrow.trans {a b c : Std.HashSet IRI × Array IRI × Std.HashSet IRI} (h1 : StGrow a b)
    (h2 : StGrow b c) : StGrow a c :=
  ⟨fun x hx => h2.1 x (h1.1 x hx), fun x hx => h2.2 x (h1.2 x hx)⟩

theorem addInstance_inv {o : Ontology} {nset : Std.HashSet IRI} {ind c : IRI}
    {superMap : Std.HashMap IRI (List IRI)} (hs : SupersSound o superMap)
    {st : Std.HashSet IRI × Array IRI × Std.HashSet IRI}
    (hst : (∀ x ∈ st.2.1, x ∈ nset ∧ Inst o x ind) ∧ (∀ x ∈ st.2.2, x ∈ nset ∧ Inst o x ind) ∧
      (∀ x ∈ st.1, x ≠ c → Inst o x ind → x ∈ st.2.1))
    (hc : c ∈ nset) (hi : Inst o c ind) :
    StInv o nset ind (addInstance nset superMap c st) ∧ StGrow st (addInstance nset superMap c st) := by
  unfold addInstance
  have key : ∀ (L : List IRI), (∀ x ∈ L, Ent o c x) → ∀ st' : Std.HashSet IRI × Array IRI × Std.HashSet IRI,
      StInv o nset ind st' → StGrow st st' →
      StInv o nset ind (L.foldl (fun (st : Std.HashSet IRI × Array IRI × Std.HashSet IRI) sup =>
        if nset.contains sup then
          let ent := st.2.2.insert sup
          if !st.1.contains sup then (st.1.insert sup, st.2.1.push sup, ent) else (st.1, st.2.1, ent)
        else st) st') ∧
      StGrow st (L.foldl (fun (st : Std.HashSet IRI × Array IRI × Std.HashSet IRI) sup =>
        if nset.contains sup then
          let ent := st.2.2.insert sup
          if !st.1.contains sup then (st.1.insert sup, st.2.1.push sup, ent) else (st.1, st.2.1, ent)
        else st) st') := by
    intro L
    induction L with
    | nil => intro _ st' h1 h2; exact ⟨h1, h2⟩
    | cons y rest ih =>
      intro hL st' h1 h2
      have hy := inst_sup hi (hL y (List.mem_cons_self ..))
      apply ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      · dsimp only
        split
        · rename_i hyn
          have hyn' := Std.HashSet.contains_iff_mem.mp hyn
          have hent : ∀ x ∈ st'.2.2.insert y, x ∈ nset ∧ Inst o x ind := by
            intro x hx
            rcases Std.HashSet.mem_insert.mp hx with hx | hx
            · have : y = x := beq_iff_eq.mp hx
              subst this; exact ⟨hyn', hy⟩
            · exact h1.2.1 x hx
          split
          · refine ⟨fun x hx => ?_, hent, fun x hx hxi => ?_⟩
            · rcases Array.mem_push.mp hx with hx | rfl
              · exact h1.1 x hx
              · exact ⟨hyn', hy⟩
            · rcases Std.HashSet.mem_insert.mp hx with hx | hx
              · have : y = x := beq_iff_eq.mp hx
                subst this; exact Array.mem_push.mpr (.inr rfl)
              · exact Array.mem_push.mpr (.inl (h1.2.2 x hx hxi))
          · exact ⟨h1.1, hent, h1.2.2⟩
        · exact h1
      · dsimp only
        split
        · split
          · exact ⟨fun x hx => Std.HashSet.mem_insert.mpr (.inr (h2.1 x hx)),
              fun x hx => Array.mem_push.mpr (.inl (h2.2 x hx))⟩
          · exact h2
        · exact h2
  apply key _ (fun x hx => hs c x hx)
  · refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hxi => ?_⟩
    · rcases Array.mem_push.mp hx with hx | rfl
      · exact hst.1 x hx
      · exact ⟨hc, hi⟩
    · rcases Std.HashSet.mem_insert.mp hx with hx | hx
      · have : c = x := beq_iff_eq.mp hx
        subst this; exact ⟨hc, hi⟩
      · exact hst.2.1 x hx
    · by_cases hxc : x = c
      · subst hxc; exact Array.mem_push.mpr (.inr rfl)
      · exact Array.mem_push.mpr (.inl (hst.2.2 x hx hxc hxi))
  · exact ⟨fun x hx => hx, fun x hx => Array.mem_push.mpr (.inl hx)⟩

/-- The ego neighborhoods are taken from `o`. -/
def EgoOK (o : Ontology) : Option ABoxEgoIndex → Prop
  | some eidx => EgoSound o eidx
  | none => True

theorem realizeCandStep_inv {o : Ontology} (hA : RealAgree o) {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?) {nset : Std.HashSet IRI}
    (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing) {superMap : Std.HashMap IRI (List IRI)}
    (hs : SupersSound o superMap) {ind c : IRI} (hc : c ∈ nset)
    {st st' : Std.HashSet IRI × Array IRI × Std.HashSet IRI} (hst : StInv o nset ind st)
    (h : realizeCandStep o idx egoIdx? nset superMap ind st c = some st') :
    StInv o nset ind st' ∧ StGrow st st' ∧ c ∈ st'.1 := by
  unfold realizeCandStep at h
  split at h
  · rename_i hseen
    cases h
    exact ⟨hst, ⟨fun _ h => h, fun _ h => h⟩, Std.HashSet.contains_iff_mem.mp hseen⟩
  · have hst1 : StGrow st (st.1.insert c, st.2.1, st.2.2) :=
      ⟨fun x hx => Std.HashSet.mem_insert.mpr (.inr hx), fun _ h => h⟩
    have hseen1 : c ∈ (st.1.insert c, st.2.1, st.2.2).1 := Std.HashSet.mem_insert_self
    split at h
    · rename_i hte
      cases h
      have hcE : c ∈ st.2.2 := by
        rcases Bool.or_eq_true_iff.mp hte with ht | ht
        · exact absurd (beq_iff_eq.mp ht) (hNC c hc).1
        · exact Std.HashSet.contains_iff_mem.mp ht
      have hcI := (hst.2.1 c hcE).2
      refine ⟨⟨fun x hx => ?_, hst.2.1, fun x hx hxi => ?_⟩,
        ⟨hst1.1, fun x hx => Array.mem_push.mpr (.inl hx)⟩, hseen1⟩
      · rcases Array.mem_push.mp hx with hx | rfl
        · exact hst.1 x hx
        · exact ⟨hc, hcI⟩
      · rcases Std.HashSet.mem_insert.mp hx with hx | hx
        · have : c = x := beq_iff_eq.mp hx
          subst this; exact Array.mem_push.mpr (.inr rfl)
        · exact Array.mem_push.mpr (.inl (hst.2.2 x hx hxi))
    · obtain ⟨isInst, hisInst, rfl⟩ := Option.map_eq_some_iff.mp h
      -- the decision is exact
      have hmod : ∀ e, decidesInstance fastConsistencyCheck (extractBotModuleWithIndex idx o
          (axiomSig (.classAssertion (.named c) (.named ind)))).1 c ind = some e →
          (e = true ↔ Inst o c ind) := fun e he =>
        fast_decides_inst_mod hA idx he
      have hdec : isInst = true ↔ Inst o c ind := by
        revert hisInst
        cases egoIdx? with
        | none => intro hisInst; exact hmod _ hisInst
        | some eidx =>
          intro hisInst
          dsimp only at hisInst
          split at hisInst
          · rename_i hloc
            cases hisInst
            simp only [true_iff]
            simp only [beq_iff_eq] at hloc
            have hego : ∀ ax ∈ eidx.egoOntology [ind], ax ∈ o := egoOntology_sub he [ind]
            have hmodsub := (extractBotModuleFast_valid (eidx.egoOntology [ind])
              (axiomSig (.classAssertion (.named c) (.named ind)))).subset
            exact inst_of_fast_sub hA (fun ax hax => hego ax (hmodsub ax hax)) hloc
          · exact hmod _ hisInst
      cases hb : isInst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hst.1, hst.2.1, fun x hx hxi => ?_⟩, hst1, hseen1⟩
        rcases Std.HashSet.mem_insert.mp hx with hx | hx
        · have : c = x := beq_iff_eq.mp hx
          subst this
          exact absurd (hdec.mpr hxi) (by simp [hb])
        · exact hst.2.2 x hx hxi
      · simp only [↓reduceIte]
        have hci := hdec.mp hb
        obtain ⟨h1, h2⟩ := addInstance_inv (st := (st.1.insert c, st.2.1, st.2.2)) hs
          ⟨hst.1, hst.2.1, fun x hx hxc hxi => by
            rcases Std.HashSet.mem_insert.mp hx with hx | hx
            · exact absurd (beq_iff_eq.mp hx).symm hxc
            · exact hst.2.2 x hx hxi⟩ hc hci
        exact ⟨h1, hst1.trans h2, h2.1 c hseen1⟩

theorem realizeCands_inv {o : Ontology} (hA : RealAgree o) {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?) {nset : Std.HashSet IRI}
    (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing) {superMap : Std.HashMap IRI (List IRI)}
    (hs : SupersSound o superMap) {ind : IRI} :
    ∀ (L : List IRI), (∀ c ∈ L, c ∈ nset) →
      ∀ (st st' : Std.HashSet IRI × Array IRI × Std.HashSet IRI), StInv o nset ind st →
        L.foldlM (realizeCandStep o idx egoIdx? nset superMap ind) st = some st' →
        StInv o nset ind st' ∧ StGrow st st' ∧ ∀ c ∈ L, c ∈ st'.1 := by
  intro L
  induction L with
  | nil =>
    intro _ st st' hst h
    cases h
    exact ⟨hst, ⟨fun _ h => h, fun _ h => h⟩, fun _ h => by cases h⟩
  | cons c rest ih =>
    intro hL st st' hst h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st1, h1, h2⟩ := h
    obtain ⟨i1, g1, s1⟩ := realizeCandStep_inv hA he hNC hs (hL c (List.mem_cons_self ..)) hst h1
    obtain ⟨i2, g2, s2⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) st1 st' i1 h2
    refine ⟨i2, g1.trans g2, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact g2.1 _ s1
    · exact s2 x hx

/-- With a model, the types of an individual are exact when every type that is not already known
    is a candidate. -/
theorem realizeIndModel_correct {o : Ontology} (hA : RealAgree o) {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?) {nset : Std.HashSet IRI}
    (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing) {superMap : Std.HashMap IRI (List IRI)}
    (hs : SupersSound o superMap) {subSet : Std.HashSet (IRI × IRI)}
    {ent : Std.HashMap IRI (Std.HashSet IRI)} (hent : TypesSound o ent) {m : SROIQDModel}
    {midx : ModelIndex m} {wa : Array (List IRI)} {residual? : Option (Std.HashMap IRI (List IRI))}
    {ind : IRI} {e : IndividualTypes}
    (hcands : let cands := match residual? with
        | some res => res.getD ind []
        | none => wa[(midx.indVal (.named ind)).val]!
      (∀ c ∈ cands, c ∈ nset) ∧
      ∀ c ∈ nset, Inst o c ind → (ent.getD ind {}).contains c = false → c ∈ cands)
    (h : realizeIndModel o idx egoIdx? nset superMap subSet ent midx wa residual? ind = some e) :
    e.individual = ind ∧ ∀ c, c ∈ e.allTypes ↔ c ∈ nset ∧ Inst o c ind := by
  unfold realizeIndModel at h
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, ?_⟩
  have finish : ∀ (cands : List IRI) (E : Std.HashSet IRI) (init : Std.HashSet IRI × Array IRI),
      (∀ x, x ∈ E ↔ x ∈ ent.getD ind {} ∧ x ∈ nset) →
      (∀ x, (x ∈ init.1 ↔ x ∈ E) ∧ (x ∈ init.2 ↔ x ∈ E)) →
      (∀ c ∈ cands, c ∈ nset) →
      (∀ c ∈ nset, Inst o c ind → (ent.getD ind {}).contains c = false → c ∈ cands) →
      cands.foldlM (realizeCandStep o idx egoIdx? nset superMap ind) (init.1, init.2, E) = some st →
      ∀ c, c ∈ st.2.1.toList ↔ c ∈ nset ∧ Inst o c ind := by
    intro cands E init hE hI' hc1 hc2 hst
    have hI : ∀ {x}, (x ∈ init.1 ↔ x ∈ E) ∧ (x ∈ init.2 ↔ x ∈ E) := fun {x} => hI' x
    have hEsound : ∀ x ∈ E, x ∈ nset ∧ Inst o x ind := fun x hx =>
      ⟨((hE x).mp hx).2, hent ind x ((hE x).mp hx).1⟩
    have hinv0 : StInv o nset ind (init.1, init.2, E) :=
      ⟨fun x hx => hEsound x ((hI (x := x)).2.mp hx), hEsound,
        fun x hx _ => (hI (x := x)).2.mpr ((hI (x := x)).1.mp hx)⟩
    obtain ⟨hinv, hgrow, hseen⟩ := realizeCands_inv hA he hNC hs cands hc1 _ st hinv0 hst
    intro c
    rw [Array.mem_toList_iff]
    refine ⟨fun hc => hinv.1 c hc, fun ⟨hc, hci⟩ => ?_⟩
    cases hcon : (ent.getD ind {}).contains c
    · exact hinv.2.2 c (hseen c (hc2 c hc hci hcon)) hci
    · exact hgrow.2 c ((hI (x := c)).2.mpr ((hE c).mpr ⟨Std.HashSet.contains_iff_mem.mp hcon, hc⟩))
  have hE : ∀ x, x ∈ (ent.getD ind {}).fold (fun s c => if nset.contains c then s.insert c else s)
      ({} : Std.HashSet IRI) ↔ x ∈ ent.getD ind {} ∧ x ∈ nset := fun x => mem_filterSet
  cases residual? with
  | none => exact finish _ _ _ hE (fun x => mem_initTypes) hcands.1 hcands.2 hst
  | some res => exact finish _ _ _ hE (fun x => mem_initTypes) hcands.1 hcands.2 hst

theorem realizePlain_inv {o : Ontology} (hA : RealAgree o) {idx : LocalityIndex}
    {nset : Std.HashSet IRI} (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing)
    {superMap : Std.HashMap IRI (List IRI)} (hs : SupersSound o superMap) {ind : IRI} :
    ∀ (L : List IRI), (∀ c ∈ L, c ∈ nset) → ∀ (st st' : Array IRI × Std.HashSet IRI),
      (∀ x ∈ st.1, x ∈ nset ∧ Inst o x ind) → (∀ x ∈ st.2, x ∈ nset ∧ Inst o x ind) →
      L.foldlM (realizePlainStep o idx nset superMap ind) st = some st' →
      (∀ x ∈ st'.1, x ∈ nset ∧ Inst o x ind) ∧ (∀ x ∈ st.1, x ∈ st'.1) ∧
      ∀ c ∈ L, Inst o c ind → c ∈ st'.1 := by
  intro L
  induction L with
  | nil =>
    intro _ st st' h1 _ h
    cases h
    exact ⟨h1, fun _ h => h, fun _ h => by cases h⟩
  | cons c rest ih =>
    intro hL st st' h1 h2 h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st1, hs1, hrest⟩ := h
    have hc := hL c (List.mem_cons_self ..)
    -- one step: sound, growing, and lists `c` when it is a type
    have step : (∀ x ∈ st1.1, x ∈ nset ∧ Inst o x ind) ∧ (∀ x ∈ st1.2, x ∈ nset ∧ Inst o x ind) ∧
        (∀ x ∈ st.1, x ∈ st1.1) ∧ (Inst o c ind → c ∈ st1.1) := by
      unfold realizePlainStep at hs1
      split at hs1
      · rename_i hte
        cases hs1
        have hcI : Inst o c ind := by
          rcases Bool.or_eq_true_iff.mp hte with ht | ht
          · exact absurd (beq_iff_eq.mp ht) (hNC c hc).1
          · exact (h2 c (Std.HashSet.contains_iff_mem.mp ht)).2
        refine ⟨fun x hx => ?_, h2, fun x hx => Array.mem_push.mpr (.inl hx),
          fun _ => Array.mem_push.mpr (.inr rfl)⟩
        rcases Array.mem_push.mp hx with hx | rfl
        · exact h1 x hx
        · exact ⟨hc, hcI⟩
      · obtain ⟨isInst, hisInst, rfl⟩ := Option.map_eq_some_iff.mp hs1
        have hdec := fast_decides_inst_mod hA idx hisInst
        cases hb : isInst
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨h1, h2, fun _ h => h, fun hci => absurd (hdec.mpr hci) (by simp [hb])⟩
        · simp only [↓reduceIte]
          have hci := hdec.mp hb
          refine ⟨fun x hx => ?_, ?_, fun x hx => Array.mem_push.mpr (.inl hx),
            fun _ => Array.mem_push.mpr (.inr rfl)⟩
          · rcases Array.mem_push.mp hx with hx | rfl
            · exact h1 x hx
            · exact ⟨hc, hci⟩
          · have inner : ∀ (S : List IRI) (e : Std.HashSet IRI), (∀ x ∈ S, Ent o c x) →
                (∀ x ∈ e, x ∈ nset ∧ Inst o x ind) →
                ∀ x ∈ S.foldl (fun e sup => if nset.contains sup then e.insert sup else e) e,
                  x ∈ nset ∧ Inst o x ind := by
              intro S
              induction S with
              | nil => intro e _ he x hx; exact he x hx
              | cons y ys ihS =>
                intro e hS he
                apply ihS _ (fun x hx => hS x (List.mem_cons_of_mem _ hx))
                dsimp only
                split
                · rename_i hy
                  intro x hx
                  rcases Std.HashSet.mem_insert.mp hx with hx | hx
                  · have : y = x := beq_iff_eq.mp hx
                    subst this
                    exact ⟨Std.HashSet.contains_iff_mem.mp hy, inst_sup hci (hS y (List.mem_cons_self ..))⟩
                  · exact he x hx
                · exact he
            apply inner _ _ (fun x hx => hs c x hx)
            intro x hx
            rcases Std.HashSet.mem_insert.mp hx with hx | hx
            · have : c = x := beq_iff_eq.mp hx
              subst this; exact ⟨hc, hci⟩
            · exact h2 x hx
    obtain ⟨s1, s2, g1, l1⟩ := step
    obtain ⟨r1, g2, l2⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) st1 st' s1 s2 hrest
    refine ⟨r1, fun x hx => g2 x (g1 x hx), fun x hx hxi => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact g2 _ (l1 hxi)
    · exact l2 x hx hxi

theorem realizeIndPlain_correct {o : Ontology} (hA : RealAgree o) {idx : LocalityIndex}
    {NC : List IRI} {nset : Std.HashSet IRI} (hN : ∀ c, c ∈ nset ↔ c ∈ NC)
    (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing) {superMap : Std.HashMap IRI (List IRI)}
    (hs : SupersSound o superMap) {subSet : Std.HashSet (IRI × IRI)}
    {ent : Std.HashMap IRI (Std.HashSet IRI)} (hent : TypesSound o ent) {ind : IRI}
    {e : IndividualTypes} (h : realizeIndPlain o idx NC nset superMap subSet ent ind = some e) :
    e.individual = ind ∧ ∀ c, c ∈ e.allTypes ↔ c ∈ nset ∧ Inst o c ind := by
  unfold realizeIndPlain at h
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨rfl, ?_⟩
  obtain ⟨r1, -, r3⟩ := realizePlain_inv hA hNC hs NC (fun c hc => (hN c).mpr hc) _ st
    (fun x hx => by simp at hx)
    (fun x hx => ⟨(mem_filterSet.mp hx).2, hent ind x (mem_filterSet.mp hx).1⟩) hst
  intro c
  dsimp only
  rw [Array.mem_toList_iff]
  exact ⟨fun hc => r1 c hc, fun ⟨hc, hci⟩ => r3 c ((hN c).mp hc) hci⟩

/-! ## 6. The realizer -/

/-- The checked positive ABox closure lists only entailed types. -/
theorem checkedClosureTypes_sound {o : Ontology} {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) {superMap : Std.HashMap IRI (List IRI)}
    (hs : SupersSound o superMap) (inds : List IRI) :
    TypesSound o (checkedClosureTypes p superMap inds) := by
  intro a c hc
  apply (normalizeWithDefs_entails_classAssertion_iff_models (fun _ ht => ht)
    (fun d => (DataRanges.lowerSmallRanges d).2) hn c a).mpr
  intro I hm
  have hsm : SmSound I superMap := fun x y hxy z hz =>
    (normalizeWithDefs_entails_subClass_iff_models (fun _ ht => ht)
      (fun d => (DataRanges.lowerSmallRanges d).2) hn x y).mp (hs x y hxy) I hm z hz
  exact (checkClosureLog_sound hm hsm _).1 a c hc

theorem realizeEntailedTypes_sound {o : Ontology} {p? : Option Problem}
    (hp : ∀ p, p? = some p → ∃ defs, normalizeWithDefs o = some (defs, p))
    {superMap : Std.HashMap IRI (List IRI)} (hs : SupersSound o superMap) (inds : List IRI) :
    TypesSound o (realizeEntailedTypes o p? superMap inds) := by
  unfold realizeEntailedTypes
  cases hp' : p? with
  | none => exact toldTypesByInd_sound hs
  | some p =>
    dsimp only
    cases hc : canHarvestStandardModel p with
    | false => exact toldTypesByInd_sound hs
    | true =>
      obtain ⟨defs, hn⟩ := hp p hp'
      exact checkedClosureTypes_sound hn hs inds

theorem realizeIndFn_correct {o : Ontology} (hA : RealAgree o) {idx : LocalityIndex}
    {egoIdx? : Option ABoxEgoIndex} (he : EgoOK o egoIdx?) {NC : List IRI} {nset : Std.HashSet IRI}
    (hN : ∀ c, c ∈ nset ↔ c ∈ NC) (hNC : ∀ c ∈ nset, c ≠ thing ∧ c ≠ nothing)
    {superMap : Std.HashMap IRI (List IRI)} (hs : SupersSound o superMap)
    {subSet : Std.HashSet (IRI × IRI)} {ent : Std.HashMap IRI (Std.HashSet IRI)}
    (hent : TypesSound o ent) {m? : Option SROIQDModel} (hm : ∀ m, m? = some m → ModelOf o m)
    {p? : Option Problem} (hp : ∀ p, p? = some p → ∃ defs, normalizeWithDefs o = some (defs, p))
    {w : Nat} {inds : List IRI} {ind : IRI} (hind : ind ∈ inds) {e : IndividualTypes}
    (h : realizeIndFn o idx egoIdx? NC nset superMap subSet ent m? p? w inds ind = some e) :
    e.individual = ind ∧ ∀ c, c ∈ e.allTypes ↔ c ∈ nset ∧ Inst o c ind := by
  unfold realizeIndFn at h
  cases hm' : m? with
  | none =>
    rw [hm'] at h
    exact realizeIndPlain_correct hA hN hNC hs hent h
  | some m =>
    rw [hm'] at h
    have hmo := hm m hm'
    refine realizeIndModel_correct hA he hNC hs hent ?_ h
    dsimp only
    cases hpp : p? with
    | none =>
      simp only [Option.map]
      refine ⟨fun c hc => ?_, fun c hc hci _ => ?_⟩
      · rw [ModelIndex.indVal_eq, mem_worldAtomsOf] at hc
        exact hc.1
      · rw [ModelIndex.indVal_eq, mem_worldAtomsOf]
        exact ⟨hc, atom_of_inst hmo hci (hNC c hc).1 (hNC c hc).2⟩
    | some p =>
      simp only [Option.map]
      obtain ⟨defs, hn⟩ := hp p hpp
      have hr := residualsFor_ok hn hmo hNC ent inds w
      exact ⟨fun c hc => hr.1 ind c hc, fun c hc hci hcon => hr.2 ind hind c hc (hNC c hc).1 hcon hci⟩

theorem realizeIndFn_direct {o : Ontology} {idx : LocalityIndex} {egoIdx? : Option ABoxEgoIndex}
    {NC : List IRI} {nset : Std.HashSet IRI} {superMap : Std.HashMap IRI (List IRI)}
    {subSet : Std.HashSet (IRI × IRI)} {ent : Std.HashMap IRI (Std.HashSet IRI)}
    {m? : Option SROIQDModel} {p? : Option Problem} {w : Nat} {inds : List IRI} {ind : IRI}
    {e : IndividualTypes}
    (h : realizeIndFn o idx egoIdx? NC nset superMap subSet ent m? p? w inds ind = some e) :
    e.directTypes = computeDirectTypesFast e.allTypes subSet := by
  unfold realizeIndFn at h
  split at h
  · unfold realizeIndModel at h
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · unfold realizeIndPlain at h
    obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-- The direct types are the types with no strictly more specific type, reading subsumption from
    the hierarchy's pairs. -/
theorem mem_computeDirectTypesFast {types : List IRI} {subs : List (IRI × IRI)} {c : IRI} :
    c ∈ computeDirectTypesFast types (Classifiers.setOfPairs subs) ↔
      c ∈ types ∧ ∀ d ∈ types, (d, c) ∈ subs → (c, d) ∈ subs := by
  have hset : ∀ p : IRI × IRI, (Classifiers.setOfPairs subs).contains p = true ↔ p ∈ subs := by
    intro p
    unfold Classifiers.setOfPairs
    have key : ∀ (l : List (IRI × IRI)) (s : Std.HashSet (IRI × IRI)),
        (l.foldl (fun s p => s.insert p) s).contains p = true ↔ s.contains p = true ∨ p ∈ l := by
      intro l
      induction l with
      | nil => intro s; simp
      | cons x xs ih =>
        intro s
        rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.mem_cons, Bool.or_eq_true,
          beq_iff_eq, eq_comm (a := x)]
        exact ⟨fun h => h.elim (fun h => h.elim (.inr ∘ .inl) .inl) (.inr ∘ .inr),
          fun h => h.elim (.inl ∘ .inr) fun h => h.elim (.inl ∘ .inl) .inr⟩
    rw [key]; simp
  unfold computeDirectTypesFast
  simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    Bool.not_eq_true', not_and, Bool.not_eq_false, hset]

theorem mem_collectOutputClasses {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {aux : Option IRI} {c : IRI} (h : c ∈ collectOutputClasses o decls aux) :
    c ∈ collectNamedClasses o decls := by
  unfold collectOutputClasses at h
  cases aux with
  | none => exact h
  | some a => exact (List.mem_filter.mp h).1

/-- **Realization from a hierarchy is sound and complete for the OWL 2 semantics** on a real-free
    ontology: each listed individual's types are exactly its entailed output classes. The
    hierarchy must be correct, the caller's model a model of the ontology and the caller's problem
    its normalization. -/
theorem realizeFromHierarchyWithModelRuntime_correct {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {hier : ClassHierarchy} {w : Nat}
    {vm? : Option SROIQDModel} {aux : Option IRI} {vp? : Option Problem} {NC : List IRI}
    {r : RealizationResult} (hA : RealAgree o)
    (hh : HierarchyCorrect realDatatypeMap o NC hier)
    (hm : ∀ m, vm? = some m → ModelOf o m)
    (hp : ∀ p, vp? = some p → ∃ defs, normalizeWithDefs o = some (defs, p))
    (h : realizeFromHierarchyWithModelRuntime o decls hier w vm? aux vp? = some r) :
    (r.consistent = false → ¬ Satisfiable realDatatypeMap o) ∧
    (r.consistent = true →
      Satisfiable realDatatypeMap o ∧
      (∀ e ∈ r.entries,
        e.individual ∈ collectNamedIndividuals o decls ∧
        (∀ c, c ∈ e.allTypes ↔ c ∈ collectOutputClasses o decls aux ∧
          Entails realDatatypeMap o [.classAssertion (.named c) (.named e.individual)]) ∧
        (∀ c ∈ e.directTypes, c ∈ e.allTypes)) ∧
      ∀ a ∈ collectNamedIndividuals o decls, ∃ e ∈ r.entries, e.individual = a) := by
  unfold realizeFromHierarchyWithModelRuntime at h
  dsimp only at h
  cases hcon : hier.consistent with
  | false =>
    rw [hcon] at h
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨fun _ => hh.1 hcon, fun hc => by cases hc⟩
  | true =>
    rw [hcon] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨entries, hentries, hr⟩ := h
    subst hr
    refine ⟨fun hc => absurd hc (by simp), fun _ => ⟨(hh.2 hcon).1, ?_⟩⟩
    dsimp only
    generalize hNC : collectOutputClasses o decls aux = NC' at hentries
    generalize hI : collectNamedIndividuals o decls = inds at hentries ⊢
    have hN : ∀ c, c ∈ NC'.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) ↔ c ∈ NC' := by
      intro c; rw [mem_foldl_insert]; simp
    have hNne : ∀ c ∈ NC'.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI),
        c ≠ thing ∧ c ≠ nothing := by
      intro c hc
      have := (hN c).mp hc
      rw [← hNC] at this
      exact ne_of_mem_collectNamedClasses (mem_collectOutputClasses this)
    have hs := supersSound_of_hierarchy hA hh hcon
    have hmo : ∀ m, (match vm? with
        | some m => some m
        | none => (proposeVerifiedModel o).map Prod.fst) = some m → ModelOf o m := by
      intro m hm'
      cases hv : vm? with
      | some m0 => rw [hv] at hm'; cases hm'; exact hm m hv
      | none =>
        rw [hv] at hm'
        obtain ⟨⟨m1, q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hm'
        cases he
        exact proposeVerifiedModel_modelOf hq
    have hpo : ∀ p, (match vp? with
        | some p => some p
        | none => if (match vm? with
            | some m => some m
            | none => (proposeVerifiedModel o).map Prod.fst).isSome then
            (normalizeWithDefs o).map Prod.snd else none) = some p →
        ∃ defs, normalizeWithDefs o = some (defs, p) := by
      intro p hp'
      cases hv : vp? with
      | some p0 => rw [hv] at hp'; cases hp'; exact hp p hv
      | none =>
        rw [hv] at hp'
        have key : ∀ b : Bool, (if b = true then Option.map Prod.snd (normalizeWithDefs o) else none) =
            some p → ∃ defs, normalizeWithDefs o = some (defs, p) := by
          intro b hb
          cases b
          · simp at hb
          · simp only [↓reduceIte] at hb
            obtain ⟨⟨defs, q⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
            cases he
            exact ⟨defs, hq⟩
        exact key _ hp'
    have he : EgoOK o (if inds.length ≥ 32 then some (ABoxEgoIndex.build o) else none) := by
      split
      · exact egoSound_build o
      · trivial
    have hrow : ∀ e ∈ entries, ∃ ind ∈ inds, ∃ (M : Option SROIQDModel) (P : Option Problem),
        (∀ m, M = some m → ModelOf o m) ∧ (∀ p, P = some p → ∃ defs, normalizeWithDefs o = some (defs, p)) ∧
        realizeIndFn o (LocalityIndex.build o)
          (if inds.length ≥ 32 then some (ABoxEgoIndex.build o) else none) NC'
          (NC'.foldl (fun s c => s.insert c) {}) (hierSuperMap hier)
          (Classifiers.setOfPairs hier.subsumptions)
          (realizeEntailedTypes o P (hierSuperMap hier) inds) M P w inds ind = some e := by
      intro e hmem
      split at hentries
      · obtain ⟨ind, hind, hf⟩ := (mapM_some_spec _ _ hentries).1 e hmem
        exact ⟨ind, hind, _, _, hmo, hpo, hf⟩
      · rw [mapIndependent_eq] at hentries
        obtain ⟨x, hx, hxe⟩ := (mapM_some_spec _ _ hentries).1 e hmem
        obtain ⟨ind, hind, rfl⟩ := List.mem_map.mp hx
        exact ⟨ind, hind, _, _, hmo, hpo, hxe⟩
    refine ⟨fun e hmem => ?_, fun a ha => ?_⟩
    · obtain ⟨ind, hind, M, P, hM, hP, hf⟩ := hrow e hmem
      have hent := realizeEntailedTypes_sound hP hs inds
      obtain ⟨hei, hty⟩ := realizeIndFn_correct hA he hN hNne hs hent hM hP hind hf
      have hdir : ∀ c ∈ e.directTypes, c ∈ e.allTypes := fun c hc => by
        rw [realizeIndFn_direct hf] at hc; exact (List.mem_filter.mp hc).1
      subst hei
      refine ⟨hind, fun c => ?_, hdir⟩
      rw [hty, hN, ← hA.inst, ← hNC]
      rfl
    · split at hentries
      · obtain ⟨e, hmem, hf⟩ := (mapM_some_spec _ _ hentries).2 a ha
        obtain ⟨hei, -⟩ := realizeIndFn_correct hA he hN hNne hs (realizeEntailedTypes_sound hpo hs inds)
          hmo hpo ha hf
        exact ⟨e, hmem, hei⟩
      · rw [mapIndependent_eq] at hentries
        obtain ⟨e, hmem, hf⟩ := (mapM_some_spec _ _ hentries).2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
        obtain ⟨hei, -⟩ := realizeIndFn_correct hA he hN hNne hs (realizeEntailedTypes_sound hpo hs inds)
          hmo hpo ha hf
        exact ⟨e, hmem, hei⟩

/-- The direct types are computed from all types and the hierarchy's subsumptions. -/
theorem realizeFromHierarchyWithModelRuntime_direct {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {hier : ClassHierarchy} {w : Nat}
    {vm? : Option SROIQDModel} {aux : Option IRI} {vp? : Option Problem} {r : RealizationResult}
    (h : realizeFromHierarchyWithModelRuntime o decls hier w vm? aux vp? = some r) :
    ∀ e ∈ r.entries,
      e.directTypes = computeDirectTypesFast e.allTypes (Classifiers.setOfPairs hier.subsumptions) := by
  unfold realizeFromHierarchyWithModelRuntime at h
  dsimp only at h
  split at h
  · cases h; intro e he; cases he
  · obtain ⟨entries, hentries, rfl⟩ := Option.map_eq_some_iff.mp h
    intro e hmem
    split at hentries
    · obtain ⟨ind, -, hf⟩ := (mapM_some_spec _ _ hentries).1 e hmem
      exact realizeIndFn_direct hf
    · rw [mapIndependent_eq] at hentries
      obtain ⟨x, hx, hxe⟩ := (mapM_some_spec _ _ hentries).1 e hmem
      obtain ⟨ind, -, rfl⟩ := List.mem_map.mp hx
      exact realizeIndFn_direct hxe

end Sabrina.OWL2.Classifiers




