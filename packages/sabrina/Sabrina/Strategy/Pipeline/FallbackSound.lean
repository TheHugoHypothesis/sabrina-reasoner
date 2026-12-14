import Sabrina.Strategy.Pipeline.Runtime
import Sabrina.Procedures.Classification.FastConsistencySound

/-! # The per-class tableau fallback is sound and complete

`classifyTableauFallback` decides consistency, unsatisfiable classes and named subsumptions with
`fastConsistencyCheck` on ⊥-modules, and saves calls with four kinds of extra information:

* told subsumers, closed transitively (`collectToldSups`): sound by construction;
* an initial model `initModel?` and a model of each class's module (`harvestInitModelInfo`): a
  world where `a` holds and `b` does not refutes `a ⊑ b`;
* classes outside the module's signature, which are not subsumers (`not_entails_sub_of_absent`);
* saturation seeds `sat?`, assumed valid (`SatSeedValid`).

`classifyTableauFallback_correct` states the result: on a real-free ontology, with a valid initial
model and valid seeds, the hierarchy is exact under the official semantics. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize

/-! ## 1. Named subsumption -/

private theorem realFree_of_subset {o x : Ontology} (ho : o.realFree = true) (hx : ∀ a ∈ x, a ∈ o) :
    x.realFree = true :=
  List.all_eq_true.mpr fun a ha => List.all_eq_true.mp ho a (hx a ha)

private theorem realFreeUnfolded_of_realFree {o : Ontology} (ho : o.realFree = true) :
    o.realFreeUnfolded = true := by
  simp [Ontology.realFreeUnfolded, ho]

/-- `o ⊨ a ⊑ b` for named classes, under `datatypeMap`. -/
def Ent (o : Ontology) (a b : IRI) : Prop :=
  Entails datatypeMap o [.subClassOf (.named a) (.named b)]

theorem ent_intro {o : Ontology} {a b : IRI}
    (h : ∀ j : Interpretation datatypeMap, satisfies j o → ∀ x, j.classes a x → j.classes b x) :
    Ent o a b := by
  rintro i ⟨assign, hs⟩
  refine ⟨assign, fun q hq => ?_⟩
  rw [List.mem_singleton.mp hq]
  exact h _ hs

theorem ent_elim {o : Ontology} {a b : IRI} (h : Ent o a b) {j : Interpretation datatypeMap}
    (hs : satisfies j o) {x : j.Object} (hx : j.classes a x) : j.classes b x := by
  obtain ⟨assign, hq⟩ := h j (satisfies_models hs)
  exact hq _ (List.mem_singleton_self _) x hx

theorem ent_refl (o : Ontology) (a : IRI) : Ent o a a := ent_intro fun _ _ _ hx => hx

theorem ent_trans {o : Ontology} {a b c : IRI} (hab : Ent o a b) (hbc : Ent o b c) : Ent o a c :=
  ent_intro fun _ hs _ hx => ent_elim hbc hs (ent_elim hab hs hx)

theorem ent_thing (o : Ontology) (a : IRI) : Ent o a thing :=
  ent_intro fun j _ x _ => j.thingExt x

theorem ent_of_unsat {o : Ontology} {a b : IRI} (h : Ent o a nothing) : Ent o a b :=
  ent_intro fun j hs _ hx => absurd (ent_elim h hs hx) (j.nothingExt _)

/-! ## 2. Told subsumers -/

/-- `b` is a named conjunct of a class expression. -/
def NamedConj (b : IRI) : ClassExpr → Prop
  | .named c => c = b
  | .intersection x y => NamedConj b x ∨ NamedConj b y
  | _ => False

theorem classes_of_namedConj {j : Interpretation datatypeMap} {x : j.Object} {b : IRI} :
    ∀ {e : ClassExpr}, NamedConj b e → classHolds j x e → j.classes b x
  | .named c, h, hx => by cases h; exact hx
  | .intersection l r, h, hx => h.elim (fun hl => classes_of_namedConj hl hx.1)
      (fun hr => classes_of_namedConj hr hx.2)

/-- Every told edge is between named classes of the set and is entailed. -/
def EdgesSound (o : Ontology) (nset : Std.HashSet IRI) (m : Std.HashMap IRI (Array IRI)) : Prop :=
  ∀ x y, y ∈ m.getD x #[] → x ∈ nset ∧ y ∈ nset ∧ Ent o x y

theorem edgesSound_empty (o : Ontology) (nset : Std.HashSet IRI) : EdgesSound o nset {} := by
  intro x y hy; simp at hy

theorem addToldEdge_sound {o : Ontology} {nset : Std.HashSet IRI} {m : Std.HashMap IRI (Array IRI)}
    (hm : EdgesSound o nset m) {a b : IRI} (hab : Ent o a b) :
    EdgesSound o nset (addToldEdge nset m a b) := by
  unfold addToldEdge
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    obtain ⟨⟨ha, hb⟩, _⟩ := hc
    intro x y hy
    rw [Std.HashMap.getD_alter] at hy
    split at hy
    · rename_i hax
      have hax' : a = x := beq_iff_eq.mp hax
      subst hax'
      simp only [Option.getD_some] at hy
      rcases Array.mem_push.mp hy with hy | rfl
      · exact hm a y (by rw [Std.HashMap.getD_eq_getD_getElem?]; exact hy)
      · exact ⟨Std.HashSet.contains_iff_mem.mp ha, Std.HashSet.contains_iff_mem.mp hb, hab⟩
    · exact hm x y hy
  · exact hm

theorem addToldConj_sound {o : Ontology} {nset : Std.HashSet IRI} {a : IRI} {sup : ClassExpr}
    (hsup : ∀ b, NamedConj b sup → Ent o a b) :
    ∀ {m : Std.HashMap IRI (Array IRI)}, EdgesSound o nset m →
      EdgesSound o nset (addToldConj nset m a sup) := by
  induction sup with
  | named b => intro m hm; exact addToldEdge_sound hm (hsup b rfl)
  | intersection l r ihl ihr =>
    intro m hm
    exact ihr (fun b hb => hsup b (Or.inr hb)) (ihl (fun b hb => hsup b (Or.inl hb)) hm)
  | _ => intro m hm; exact hm

theorem addToldAxiom_sound {o : Ontology} {nset : Std.HashSet IRI} {ax : Axiom} (hax : ax ∈ o)
    {m : Std.HashMap IRI (Array IRI)} (hm : EdgesSound o nset m) :
    EdgesSound o nset (addToldAxiom nset m ax) := by
  match ax, hax with
  | .subClassOf (.named a) sup, hax =>
    exact addToldConj_sound (fun b hb => ent_intro fun j hs x hx =>
      classes_of_namedConj hb (hs _ hax x hx)) hm
  | .equivalentClasses cs, hax =>
    simp only [addToldAxiom]
    have outer : ∀ (cs' : List ClassExpr), (∀ c ∈ cs', c ∈ cs) →
        ∀ (d : Std.HashMap IRI (Array IRI)), EdgesSound o nset d →
        EdgesSound o nset (cs'.foldl (fun d c₁ => match c₁ with
          | .named a => cs.foldl (fun d c₂ => addToldConj nset d a c₂) d
          | _ => d) d) := by
      intro cs' hsub
      induction cs' with
      | nil => intro d hd; exact hd
      | cons c₁ rest ih =>
        intro d hd
        simp only [List.foldl_cons]
        apply ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc))
        match c₁, hsub c₁ (List.mem_cons_self ..) with
        | .named a, ha =>
          have inner : ∀ (cs'' : List ClassExpr), (∀ c ∈ cs'', c ∈ cs) →
              ∀ (d : Std.HashMap IRI (Array IRI)), EdgesSound o nset d →
              EdgesSound o nset (cs''.foldl (fun d c₂ => addToldConj nset d a c₂) d) := by
            intro cs'' hsub''
            induction cs'' with
            | nil => intro d hd; exact hd
            | cons c₂ rest' ih' =>
              intro d hd
              simp only [List.foldl_cons]
              exact ih' (fun c hc => hsub'' c (List.mem_cons_of_mem _ hc)) _
                (addToldConj_sound (fun b hb => ent_intro fun j hs x hx =>
                  classes_of_namedConj hb ((hs _ hax (.named a) ha c₂
                    (hsub'' c₂ (List.mem_cons_self ..)) x).mp hx)) hd)
          exact inner cs (fun _ h => h) d hd
        | .complement _, _ | .union _ _, _ | .intersection _ _, _ | .oneOf _, _
        | .objectSome _ _, _ | .objectAll _ _, _ | .objectValue _ _, _ | .objectSelf _, _
        | .objectMin _ _ _, _ | .objectMax _ _ _, _ | .objectExact _ _ _, _
        | .dataSome _ _, _ | .dataAll _ _, _ | .dataValue _ _, _ | .dataMin _ _ _, _
        | .dataMax _ _ _, _ | .dataExact _ _ _, _ => exact hd
    exact outer cs (fun _ h => h) m hm
  | .subClassOf (.complement _) _, _ | .subClassOf (.union _ _) _, _
  | .subClassOf (.intersection _ _) _, _ | .subClassOf (.oneOf _) _, _
  | .subClassOf (.objectSome _ _) _, _ | .subClassOf (.objectAll _ _) _, _
  | .subClassOf (.objectValue _ _) _, _ | .subClassOf (.objectSelf _) _, _
  | .subClassOf (.objectMin _ _ _) _, _ | .subClassOf (.objectMax _ _ _) _, _
  | .subClassOf (.objectExact _ _ _) _, _ | .subClassOf (.dataSome _ _) _, _
  | .subClassOf (.dataAll _ _) _, _ | .subClassOf (.dataValue _ _) _, _
  | .subClassOf (.dataMin _ _ _) _, _ | .subClassOf (.dataMax _ _ _) _, _
  | .subClassOf (.dataExact _ _ _) _, _ => exact hm
  | .disjointClasses _, _ | .disjointUnion _ _, _ | .subObjectProperty _ _, _
  | .subObjectPropertyChain _ _, _ | .equivalentObjectProperties _, _
  | .disjointObjectProperties _, _ | .inverseObjectProperties _ _, _
  | .objectPropertyDomain _ _, _ | .objectPropertyRange _ _, _
  | .functionalObjectProperty _, _ | .inverseFunctionalObjectProperty _, _
  | .reflexiveObjectProperty _, _ | .irreflexiveObjectProperty _, _
  | .symmetricObjectProperty _, _ | .asymmetricObjectProperty _, _
  | .transitiveObjectProperty _, _ | .subDataProperty _ _, _
  | .equivalentDataProperties _, _ | .disjointDataProperties _, _
  | .dataPropertyDomain _ _, _ | .dataPropertyRange _ _, _ | .functionalDataProperty _, _
  | .datatypeDefinition _ _, _ | .hasKey _ _ _, _ | .classAssertion _ _, _
  | .objectAssertion _ _ _, _ | .negativeObjectAssertion _ _ _, _ | .dataAssertion _ _ _, _
  | .negativeDataAssertion _ _ _, _ | .sameIndividuals _, _ | .differentIndividuals _, _ => exact hm

theorem toldEdges_sound (o : Ontology) (nset : Std.HashSet IRI) :
    EdgesSound o nset (o.foldl (addToldAxiom nset) {}) := by
  have : ∀ (xs : Ontology), (∀ ax ∈ xs, ax ∈ o) → ∀ m, EdgesSound o nset m →
      EdgesSound o nset (xs.foldl (addToldAxiom nset) m) := by
    intro xs
    induction xs with
    | nil => intro _ m hm; exact hm
    | cons ax rest ih =>
      intro hsub m hm
      exact ih (fun a h => hsub a (List.mem_cons_of_mem _ h)) _
        (addToldAxiom_sound (hsub ax (List.mem_cons_self ..)) hm)
  exact this o (fun _ h => h) {} (edgesSound_empty o nset)

theorem toldClosure_sound {o : Ontology} {nset : Std.HashSet IRI} {direct : Std.HashMap IRI (Array IRI)}
    (hE : EdgesSound o nset direct) {a : IRI} :
    ∀ (fuel : Nat) (queue : List IRI) (vis : Std.HashSet IRI),
      (∀ x ∈ vis, x ∈ nset ∧ Ent o a x) → (∀ q ∈ queue, q ∈ vis) →
      ∀ x ∈ toldClosure direct fuel queue vis, x ∈ nset ∧ Ent o a x := by
  intro fuel
  induction fuel with
  | zero => intro queue vis hv _ x hx; exact hv x hx
  | succ n ih =>
    intro queue vis hv hq
    cases queue with
    | nil => intro x hx; exact hv x hx
    | cons cur rest =>
      simp only [toldClosure]
      have hcur := hv cur (hq cur (List.mem_cons_self ..))
      -- the expansion of `cur` keeps both invariants
      have step : ∀ (ys : List IRI), (∀ y ∈ ys, y ∈ direct.getD cur #[]) →
          ∀ (acc : Std.HashSet IRI × List IRI), (∀ x ∈ acc.1, x ∈ nset ∧ Ent o a x) →
            (∀ q ∈ acc.2, q ∈ acc.1) →
            let r := ys.foldl (fun (acc : Std.HashSet IRI × List IRI) nxt =>
              if acc.1.contains nxt then acc else (acc.1.insert nxt, nxt :: acc.2)) acc
            (∀ x ∈ r.1, x ∈ nset ∧ Ent o a x) ∧ (∀ q ∈ r.2, q ∈ r.1) := by
        intro ys
        induction ys with
        | nil => intro _ acc h1 h2; exact ⟨h1, h2⟩
        | cons y ys ihy =>
          intro hys acc h1 h2
          simp only [List.foldl_cons]
          apply ihy (fun z hz => hys z (List.mem_cons_of_mem _ hz))
          · split
            · exact h1
            · intro x hx
              rcases Std.HashSet.mem_insert.mp hx with hyx | hx
              · have hyx' : y = x := beq_iff_eq.mp hyx
                subst hyx'
                obtain ⟨_, hyn, hcy⟩ := hE cur y (hys y (List.mem_cons_self ..))
                exact ⟨hyn, ent_trans hcur.2 hcy⟩
              · exact h1 x hx
          · split
            · exact h2
            · intro q hq'
              rcases List.mem_cons.mp hq' with rfl | hq'
              · exact Std.HashSet.mem_insert.mpr (Or.inl (beq_self_eq_true q))
              · exact Std.HashSet.mem_insert.mpr (Or.inr (h2 q hq'))
      have hstep := step (direct.getD cur #[]).toList (fun y hy => Array.mem_toList_iff.mp hy)
        (vis, rest) hv (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
      rw [Array.foldl_toList] at hstep
      exact ih _ _ hstep.1 hstep.2

/-- Every told subsumer is a named class and is entailed. -/
def ToldSound (o : Ontology) (nset : Std.HashSet IRI) (T : Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
  ∀ a s, T[a]? = some s → ∀ x ∈ s, x ∈ nset ∧ Ent o a x

theorem collectToldSups_sound (o : Ontology) (namedClasses : List IRI) (nset : Std.HashSet IRI)
    (hnc : ∀ a ∈ namedClasses, a ∈ nset) :
    ToldSound o nset (collectToldSups o namedClasses nset) := by
  unfold collectToldSups
  have hE := toldEdges_sound o nset
  have : ∀ (cs : List IRI), (∀ a ∈ cs, a ∈ nset) → ∀ (closed : Std.HashMap IRI (Std.HashSet IRI)),
      ToldSound o nset closed →
      ToldSound o nset (cs.foldl (fun closed a =>
        let vis0 := ({} : Std.HashSet IRI).insert a
        let vis1 := if nset.contains thing then vis0.insert thing else vis0
        closed.insert a (toldClosure (o.foldl (addToldAxiom nset) {}) (nset.size + 2) [a] vis1))
        closed) := by
    intro cs
    induction cs with
    | nil => intro _ closed h; exact h
    | cons c rest ih =>
      intro hcs closed h
      simp only [List.foldl_cons]
      apply ih (fun a ha => hcs a (List.mem_cons_of_mem _ ha))
      intro a s hs x hx
      rw [Std.HashMap.getElem?_insert] at hs
      split at hs
      · rename_i hca
        have hca' : c = a := beq_iff_eq.mp hca
        subst hca'
        simp only [Option.some.injEq] at hs
        subst hs
        have hcn := hcs c (List.mem_cons_self ..)
        refine toldClosure_sound hE _ _ _ (fun y hy => ?_) (fun q hq => ?_) x hx
        · split at hy
          · rename_i hth
            rcases Std.HashSet.mem_insert.mp hy with hy | hy
            · have := beq_iff_eq.mp hy; subst this
              exact ⟨Std.HashSet.contains_iff_mem.mp hth, ent_thing o c⟩
            · rcases Std.HashSet.mem_insert.mp hy with hy | hy
              · have := beq_iff_eq.mp hy; subst this; exact ⟨hcn, ent_refl o _⟩
              · simp at hy
          · rcases Std.HashSet.mem_insert.mp hy with hy | hy
            · have := beq_iff_eq.mp hy; subst this; exact ⟨hcn, ent_refl o _⟩
            · simp at hy
        · rcases List.mem_singleton.mp hq with rfl
          split
          · exact Std.HashSet.mem_insert.mpr (Or.inr (Std.HashSet.mem_insert.mpr (Or.inl (beq_self_eq_true _))))
          · exact Std.HashSet.mem_insert.mpr (Or.inl (beq_self_eq_true _))
      · exact h a s hs x hx
  exact this namedClasses hnc {} (fun a s hs => by simp at hs)

/-! ## 3. Harvesting a model -/

theorem mem_foldl_insert {xs : List IRI} {s : Std.HashSet IRI} {c : IRI} :
    c ∈ xs.foldl (fun s c => s.insert c) s ↔ c ∈ s ∨ c ∈ xs := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    constructor
    · rintro ((rfl | h) | h) <;> simp_all
    · rintro (h | rfl | h) <;> simp_all

/-- `cls` lists exactly the classes of `nset` that hold at world `w`. -/
def WorldCls (m : SROIQDModel) (nset : Std.HashSet IRI) (w : m.graph.World) (cls : Array IRI) : Prop :=
  (∀ c ∈ cls, m.graph.atom c w = true) ∧ (∀ c ∈ nset, m.graph.atom c w = true → c ∈ cls)

/-- One step of `harvestByWorld`. -/
private def hbwStep (nset : Std.HashSet IRI) (m : SROIQDModel) (bw : Array (Array IRI))
    (cw : IRI × m.graph.World) : Array (Array IRI) :=
  if nset.contains cw.1 && cw.2.val < bw.size then bw.modify cw.2.val (·.push cw.1) else bw

private theorem hbwStep_getElem? (nset : Std.HashSet IRI) (m : SROIQDModel) (bw : Array (Array IRI))
    (cw : IRI × m.graph.World) (i : Nat) :
    (hbwStep nset m bw cw)[i]? =
      if nset.contains cw.1 ∧ cw.2.val = i then bw[i]?.map (·.push cw.1) else bw[i]? := by
  unfold hbwStep
  by_cases hc : nset.contains cw.1 = true
  · by_cases hi : cw.2.val = i
    · subst hi
      by_cases hs : cw.2.val < bw.size
      · simp [hc, hs, Array.getElem_modify]
      · simp [hc, hs]
    · simp only [hc, hi, and_false, ↓reduceIte, Bool.true_and]
      split <;> simp [Array.getElem?_modify, hi]
  · simp [hc]

theorem harvestByWorld_spec (m : SROIQDModel) (nset : Std.HashSet IRI) :
    ∀ cls ∈ harvestByWorld m nset, ∃ w, WorldCls m nset w cls := by
  have hfold : ∀ (xs : List (IRI × m.graph.World)) (bw : Array (Array IRI)) (i : Nat) (cls : Array IRI),
      (xs.foldl (hbwStep nset m) bw)[i]? = some cls →
      ∃ cls0, bw[i]? = some cls0 ∧
        (∀ c ∈ cls, c ∈ cls0 ∨ ∃ w : m.graph.World, w.val = i ∧ (c, w) ∈ xs) ∧
        (∀ c ∈ cls0, c ∈ cls) ∧
        (∀ c (w : m.graph.World), w.val = i → (c, w) ∈ xs → c ∈ nset → c ∈ cls) := by
    intro xs
    induction xs with
    | nil => intro bw i cls h; exact ⟨cls, h, fun c hc => Or.inl hc, fun _ h => h, fun _ _ _ h => by cases h⟩
    | cons x xs ih =>
      intro bw i cls h
      rw [List.foldl_cons] at h
      obtain ⟨cls1, h1, hs1, hm1, hc1⟩ := ih _ i cls h
      rw [hbwStep_getElem?] at h1
      split at h1
      · rename_i hx
        obtain ⟨cls0, h0, rfl⟩ := Option.map_eq_some_iff.mp h1
        refine ⟨cls0, h0, fun c hc => ?_, fun c hc => hm1 c (Array.mem_push.mpr (Or.inl hc)), ?_⟩
        · rcases hs1 c hc with hc | ⟨w, hw, hcw⟩
          · rcases Array.mem_push.mp hc with hc | rfl
            · exact Or.inl hc
            · exact Or.inr ⟨x.2, hx.2, List.mem_cons_self ..⟩
          · exact Or.inr ⟨w, hw, List.mem_cons_of_mem _ hcw⟩
        · intro c w hw hcw hcn
          rcases List.mem_cons.mp hcw with rfl | hcw
          · exact hm1 c (Array.mem_push.mpr (Or.inr rfl))
          · exact hc1 c w hw hcw hcn
      · rename_i hx
        refine ⟨cls1, h1, fun c hc => ?_, hm1, fun c w hw hcw hcn => ?_⟩
        · rcases hs1 c hc with hc | ⟨w, hw, hcw⟩
          · exact Or.inl hc
          · exact Or.inr ⟨w, hw, List.mem_cons_of_mem _ hcw⟩
        · rcases List.mem_cons.mp hcw with rfl | hcw
          · exact absurd ⟨Std.HashSet.contains_iff_mem.mpr hcn, hw⟩ hx
          · exact hc1 c w hw hcw hcn
  intro cls hcls
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hcls
  have hget := Array.getElem?_eq_getElem hi
  unfold harvestByWorld at hget hi
  obtain ⟨cls0, h0, hs, _, hc⟩ := hfold _ _ i _ hget
  have hsz : i < m.graph.additionalWorlds + 1 := by
    rcases Nat.lt_or_ge i (m.graph.additionalWorlds + 1) with h | h
    · exact h
    · rw [Array.getElem?_eq_none (by simpa using h)] at h0; cases h0
  have hcls0 : cls0 = #[] := by
    rw [Array.getElem?_replicate] at h0
    simp only [hsz, ↓reduceIte, Option.some.injEq] at h0
    exact h0.symm
  subst hcls0
  refine ⟨⟨i, hsz⟩, fun c hc => ?_, fun c hcn hat => ?_⟩
  · rcases hs c hc with hc | ⟨w, hw, hcw⟩
    · simp at hc
    · have : w = ⟨i, hsz⟩ := Fin.ext hw
      subst this
      simpa [Sabrina.RoleChains.Graph.atom, List.contains_iff_mem] using hcw
  · exact hc c ⟨i, hsz⟩ rfl (by simpa [Sabrina.RoleChains.Graph.atom, List.contains_iff_mem] using hat) hcn

/-- What `harvestInitModelInfo` promises: a listed class holds somewhere, and a named class missing
    from the possible subsumers of `a` is false at some world where `a` holds. -/
def HarvestOk (m : SROIQDModel) (nset : Std.HashSet IRI)
    (acc : Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI)) : Prop :=
  (∀ a ∈ acc.1, ∃ w, m.graph.atom a w = true) ∧
  (∀ a ps, acc.2[a]? = some ps → ∀ b ∈ nset, b ∉ ps →
    ∃ w, m.graph.atom a w = true ∧ m.graph.atom b w = false)

theorem mem_harvestWorldSet {nset : Std.HashSet IRI} {cls : Array IRI} {c : IRI} (hc : c ∈ cls) :
    c ∈ harvestWorldSet nset cls := by
  have h0 : c ∈ cls.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) := by
    rw [← Array.foldl_toList]; exact mem_foldl_insert.mpr (Or.inr (Array.mem_toList_iff.mpr hc))
  unfold harvestWorldSet
  split
  · exact Std.HashSet.mem_insert.mpr (Or.inr h0)
  · exact h0

theorem harvestWorld_ok {m : SROIQDModel} {nset : Std.HashSet IRI} {w : m.graph.World}
    {cls : Array IRI} (hw : WorldCls m nset w cls) {acc} (hacc : HarvestOk m nset acc) :
    HarvestOk m nset (harvestWorld nset acc cls) := by
  unfold harvestWorld
  split
  · exact hacc
  · rw [← Array.foldl_toList]
    have : ∀ (xs : List IRI), (∀ a ∈ xs, a ∈ cls) → ∀ acc, HarvestOk m nset acc →
        HarvestOk m nset (xs.foldl (fun (acc : Std.HashSet IRI × Std.HashMap IRI (Std.HashSet IRI)) a =>
          (acc.1.insert a, match acc.2[a]? with
            | none => acc.2.insert a (harvestWorldSet nset cls)
            | some prev => acc.2.insert a (prev.filter (harvestWorldSet nset cls).contains))) acc) := by
      intro xs
      induction xs with
      | nil => intro _ acc h; exact h
      | cons a xs ih =>
        intro hxs acc ⟨h1, h2⟩
        rw [List.foldl_cons]
        apply ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        have ha : a ∈ cls := hxs a (List.mem_cons_self ..)
        have haw := hw.1 a ha
        -- `b` missing from the world set is false at `w`
        have hout : ∀ b ∈ nset, b ∉ harvestWorldSet nset cls → m.graph.atom b w = false := by
          intro b hb hnot
          cases hab : m.graph.atom b w with
          | false => rfl
          | true => exact absurd (mem_harvestWorldSet (hw.2 b hb hab)) hnot
        refine ⟨fun x hx => ?_, fun x ps hps b hb hnot => ?_⟩
        · rcases Std.HashSet.mem_insert.mp hx with hx | hx
          · rw [← beq_iff_eq.mp hx]; exact ⟨w, haw⟩
          · exact h1 x hx
        · simp only at hps
          cases hprev : acc.2[a]? with
          | none =>
            rw [hprev, Std.HashMap.getElem?_insert] at hps
            split at hps
            · rename_i hax
              have hax' : a = x := beq_iff_eq.mp hax
              subst hax'
              cases hps; exact ⟨w, haw, hout b hb hnot⟩
            · exact h2 x ps hps b hb hnot
          | some prev =>
            rw [hprev, Std.HashMap.getElem?_insert] at hps
            split at hps
            · rename_i hax
              have hax' : a = x := beq_iff_eq.mp hax
              subst hax'
              cases hps
              by_cases hbp : b ∈ prev
              · by_cases hbw : b ∈ harvestWorldSet nset cls
                · exact absurd (Std.HashSet.mem_filter.mpr ⟨hbp, by
                    rw [Std.HashSet.get_eq]; exact Std.HashSet.contains_iff_mem.mpr hbw⟩) hnot
                · exact ⟨w, haw, hout b hb hbw⟩
              · exact h2 a prev hprev b hb hbp
            · exact h2 x ps hps b hb hnot
    exact this cls.toList (fun a h => Array.mem_toList_iff.mp h) acc hacc

theorem harvestInitModelInfo_ok (m : SROIQDModel) (nset : Std.HashSet IRI) :
    HarvestOk m nset (harvestInitModelInfo m nset) := by
  unfold harvestInitModelInfo
  rw [← Array.foldl_toList]
  have hspec := harvestByWorld_spec m nset
  have : ∀ (xs : List (Array IRI)), (∀ cls ∈ xs, cls ∈ harvestByWorld m nset) → ∀ acc,
      HarvestOk m nset acc → HarvestOk m nset (xs.foldl (harvestWorld nset) acc) := by
    intro xs
    induction xs with
    | nil => intro _ acc h; exact h
    | cons cls xs ih =>
      intro hxs acc hacc
      obtain ⟨w, hw⟩ := hspec cls (hxs cls (List.mem_cons_self ..))
      exact ih (fun c hc => hxs c (List.mem_cons_of_mem _ hc)) _ (harvestWorld_ok hw hacc)
  exact this _ (fun c h => Array.mem_toList_iff.mp h) _ ⟨fun a h => by simp at h, fun a ps h => by simp at h⟩

/-! ## 4. A checked model refutes subsumptions -/

/-- `m` is a model of the normalized ontology. -/
def ModelOf (o : Ontology) (m : SROIQDModel) : Prop :=
  ∃ defs p, normalizeWithDefs o = some (defs, p) ∧ p.Models m.toInterpretation

theorem modelOf_of_checkModel {o : Ontology} {m : SROIQDModel} {defs : DatatypeDefs} {p : Problem}
    (hn : normalizeWithDefs o = some (defs, p)) (hc : checkModel p m = true) : ModelOf o m :=
  ⟨defs, p, hn, checkModel_models hc⟩

theorem classes_toInterpretation {m : SROIQDModel} {a : IRI} (haN : a ≠ nothing) {w : m.graph.World}
    (ha : m.graph.atom a w = true) : m.toInterpretation.classes a w := by
  by_cases hT : a = thing
  · subst hT; simp
  · simp [hT, haN, ha]

theorem not_ent_of_model {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m) {a b : IRI}
    (haN : a ≠ nothing) (hbT : b ≠ thing)
    {w : m.graph.World} (ha : m.graph.atom a w = true) (hb : m.graph.atom b w = false) :
    ¬ Ent o a b := by
  obtain ⟨defs, p, hn, hc⟩ := hm
  intro he
  have := (normalizeWithDefs_entails_subClass_iff_models (fun _ ht => ht)
    (fun d => (DataRanges.lowerSmallRanges d).2) hn a b).mp he m.toInterpretation
    hc w (classes_toInterpretation haN ha)
  by_cases hbN : b = nothing
  · subst hbN; exact m.toInterpretation.nothingExt w this
  · simp [hbT, hbN, hb] at this

theorem harvest_not_ent {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m) {nset : Std.HashSet IRI}
    {a b : IRI} {ps : Std.HashSet IRI} (hps : (harvestInitModelInfo m nset).2[a]? = some ps)
    (hb : b ∈ nset) (hnot : b ∉ ps) (haN : a ≠ nothing) (hbT : b ≠ thing) : ¬ Ent o a b := by
  obtain ⟨w, hwa, hwb⟩ := (harvestInitModelInfo_ok m nset).2 a ps hps b hb hnot
  exact not_ent_of_model hm haN hbT hwa hwb

/-- A class that holds at a world of a model is satisfiable. -/
theorem harvest_sat {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m) {nset : Std.HashSet IRI}
    {a : IRI} (ha : a ∈ (harvestInitModelInfo m nset).1) (haN : a ≠ nothing) :
    ¬ Ent o a nothing := by
  obtain ⟨w, hw⟩ := (harvestInitModelInfo_ok m nset).1 a ha
  have hNT : nothing ≠ thing := by decide
  intro he
  obtain ⟨defs, p, hn, hc⟩ := hm
  have := (normalizeWithDefs_entails_subClass_iff_models (fun _ ht => ht)
    (fun d => (DataRanges.lowerSmallRanges d).2) hn a nothing).mp he m.toInterpretation
    hc w (classes_toInterpretation haN hw)
  exact m.toInterpretation.nothingExt w this

/-- A model gives consistency: `owl:Thing` is not empty. -/
theorem satisfiable_of_modelOf {o : Ontology} {m : SROIQDModel} (hm : ModelOf o m) :
    Satisfiable datatypeMap o := by
  obtain ⟨defs, p, hn, hc⟩ := hm
  have hTN : thing ≠ nothing := by decide
  refine Classical.byContradiction fun hns => ?_
  have he : Ent o thing nothing := fun i hi => absurd ⟨i, hi⟩ hns
  have := (normalizeWithDefs_entails_subClass_iff_models (fun _ ht => ht)
    (fun d => (DataRanges.lowerSmallRanges d).2) hn thing nothing).mp he m.toInterpretation
    hc ⟨0, Nat.zero_lt_succ _⟩ (by simp)
  exact m.toInterpretation.nothingExt _ this

/-- The model `proposeClassModel` returns is a model of the module. -/
theorem proposeClassModel_modelOf {mod : Ontology} {a : IRI} {m : SROIQDModel}
    (h : proposeClassModel mod a = some m) : ModelOf mod m := by
  unfold proposeClassModel at h
  split at h
  · cases h
  · rename_i defs p hn
    split at h
    · rename_i q _
      dsimp only at h
      split at h
      · split at h
        · rename_i m' _
          split at h
          · rename_i hck
            cases h
            have hc := checkModel_models (Bool.and_eq_true_iff.mp hck).2
            exact ⟨defs, p, hn, by cases hc; constructor <;> assumption⟩
          · cases h
        · cases h
      · cases h
    · cases h

/-! ## 5. Told subsumers are complete for reflexivity and `owl:Thing` -/

theorem toldClosure_mono {direct : Std.HashMap IRI (Array IRI)} :
    ∀ (fuel : Nat) (queue : List IRI) (vis : Std.HashSet IRI),
      ∀ x ∈ vis, x ∈ toldClosure direct fuel queue vis := by
  intro fuel
  induction fuel with
  | zero => intro _ _ x hx; exact hx
  | succ n ih =>
    intro queue vis x hx
    cases queue with
    | nil => exact hx
    | cons cur rest =>
      simp only [toldClosure]
      apply ih
      have step : ∀ (ys : List IRI) (acc : Std.HashSet IRI × List IRI), x ∈ acc.1 →
          x ∈ (ys.foldl (fun (acc : Std.HashSet IRI × List IRI) nxt =>
            if acc.1.contains nxt then acc else (acc.1.insert nxt, nxt :: acc.2)) acc).1 := by
        intro ys
        induction ys with
        | nil => intro _ h; exact h
        | cons y ys ihy =>
          intro acc h
          apply ihy
          dsimp only
          split
          · exact h
          · exact Std.HashSet.mem_insert.mpr (Or.inr h)
      have := step (direct.getD cur #[]).toList (vis, rest) hx
      rwa [Array.foldl_toList] at this

theorem collectToldSups_complete (o : Ontology) (namedClasses : List IRI) (nset : Std.HashSet IRI)
    {a : IRI} (ha : a ∈ namedClasses) :
    ∃ s, (collectToldSups o namedClasses nset)[a]? = some s ∧ a ∈ s ∧ (thing ∈ nset → thing ∈ s) := by
  unfold collectToldSups
  let V := fun a =>
    let vis0 := ({} : Std.HashSet IRI).insert a
    let vis1 := if nset.contains thing then vis0.insert thing else vis0
    toldClosure (o.foldl (addToldAxiom nset) {}) (nset.size + 2) [a] vis1
  have hV : a ∈ V a ∧ (thing ∈ nset → thing ∈ V a) := by
    refine ⟨toldClosure_mono _ _ _ a ?_, fun ht => toldClosure_mono _ _ _ thing ?_⟩
    · split
      · exact Std.HashSet.mem_insert.mpr (Or.inr (Std.HashSet.mem_insert.mpr (Or.inl (beq_self_eq_true _))))
      · exact Std.HashSet.mem_insert.mpr (Or.inl (beq_self_eq_true _))
    · rw [ite_eq_left (Std.HashSet.contains_iff_mem.mpr ht)]
      exact Std.HashSet.mem_insert.mpr (Or.inl (beq_self_eq_true _))
  -- after the fold every processed key maps to its closure
  have : ∀ (cs : List IRI) (closed : Std.HashMap IRI (Std.HashSet IRI)),
      (∀ k v, closed[k]? = some v → v = V k) →
      (∀ k v, (cs.foldl (fun closed a => closed.insert a (V a)) closed)[k]? = some v → v = V k) ∧
      (∀ k ∈ cs, ((cs.foldl (fun closed a => closed.insert a (V a)) closed)[k]?).isSome) := by
    intro cs
    induction cs with
    | nil => intro closed h; exact ⟨h, fun _ h => by cases h⟩
    | cons c rest ih =>
      intro closed h
      have h' : ∀ k v, (closed.insert c (V c))[k]? = some v → v = V k := by
        intro k v hk
        rw [Std.HashMap.getElem?_insert] at hk
        split at hk
        · rename_i hck; cases hk; rw [beq_iff_eq.mp hck]
        · exact h k v hk
      obtain ⟨ih1, ih2⟩ := ih _ h'
      refine ⟨ih1, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · simp only [List.foldl_cons]
        -- keys only accumulate
        have keep : ∀ (ys : List IRI) (m : Std.HashMap IRI (Std.HashSet IRI)), (m[k]?).isSome →
            ((ys.foldl (fun closed a => closed.insert a (V a)) m)[k]?).isSome := by
          intro ys
          induction ys with
          | nil => intro _ h; exact h
          | cons y ys ihy =>
            intro m hm
            apply ihy
            rw [Std.HashMap.getElem?_insert]
            split <;> simp_all
        exact keep rest _ (by simp)
      · exact ih2 k hk
  obtain ⟨h1, h2⟩ := this namedClasses {} (fun k v h => by simp at h)
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (h2 a ha)
  have := h1 a s hs
  subst this
  exact ⟨_, hs, hV⟩

/-! ## 6. Set helpers -/

theorem mem_fold_insert {s init : Std.HashSet IRI} {x : IRI} :
    x ∈ s.fold (fun s x => s.insert x) init ↔ x ∈ init ∨ x ∈ s := by
  rw [Std.HashSet.fold_eq_foldl_toList, mem_foldl_insert, Std.HashSet.mem_toList]

theorem mem_addSatSups {nset s : Std.HashSet IRI} {xs : Array IRI} {x : IRI} :
    x ∈ addSatSups nset s xs ↔ x ∈ s ∨ (x ∈ xs ∧ x ∈ nset) := by
  unfold addSatSups
  rw [← Array.foldl_toList]
  have : ∀ (ys : List IRI) (s : Std.HashSet IRI),
      x ∈ ys.foldl (fun s b => if nset.contains b then s.insert b else s) s ↔
        x ∈ s ∨ (x ∈ ys ∧ x ∈ nset) := by
    intro ys
    induction ys with
    | nil => intro s; simp
    | cons y ys ih =>
      intro s
      rw [List.foldl_cons, ih]
      split
      · rename_i hy
        rw [Std.HashSet.mem_insert, beq_iff_eq]
        have hy' := Std.HashSet.contains_iff_mem.mp hy
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨List.mem_cons_self .., hy'⟩
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp h1 with rfl | h1
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨h1, h2⟩
      · rename_i hy
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp h1 with rfl | h1
            · exact absurd (Std.HashSet.contains_iff_mem.mpr h2) hy
            · exact Or.inr ⟨h1, h2⟩
  simpa [Array.mem_toList_iff] using this xs.toList s

/-! ## 7. Module transfer for named subsumption -/

theorem axiomSig_sub_subset {σ : Sig} {a b : IRI} (ha : (exprSig (.named a)).Subset σ)
    (hb : b = thing ∨ b = nothing ∨ σ.hasCls b = true) :
    (axiomSig (.subClassOf (.named a) (.named b))).Subset σ := by
  show ((exprSig (.named a)).union (Sig.empty.addCls b)).Subset σ
  generalize exprSig (.named a) = A at ha ⊢
  by_cases hs : b = thing ∨ b = nothing
  · have he : Sig.empty.addCls b = Sig.empty := by
      rcases hs with rfl | rfl <;> simp [Sig.addCls]
    rw [he]
    exact ha
  · have hbσ : σ.hasCls b = true := by
      rcases hb with h | h | h
      · exact absurd (Or.inl h) hs
      · exact absurd (Or.inr h) hs
      · exact h
    have hbT : (b == thing || b == nothing) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact not_or.mp hs
    have he : Sig.empty.addCls b = { Sig.empty with cls := [b] } := by
      simp [Sig.addCls, hbT, addUnique, Sig.empty]
    rw [he]
    refine ⟨fun c hc => ?_, fun r hr => ha.2.1 r hr, fun p hp => ha.2.2 p hp⟩
    simp only [Sig.union, Sig.hasCls, List.foldl_cons, List.foldl_nil, List.contains_iff_mem,
      mem_addUnique] at hc
    rcases hc with rfl | hc
    · exact hbσ
    · exact ha.1 c (by simpa [Sig.hasCls] using hc)

theorem module_ent_iff {idx : LocalityIndex} {o : Ontology} {a b : IRI}
    (hb : b = thing ∨ b = nothing ∨
      (extractBotModuleWithIndex idx o (exprSig (.named a))).2.hasCls b = true) :
    Ent o a b ↔ Ent (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a b := by
  have hv := extractBotModuleWithIndex_valid idx o (exprSig (.named a))
  exact hv.entails_iff_of_signature fun q hq => by
    rw [List.mem_singleton.mp hq]; exact axiomSig_sub_subset hv.seedSub hb

/-- The oracle on `a`'s module decides `o ⊨ a ⊑ b` when the two datatype maps agree on `o`:
    `fastConsistencyCheck` is exact under `realDatatypeMap` on every input
    (`fastConsistencyCheck_exact`), the module keeps the entailment under any map, and the
    agreement brings it back to `datatypeMap`. -/
theorem fast_decides_mod {idx : LocalityIndex} {o : Ontology} (hA : RealAgree o) {a b : IRI}
    (hb : b = thing ∨ b = nothing ∨
      (extractBotModuleWithIndex idx o (exprSig (.named a))).2.hasCls b = true) {e : Bool}
    (h : decidesSubsumption fastConsistencyCheck
      (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a b = some e) :
    e = true ↔ Ent o a b := by
  have hv := extractBotModuleWithIndex_valid idx o (exprSig (.named a))
  rw [decidesSubsumption_iff_on (dm := realDatatypeMap) (fun hs => fastConsistencyCheck_exact hs) h,
    ← hv.entails_iff_of_signature (d := realDatatypeMap) (fun q hq => by
      rw [List.mem_singleton.mp hq]; exact axiomSig_sub_subset hv.seedSub hb)]
  exact (hA.sub a b).symm

/-! ## 8. One class -/

theorem fast_decides_sub {o x : Ontology} (ho : o.realFree = true) (hx : ∀ ax ∈ x, ax ∈ o)
    {a b : IRI} {e : Bool} (h : decidesSubsumption fastConsistencyCheck x a b = some e) :
    e = true ↔ Ent x a b := by
  refine decidesSubsumption_iff_on (fun hs => fastConsistencyCheck_sound_datatypeMap ?_ hs) h
  simp only [Ontology.realFreeUnfolded, Ontology.realFree, List.all_cons, Bool.or_eq_true,
    Bool.and_eq_true]
  left
  exact ⟨rfl, realFree_of_subset ho hx⟩

theorem checkCands_spec {o modA : Ontology} {a : IRI} {nset : Std.HashSet IRI}
    {T : Std.HashMap IRI (Std.HashSet IRI)} (hT : ToldSound o nset T) :
    ∀ (L : List IRI), (∀ b ∈ L, b ∈ nset) →
      (∀ b ∈ L, ∀ e, decidesSubsumption fastConsistencyCheck modA a b = some e →
        (e = true ↔ Ent o a b)) →
      ∀ (E R : Std.HashSet IRI), (∀ x ∈ E, x ∈ nset ∧ Ent o a x) → checkCands modA a T E L = some R →
      (∀ x ∈ R, x ∈ nset ∧ Ent o a x) ∧ (∀ x ∈ E, x ∈ R) ∧ (∀ b ∈ L, Ent o a b → b ∈ R) := by
  intro L
  induction L with
  | nil => intro _ _ E R hE h; cases h; exact ⟨hE, fun _ h => h, fun _ h => by cases h⟩
  | cons b bs ih =>
    intro hL hdec E R hE h
    have hL' := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hdec' := fun x hx => hdec x (List.mem_cons_of_mem _ hx)
    simp only [checkCands, Observability.timed_eq] at h
    split at h
    · rename_i hb
      obtain ⟨h1, h2, h3⟩ := ih hL' hdec' E R hE h
      refine ⟨h1, h2, fun x hx hent => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h2 x (Std.HashSet.contains_iff_mem.mp hb)
      · exact h3 x hx hent
    · cases hd : decidesSubsumption fastConsistencyCheck modA a b with
      | none => rw [hd] at h; cases h
      | some e =>
        rw [hd] at h
        simp only [Option.bind_some] at h
        have hiff := hdec b (List.mem_cons_self ..) e hd
        cases e with
        | true =>
          simp only [↓reduceIte] at h
          have hab := hiff.mp rfl
          have hE' : ∀ x ∈ (T.getD b {}).fold (fun s x => s.insert x) (E.insert b),
              x ∈ nset ∧ Ent o a x := by
            intro x hx
            rcases mem_fold_insert.mp hx with hx | hx
            · rcases Std.HashSet.mem_insert.mp hx with hx | hx
              · rw [← beq_iff_eq.mp hx]; exact ⟨hL b (List.mem_cons_self ..), hab⟩
              · exact hE x hx
            · rw [Std.HashMap.getD_eq_getD_getElem?] at hx
              cases hs : T[b]? with
              | none => rw [hs] at hx; simp at hx
              | some sb =>
                rw [hs] at hx
                obtain ⟨hxn, hbx⟩ := hT b sb hs x hx
                exact ⟨hxn, ent_trans hab hbx⟩
          obtain ⟨h1, h2, h3⟩ := ih hL' hdec' _ R hE' h
          refine ⟨h1, fun x hx => h2 x (mem_fold_insert.mpr (Or.inl
            (Std.HashSet.mem_insert.mpr (Or.inr hx)))), fun x hx hent => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h2 x (mem_fold_insert.mpr (Or.inl (Std.HashSet.mem_insert.mpr
              (Or.inl (beq_self_eq_true _)))))
          · exact h3 x hx hent
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨h1, h2, h3⟩ := ih hL' hdec' E R hE h
          refine ⟨h1, h2, fun x hx hent => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd (hiff.mpr hent) Bool.false_ne_true
          · exact h3 x hx hent

theorem mem_fallbackCands {NC : List IRI} {E : Std.HashSet IRI} {σ : Sig}
    {possA? : Option (Std.HashSet IRI)} {b : IRI} :
    b ∈ (fallbackCands NC E σ possA?).toList ↔
      b ∈ NC ∧ E.contains b = false ∧ b ≠ nothing ∧ σ.hasCls b = true ∧
        (∀ ps, possA? = some ps → ps.contains b = true ∨ b = thing) := by
  unfold fallbackCands
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hb, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    refine ⟨hb, h1, h2, h3, fun ps hps => ?_⟩
    rw [hps] at h4
    simpa using h4
  · rintro ⟨hb, h1, h2, h3, h4⟩
    refine ⟨hb, ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩⟩
    cases hp : possA? with
    | none => rfl
    | some ps => simpa using h4 ps hp

theorem mem_pruneCandsByModel {nset : Std.HashSet IRI} {mod : Ontology} {a : IRI}
    {cands : Array IRI} {b : IRI} :
    b ∈ (pruneCandsByModel nset mod a cands).toList →  b ∈ cands.toList := by
  unfold pruneCandsByModel
  split
  · split
    · split
      · simp only [Array.toList_filter, List.mem_filter]; exact fun h => h.1
      · exact id
    · exact id
  · exact id

theorem mem_pruneCandsByModel_of_ent {nset : Std.HashSet IRI} {mod : Ontology}
    {a : IRI} {cands : Array IRI} {b : IRI} (haN : a ≠ nothing) (hb : b ∈ cands.toList)
    (hbn : b ∈ nset) (hent : Ent mod a b) :
    b ∈ (pruneCandsByModel nset mod a cands).toList := by
  unfold pruneCandsByModel
  split
  · split
    · rename_i mA hmA
      split
      · rename_i ps hps
        simp only [Array.toList_filter, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
        refine ⟨hb, ?_⟩
        by_cases hbT : b = thing
        · exact Or.inr hbT
        · left
          refine Classical.byContradiction fun hnc => ?_
          exact harvest_not_ent (proposeClassModel_modelOf hmA) hps hbn
            (fun h => hnc (Std.HashSet.contains_iff_mem.mpr h)) haN hbT hent
      · exact hb
    · exact hb
  · exact hb

/-- What a row of the fallback says about class `a`. -/
def RowOk (o : Ontology) (NC : List IRI) (a : IRI) (r : IRI × Bool × Std.HashSet IRI) : Prop :=
  r.1 = a ∧ (r.2.1 = true ↔ Ent o a nothing) ∧
    (r.2.1 = false → ∀ b, b ∈ r.2.2 ↔ b ∈ NC ∧ Ent o a b)

theorem fallbackRow_spec {o : Ontology} (hA : RealAgree o) (idx : LocalityIndex)
    {NC : List IRI} {nset : Std.HashSet IRI} (hnset : ∀ x, x ∈ nset ↔ x ∈ NC)
    {T : Std.HashMap IRI (Std.HashSet IRI)} (hT : ToldSound o nset T)
    (hTc : ∀ a ∈ NC, ∃ s, T[a]? = some s ∧ a ∈ s ∧ (thing ∈ nset → thing ∈ s))
    {initSat : Std.HashSet IRI} (hIS : ∀ a ∈ initSat, a ≠ nothing → ¬ Ent o a nothing)
    {initPoss : Std.HashMap IRI (Std.HashSet IRI)}
    (hIP : ∀ a ps, initPoss[a]? = some ps → a ≠ nothing → ∀ b ∈ nset, b ∉ ps → b ≠ thing →
      ¬ Ent o a b)
    {satUnsat satNonCrit : Std.HashSet IRI} {satSups : Std.HashMap IRI (Array IRI)}
    (hSU : ∀ a ∈ satUnsat, Ent o a nothing)
    (hNC : ∀ a ∈ satNonCrit, a ≠ nothing → ¬ Ent o a nothing ∧
      ∀ b ∈ NC, Ent o a b → b = a ∨ b = thing ∨ b ∈ satSups.getD a #[])
    (hSS : ∀ a, ∀ b ∈ satSups.getD a #[], Ent o a b)
    {a : IRI} (ha : a ∈ NC) {r : IRI × Bool × Std.HashSet IRI}
    (h : fallbackRow o idx NC nset T initSat initPoss satUnsat satNonCrit satSups a = some r) :
    RowOk o NC a r := by
  obtain ⟨sA, hsA, haA, hthA⟩ := hTc a ha
  -- the told and saturation subsumers are entailed, and contain `a` and `owl:Thing`
  let E0 := addSatSups nset (T.getD a (({} : Std.HashSet IRI).insert a)) (satSups.getD a #[])
  have hgetA : T.getD a (({} : Std.HashSet IRI).insert a) = sA := by
    rw [Std.HashMap.getD_eq_getD_getElem?, hsA]; rfl
  have hE0 : ∀ x ∈ E0, x ∈ nset ∧ Ent o a x := by
    intro x hx
    rcases mem_addSatSups.mp hx with hx | ⟨hx, hxn⟩
    · rw [hgetA] at hx; exact hT a sA hsA x hx
    · exact ⟨hxn, hSS a x hx⟩
  have hE0a : a ∈ E0 := mem_addSatSups.mpr (Or.inl (by rw [hgetA]; exact haA))
  have hE0t : thing ∈ NC → thing ∈ E0 := fun ht =>
    mem_addSatSups.mpr (Or.inl (by rw [hgetA]; exact hthA ((hnset _).mpr ht)))
  unfold fallbackRow at h
  split at h
  · rename_i hu
    cases h
    refine ⟨rfl, ⟨fun _ => ?_, fun _ => rfl⟩, fun hf => Bool.noConfusion hf⟩
    rcases Bool.or_eq_true_iff.mp hu with hu | hu
    · rw [beq_iff_eq.mp hu]; exact ent_refl o nothing
    · exact hSU a (Std.HashSet.contains_iff_mem.mp hu)
  rename_i hu
  have haN : a ≠ nothing := fun e => hu (by simp [e])
  split at h
  · rename_i hnc
    cases h
    obtain ⟨hsat, hcomp⟩ := hNC a (Std.HashSet.contains_iff_mem.mp hnc) haN
    refine ⟨rfl, ⟨fun hf => absurd hf Bool.false_ne_true, fun he => absurd he hsat⟩, fun _ b => ?_⟩
    constructor
    · intro hb
      obtain ⟨hbn, hab⟩ := hE0 b hb
      exact ⟨(hnset b).mp hbn, hab⟩
    · rintro ⟨hb, hab⟩
      rcases hcomp b hb hab with rfl | rfl | hb'
      · exact hE0a
      · exact hE0t hb
      · exact mem_addSatSups.mpr (Or.inr ⟨hb', (hnset b).mpr hb⟩)
  -- the general case, on `a`'s module
  have hv := extractBotModuleWithIndex_valid idx o (exprSig (.named a))
  have hsubM : ∀ ax ∈ (extractBotModuleWithIndex idx o (exprSig (.named a))).1, ax ∈ o := hv.subset
  dsimp only at h
  cases hu' : (if initSat.contains a = true then some false
      else decidesSubsumption fastConsistencyCheck
        (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a nothing) with
  | none => rw [hu'] at h; cases h
  | some isUnsat =>
    rw [hu'] at h
    simp only [Option.bind_some] at h
    have hiffU : isUnsat = true ↔ Ent o a nothing := by
      split at hu'
      · rename_i hs
        cases hu'
        exact ⟨fun hf => absurd hf Bool.false_ne_true,
          fun he => absurd he (hIS a (Std.HashSet.contains_iff_mem.mp hs) haN)⟩
      · exact fast_decides_mod hA (Or.inr (Or.inl rfl)) hu'
    split at h
    · rename_i hun
      cases h
      exact ⟨rfl, ⟨fun _ => hiffU.mp hun, fun _ => rfl⟩, fun hf => Bool.noConfusion hf⟩
    rename_i hun
    have hsatA : ¬ Ent o a nothing := fun he => hun (hiffU.mpr he)
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨R, hR, rfl⟩ := h
    let σ := (extractBotModuleWithIndex idx o (exprSig (.named a))).2
    let cands := pruneCandsByModel nset (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a
      (fallbackCands NC E0 σ initPoss[a]?)
    have hcandsP : ∀ b ∈ cands.toList, b ∈ NC ∧ σ.hasCls b = true := by
      intro b hb
      obtain ⟨h1, _, _, h4, _⟩ := mem_fallbackCands.mp (mem_pruneCandsByModel hb)
      exact ⟨h1, h4⟩
    obtain ⟨hR1, _, hR3⟩ := checkCands_spec hT cands.toList
      (fun b hb => (hnset b).mpr (hcandsP b hb).1)
      (fun b hb e he => fast_decides_mod hA (Or.inr (Or.inr (hcandsP b hb).2)) he)
      E0 R hE0 hR
    refine ⟨rfl, ⟨fun hf => absurd hf Bool.false_ne_true, fun he => absurd he hsatA⟩, fun _ b => ?_⟩
    constructor
    · intro hb
      obtain ⟨hbn, hab⟩ := hR1 b hb
      exact ⟨(hnset b).mp hbn, hab⟩
    · rintro ⟨hb, hab⟩
      by_cases hbE : b ∈ E0
      · exact (checkCands_spec hT cands.toList
          (fun b hb => (hnset b).mpr (hcandsP b hb).1)
          (fun b hb e he => fast_decides_mod hA (Or.inr (Or.inr (hcandsP b hb).2)) he)
          E0 R hE0 hR).2.1 b hbE
      have hbN : b ≠ nothing := fun e => hsatA (e ▸ hab)
      have hbT : b ≠ thing := by intro e; subst e; exact hbE (hE0t hb)
      have hbσ : σ.hasCls b = true := by
        cases hσ : σ.hasCls b with
        | true => rfl
        | false => exact absurd hab (hv.not_entails_sub_of_absent hsatA hσ hbT)
      apply hR3 b _ hab
      apply mem_pruneCandsByModel_of_ent haN _ ((hnset b).mpr hb)
        ((module_ent_iff (Or.inr (Or.inr hbσ))).mp hab)
      refine mem_fallbackCands.mpr ⟨hb, ?_, hbN, hbσ, fun ps hps => ?_⟩
      · cases hc : E0.contains b with
        | false => rfl
        | true => exact absurd (Std.HashSet.contains_iff_mem.mp hc) hbE
      · left
        refine Classical.byContradiction fun hnc => ?_
        exact hIP a ps hps haN b ((hnset b).mpr hb)
          (fun h => hnc (Std.HashSet.contains_iff_mem.mpr h)) hbT hab

/-! ## 9. Assembly -/

theorem mapM_some_spec {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (rows : List β), l.mapM f = some rows →
      (∀ r ∈ rows, ∃ a ∈ l, f a = some r) ∧ (∀ a ∈ l, ∃ r ∈ rows, f a = some r) := by
  intro l
  induction l with
  | nil => intro rows h; simp at h; subst h; simp
  | cons a l ih =>
    intro rows h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, hr, rs, hrs, rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := ih rs hrs
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, List.mem_cons_self .., hr⟩
      · obtain ⟨y, hy, hfy⟩ := ih1 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨r, List.mem_cons_self .., hr⟩
      · obtain ⟨y, hy, hfy⟩ := ih2 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem mem_fallbackUnsatSet {rows : List (IRI × Bool × Std.HashSet IRI)} {c : IRI} :
    c ∈ fallbackUnsatSet rows ↔ ∃ r ∈ rows, r.2.1 = true ∧ r.1 = c := by
  unfold fallbackUnsatSet
  have : ∀ (xs : List (IRI × Bool × Std.HashSet IRI)) (s : Std.HashSet IRI),
      c ∈ xs.foldl (fun s r => if r.2.1 then s.insert r.1 else s) s ↔
        c ∈ s ∨ ∃ r ∈ xs, r.2.1 = true ∧ r.1 = c := by
    intro xs
    induction xs with
    | nil => intro s; simp
    | cons x xs ih =>
      intro s
      rw [List.foldl_cons, ih]
      split
      · rename_i hx
        rw [Std.HashSet.mem_insert, beq_iff_eq]
        constructor
        · rintro ((rfl | h) | ⟨r, hr, h⟩)
          · exact Or.inr ⟨x, List.mem_cons_self .., hx, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
        · rintro (h | ⟨r, hr, h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact Or.inl (Or.inl h2)
            · exact Or.inr ⟨r, hr, h1, h2⟩
      · rename_i hx
        constructor
        · rintro (h | ⟨r, hr, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
        · rintro (h | ⟨r, hr, h1, h2⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact absurd h1 hx
            · exact Or.inr ⟨r, hr, h1, h2⟩
  simpa using this rows {}

theorem fallbackKnownSups_spec (rows : List (IRI × Bool × Std.HashSet IRI)) :
    (∀ c v, (fallbackKnownSups rows)[c]? = some v → ∃ r ∈ rows, r.1 = c ∧ r.2.1 = false ∧ r.2.2 = v) ∧
    (∀ r ∈ rows, r.2.1 = false → ((fallbackKnownSups rows)[r.1]?).isSome) := by
  unfold fallbackKnownSups
  have : ∀ (xs : List (IRI × Bool × Std.HashSet IRI)) (m : Std.HashMap IRI (Std.HashSet IRI)),
      (∀ (c : IRI) (v : Std.HashSet IRI),
        (xs.foldl (fun m r => if r.2.1 then m else m.insert r.1 r.2.2) m)[c]? = some v →
        m[c]? = some v ∨ ∃ r ∈ xs, r.1 = c ∧ r.2.1 = false ∧ r.2.2 = v) ∧
      (∀ c : IRI, (m[c]?).isSome → ((xs.foldl (fun m r => if r.2.1 then m else m.insert r.1 r.2.2) m)[c]?).isSome) ∧
      (∀ r ∈ xs, r.2.1 = false →
        ((xs.foldl (fun m r => if r.2.1 then m else m.insert r.1 r.2.2) m)[r.1]?).isSome) := by
    intro xs
    induction xs with
    | nil => intro m; exact ⟨fun c v h => Or.inl h, fun _ h => h, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro m
      obtain ⟨ih1, ih2, ih3⟩ := ih (if x.2.1 then m else m.insert x.1 x.2.2)
      simp only [List.foldl_cons]
      refine ⟨fun c v hcv => ?_, fun c hc => ih2 c ?_, fun r hr hrf => ?_⟩
      · rcases ih1 c v hcv with h | ⟨r, hr, h⟩
        · split at h
          · exact Or.inl h
          · rename_i hx
            rw [Std.HashMap.getElem?_insert] at h
            split at h
            · rename_i hxc
              cases h
              exact Or.inr ⟨x, List.mem_cons_self .., beq_iff_eq.mp hxc,
                by simpa using hx, rfl⟩
            · exact Or.inl h
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
      · split
        · exact hc
        · rw [Std.HashMap.getElem?_insert]; split <;> simp_all
      · rcases List.mem_cons.mp hr with rfl | hr
        · apply ih2
          simp [hrf]
        · exact ih3 r hr hrf
  obtain ⟨h1, -, h3⟩ := this rows {}
  exact ⟨fun c v h => (h1 c v h).resolve_left (by simp), h3⟩

theorem fallbackAssemble_spec {o : Ontology} {NC : List IRI} {rows : List (IRI × Bool × Std.HashSet IRI)}
    (hrows1 : ∀ r ∈ rows, ∃ a ∈ NC, RowOk o NC a r) (hrows2 : ∀ a ∈ NC, ∃ r ∈ rows, RowOk o NC a r) :
    (∀ c, c ∈ (fallbackAssemble NC rows).unsatisfiable ↔ c ∈ NC ∧ Ent o c nothing) ∧
    (∀ a b, (a, b) ∈ (fallbackAssemble NC rows).subsumptions ↔ a ∈ NC ∧ b ∈ NC ∧ Ent o a b) := by
  -- a class of `NC` is in the unsatisfiable set iff it is unsatisfiable
  have hU : ∀ c ∈ NC, ((c == nothing || (fallbackUnsatSet rows).contains c) = true ↔ Ent o c nothing) := by
    intro c hc
    obtain ⟨r, hr, h1, h2, _⟩ := hrows2 c hc
    rw [Bool.or_eq_true, Std.HashSet.contains_iff_mem, mem_fallbackUnsatSet, beq_iff_eq]
    constructor
    · rintro (rfl | ⟨r', hr', hu, hc'⟩)
      · exact ent_refl o _
      · obtain ⟨a', _, h1', h2', _⟩ := hrows1 r' hr'
        rw [← hc', h1']
        exact h2'.mp hu
    · intro he
      exact Or.inr ⟨r, hr, h2.mpr he, h1⟩
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · simp only [fallbackAssemble, List.mem_filter]
    constructor
    · rintro ⟨hc, hu⟩; exact ⟨hc, (hU c hc).mp hu⟩
    · rintro ⟨hc, he⟩; exact ⟨hc, (hU c hc).mpr he⟩
  · simp only [fallbackAssemble, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha', hmem⟩
      split at hmem
      · rename_i hu
        obtain ⟨b', hb', he⟩ := List.mem_map.mp hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨ha', hb', ent_of_unsat ((hU _ ha').mp hu)⟩
      · rename_i hu
        obtain ⟨b', hb', he⟩ := List.mem_map.mp hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [Std.HashMap.getD_eq_getD_getElem?] at hb'
        cases hk : (fallbackKnownSups rows)[a]? with
        | none => rw [hk] at hb'; simp at hb'
        | some v =>
          rw [hk] at hb'
          simp only [Option.getD_some, Std.HashSet.mem_toList] at hb'
          obtain ⟨r, hr, hr1, hr2, hr3⟩ := (fallbackKnownSups_spec rows).1 a v hk
          obtain ⟨a', _, h1, _, h3⟩ := hrows1 r hr
          rw [hr1] at h1; subst h1
          obtain ⟨hb, he⟩ := (h3 hr2 b').mp (hr3 ▸ hb')
          exact ⟨ha', hb, he⟩
    · rintro ⟨ha, hb, he⟩
      refine ⟨a, ha, ?_⟩
      split
      · exact List.mem_map.mpr ⟨b, hb, rfl⟩
      · rename_i hu
        have hsat : ¬ Ent o a nothing := fun h => hu ((hU a ha).mpr h)
        obtain ⟨r, hr, h1, h2, h3⟩ := hrows2 a ha
        have hrf : r.2.1 = false := by
          cases hb' : r.2.1 with
          | false => rfl
          | true => exact absurd (h2.mp hb') hsat
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((fallbackKnownSups_spec rows).2 r hr hrf)
        rw [h1] at hv
        obtain ⟨r', hr', hr1, hr2, hr3⟩ := (fallbackKnownSups_spec rows).1 a v hv
        obtain ⟨a', _, h1', _, h3'⟩ := hrows1 r' hr'
        rw [hr1] at h1'; subst h1'
        refine List.mem_map.mpr ⟨b, ?_, rfl⟩
        rw [Std.HashMap.getD_eq_getD_getElem?, hv]
        simp only [Option.getD_some, Std.HashSet.mem_toList]
        rw [← hr3]
        exact (h3' hr2 b).mpr ⟨hb, he⟩

/-! ## 10. The fallback classifier -/

/-- What the fallback assumes of a saturation seed: clashed classes are unsatisfiable, known
    subsumers are entailed, and when certified, a non-critical class is satisfiable with every
    named subsumer known, and a nonempty non-critical set means the ontology is consistent. -/
def SatSeedValid (o : Ontology) (namedClasses : List IRI) (sat : SatSeedResult) : Prop :=
  (∀ a ∈ sat.clashed, Ent o a nothing) ∧
  (∀ a, ∀ b ∈ sat.knownSups.getD a #[], Ent o a b) ∧
  (sat.certified = true →
    (∀ a ∈ sat.nonCritical, a ≠ nothing → ¬ Ent o a nothing ∧
      ∀ b ∈ namedClasses, Ent o a b → b = a ∨ b = thing ∨ b ∈ sat.knownSups.getD a #[]) ∧
    (sat.nonCritical.isEmpty = false → Satisfiable datatypeMap o))

theorem classifyTableauFallback_correct_datatypeMap {o : Ontology} {NC : List IRI} {w : Nat}
    {initModel? : Option SROIQDModel} {sat? : Option SatSeedResult} {hier : ClassHierarchy}
    (hA : RealAgree o) (hm : ∀ m, initModel? = some m → ModelOf o m)
    (hs : ∀ s, sat? = some s → SatSeedValid o NC s)
    (h : classifyTableauFallback o NC w initModel? sat? = some hier) :
    HierarchyCorrect datatypeMap o NC hier := by
  have hnset : ∀ x, x ∈ NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI) ↔ x ∈ NC := by
    intro x; rw [mem_foldl_insert]; simp
  unfold classifyTableauFallback at h
  simp only [mapIndependent_eq, Observability.timed_eq, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, h⟩ := h
  have hcons : c = true ↔ Satisfiable datatypeMap o := by
    by_cases hor : (initModel?.isSome || fallbackSatCertConsistent sat?) = true
    · rw [ite_eq_left hor] at hc
      cases hc
      simp only [true_iff]
      rcases Bool.or_eq_true_iff.mp hor with h1 | h1
      · obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp h1
        exact satisfiable_of_modelOf (hm m hm')
      · cases hS : sat? with
        | none => rw [hS] at h1; cases h1
        | some sat =>
          rw [hS] at h1
          simp only [fallbackSatCertConsistent, Bool.and_eq_true, Bool.not_eq_true'] at h1
          exact ((hs sat hS).2.2 h1.1).2 h1.2
    · rw [ite_eq_right hor] at hc
      have hv := extractBotModuleWithIndex_valid (LocalityIndex.build o) o Sig.empty
      exact (fastConsistencyCheck_exact hc).trans
        ((hv.sat_iff (d := realDatatypeMap)).symm.trans hA.sat.symm)
  cases c with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hsat => Bool.noConfusion (hcons.mpr hsat), fun hf => Bool.noConfusion hf⟩
  | true =>
    have hsat := hcons.mp rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨rows, hrows, rfl⟩ := h
    obtain ⟨hr1, hr2⟩ := mapM_some_spec _ rows hrows
    let nset := NC.foldl (fun s c => s.insert c) ({} : Std.HashSet IRI)
    have hrowOk : ∀ a ∈ NC, ∀ r, fallbackRow o (LocalityIndex.build o) NC nset
        (collectToldSups o NC nset) (fallbackInitInfo nset initModel?).1
        (fallbackInitInfo nset initModel?).2 (fallbackSatUnsat sat?) (fallbackSatNonCrit sat?)
        (fallbackSatSups sat?) a = some r → RowOk o NC a r := by
      intro a ha r hr
      refine fallbackRow_spec hA _ hnset
        (collectToldSups_sound o NC nset fun a ha => (hnset a).mpr ha)
        (fun a ha => collectToldSups_complete o NC nset ha) ?_ ?_ ?_ ?_ ?_ ha hr
      · intro x hx hxN
        cases hI : initModel? with
        | none => rw [hI] at hx; simp [fallbackInitInfo] at hx
        | some m =>
          rw [hI] at hx
          exact harvest_sat (hm m hI) hx hxN
      · intro x ps hps hxN b hb hnot hbT
        cases hI : initModel? with
        | none => rw [hI] at hps; simp [fallbackInitInfo] at hps
        | some m =>
          rw [hI] at hps
          exact harvest_not_ent (hm m hI) hps hb hnot hxN hbT
      · intro x hx
        cases hS : sat? with
        | none => rw [hS] at hx; simp [fallbackSatUnsat] at hx
        | some sat =>
          rw [hS] at hx
          simp only [fallbackSatUnsat] at hx
          rw [← Array.foldl_toList] at hx
          rcases mem_foldl_insert.mp hx with hx | hx
          · simp at hx
          · exact (hs sat hS).1 x (Array.mem_toList_iff.mp hx)
      · intro x hx hxN
        cases hS : sat? with
        | none => rw [hS] at hx; simp [fallbackSatNonCrit] at hx
        | some sat =>
          rw [hS] at hx
          simp only [fallbackSatNonCrit] at hx
          split at hx
          · rename_i hcert
            simpa [fallbackSatSups] using ((hs sat hS).2.2 hcert).1 x hx hxN
          · simp at hx
      · intro x b hb
        cases hS : sat? with
        | none => rw [hS] at hb; simp [fallbackSatSups] at hb
        | some sat =>
          rw [hS] at hb
          exact (hs sat hS).2.1 x b hb
    have hrows1 : ∀ r ∈ rows, ∃ a ∈ NC, RowOk o NC a r := by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := hr1 r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact ⟨a, ha, hrowOk a ha r hxr⟩
    have hrows2 : ∀ a ∈ NC, ∃ r ∈ rows, RowOk o NC a r := by
      intro a ha
      obtain ⟨r, hr, hxr⟩ := hr2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      exact ⟨r, hr, hrowOk a ha r hxr⟩
    obtain ⟨hU, hS⟩ := fallbackAssemble_spec hrows1 hrows2
    exact ⟨fun hf => Bool.noConfusion hf, fun _ => ⟨hsat, hU, hS⟩⟩

/-- **The tableau fallback classifier is sound and complete for the OWL 2 semantics** on a
    real-free ontology, given a model of the ontology as `initModel?` and a valid saturation
    seed as `sat?` (either may be absent). -/
theorem classifyTableauFallback_correct {o : Ontology} {NC : List IRI} {w : Nat}
    {initModel? : Option SROIQDModel} {sat? : Option SatSeedResult} {hier : ClassHierarchy}
    (hA : RealAgree o) (hm : ∀ m, initModel? = some m → ModelOf o m)
    (hs : ∀ s, sat? = some s → SatSeedValid o NC s)
    (h : classifyTableauFallback o NC w initModel? sat? = some hier) :
    HierarchyCorrect realDatatypeMap o NC hier :=
  (classifyTableauFallback_correct_datatypeMap hA hm hs h).toRealAgree hA

/-- Without an initial model or a seed, the fallback needs no hypothesis. -/
theorem classifyTableauFallback_correct_plain {o : Ontology} {NC : List IRI} {w : Nat}
    {hier : ClassHierarchy} (ho : o.realFree = true)
    (h : classifyTableauFallback o NC w none none = some hier) :
    HierarchyCorrect realDatatypeMap o NC hier :=
  classifyTableauFallback_correct (RealAgree.of_realFree ho) (fun _ h => by cases h) (fun _ h => by cases h) h

/-- **The lowered-rules classifier is sound and complete for the OWL 2 semantics** on a
    real-free ontology: it is the fallback with neither a model nor a seed. -/
theorem classifyLoweredRulesRuntime_correct_agree {o : Ontology}
    {decls : List FunctionalSyntax.EntityDecl} {w : Nat} {pp : Bool} {out? : Option (List IRI)}
    {hier : ClassHierarchy} (hA : RealAgree o)
    (h : classifyLoweredRulesRuntime o decls w pp out? = some hier) :
    HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls none)) hier :=
  classifyTableauFallback_correct hA (fun _ hm => by cases hm) (fun _ hs => by cases hs) h

theorem classifyLoweredRulesRuntime_correct {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {w : Nat} {pp : Bool} {out? : Option (List IRI)} {hier : ClassHierarchy}
    (ho : o.realFree = true) (h : classifyLoweredRulesRuntime o decls w pp out? = some hier) :
    HierarchyCorrect realDatatypeMap o (out?.getD (collectOutputClasses o decls none)) hier :=
  classifyLoweredRulesRuntime_correct_agree (RealAgree.of_realFree ho) h

end Sabrina.OWL2.Classifiers
