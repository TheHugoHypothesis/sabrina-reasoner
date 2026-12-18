import Sabrina.Services.ABox.SWRLMaterialize

/-!
# Certified CEGAR materialization (reach or refute)

A materialization of an ontology with DL-safe rules that needs no exact concrete grounding.

* **Produce.** Every rule stays lazy. `cur = o ++ act`, where `act` holds wherever the rules do
  (`SWRL.probe_violated`). The rule-free pipeline materializes `cur`; every written axiom is then
  entailed by `o` with the rules.
* **Certify.** Each candidate of `SWRLCoreComplete` is either *reached*, by a checked chain of
  hierarchy facts of the input and the output (`reachSet_sound`), or *refuted*, by a verified model
  of `cur` in which the rules hold and the candidate fails (`refutes_not_entails`). An entailed
  candidate cannot be refuted, so it is reached: it follows from the hierarchy facts.
* **Sub-data-properties** that are not reached are decided by `SWRL.subDataRuleCheck`.
-/

namespace Sabrina.OWL2.MaterializeCertify

open Sabrina.OWL2 Sabrina.OWL2.SWRL Sabrina.OWL2.Materialize
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize (DatatypeDefs)
open Sabrina.OWL2.FunctionalSyntax (EntityDecl)

/-! ## 1. Reaching: chains of hierarchy facts -/

/-- A node of the hierarchy graph: a class, an individual, an object or a data property. -/
inductive Node where
  | cls (c : IRI)
  | ind (a : IRI)
  | obj (r : IRI)
  | dat (r : IRI)
  deriving DecidableEq, Hashable, Repr

/-- The named classes of a list, all of them when every member is named. -/
def namedClassesOf (cs : List ClassExpr) : List IRI :=
  cs.filterMap fun | .named c => some c | _ => none

def namedIndsOf (xs : List Individual) : List IRI :=
  xs.filterMap fun | .named a => some a | _ => none

def namedObjPropsOf (rs : List ObjectProperty) : List IRI :=
  rs.filterMap fun | .named r => some r | _ => none

/-- All ordered pairs of a list, mapped to nodes. -/
def allPairs (f : IRI → Node) (xs : List IRI) : List (Node × Node) :=
  xs.flatMap fun a => xs.map fun b => (f a, f b)

/-- The edges an axiom contributes: `u → v` means "what holds of `u` holds of `v`". -/
def edgesOf : Axiom → List (Node × Node)
  | .subClassOf (.named a) (.named b) => [(.cls a, .cls b)]
  | .equivalentClasses cs => allPairs .cls (namedClassesOf cs)
  | .classAssertion (.named c) (.named a) => [(.ind a, .cls c)]
  | .sameIndividuals xs => allPairs .ind (namedIndsOf xs)
  | .subObjectProperty (.named r) (.named s) => [(.obj r, .obj s)]
  | .equivalentObjectProperties rs => allPairs .obj (namedObjPropsOf rs)
  | .subDataProperty r s => [(.dat r, .dat s)]
  | .equivalentDataProperties rs => allPairs .dat rs
  | _ => []

variable {d : DatatypeMap}

/-- What a path from `u` to `v` means in an interpretation. -/
def Imp (i : Interpretation d) : Node → Node → Prop
  | .cls a, .cls b => ∀ x, classHolds i x (.named a) → classHolds i x (.named b)
  | .ind a, .ind b => i.individuals (.named a) = i.individuals (.named b)
  | .ind a, .cls c => classHolds i (i.individuals (.named a)) (.named c)
  | .obj r, .obj s => ∀ x y, objectHolds i (.named r) x y → objectHolds i (.named s) x y
  | .dat r, .dat s => ∀ x y, i.dataProperties r x y → i.dataProperties s x y
  | _, _ => False

theorem imp_refl_cls (i : Interpretation d) (a : IRI) : Imp i (.cls a) (.cls a) := fun _ h => h
theorem imp_refl_ind (i : Interpretation d) (a : IRI) : Imp i (.ind a) (.ind a) := rfl
theorem imp_refl_obj (i : Interpretation d) (a : IRI) : Imp i (.obj a) (.obj a) := fun _ _ h => h
theorem imp_refl_dat (i : Interpretation d) (a : IRI) : Imp i (.dat a) (.dat a) := fun _ _ h => h

/-- An edge that holds: every path into its source extends to its target. -/
def EdgeOK (i : Interpretation d) (u v : Node) : Prop := ∀ w, Imp i w u → Imp i w v

theorem mem_allPairs {f : IRI → Node} {xs : List IRI} {u v : Node} (h : (u, v) ∈ allPairs f xs) :
    ∃ a ∈ xs, ∃ b ∈ xs, u = f a ∧ v = f b := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
  exact ⟨a, ha, b, hb, rfl, rfl⟩

theorem mem_namedClassesOf {cs : List ClassExpr} {a : IRI} (h : a ∈ namedClassesOf cs) :
    ClassExpr.named a ∈ cs := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  cases c <;> simp at he
  subst he; exact hc

theorem mem_namedIndsOf {xs : List Individual} {a : IRI} (h : a ∈ namedIndsOf xs) :
    Individual.named a ∈ xs := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  cases c <;> simp at he
  subst he; exact hc

theorem mem_namedObjPropsOf {rs : List ObjectProperty} {a : IRI} (h : a ∈ namedObjPropsOf rs) :
    ObjectProperty.named a ∈ rs := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  cases c <;> simp at he
  subst he; exact hc

/-- Every edge of an axiom that holds is sound. -/
theorem edgesOf_ok {i : Interpretation d} {ax : Axiom} (hax : axiomHolds i ax) {u v : Node}
    (he : (u, v) ∈ edgesOf ax) : EdgeOK i u v := by
  intro w hw
  unfold edgesOf at he
  split at he
  · rcases List.mem_singleton.mp he with ⟨⟩
    cases w <;> simp only [Imp] at hw ⊢
    · exact fun x hx => hax x (hw x hx)
    · exact hax _ hw
  · rename_i cs
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := mem_allPairs he
    have hab := hax _ (mem_namedClassesOf ha) _ (mem_namedClassesOf hb)
    cases w <;> simp only [Imp] at hw ⊢
    · exact fun x hx => (hab x).mp (hw x hx)
    · exact (hab _).mp hw
  · rcases List.mem_singleton.mp he with ⟨⟩
    cases w <;> simp only [Imp] at hw ⊢
    rename_i a' c a
    rw [hw]; exact hax
  · rename_i xs
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := mem_allPairs he
    have hab := hax _ (mem_namedIndsOf ha) _ (mem_namedIndsOf hb)
    cases w <;> simp only [Imp] at hw ⊢
    exact hw.trans hab
  · rcases List.mem_singleton.mp he with ⟨⟩
    cases w <;> simp only [Imp] at hw ⊢
    exact fun x y h => hax x y (hw x y h)
  · rename_i rs
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := mem_allPairs he
    have hab := hax _ (mem_namedObjPropsOf ha) _ (mem_namedObjPropsOf hb)
    cases w <;> simp only [Imp] at hw ⊢
    exact fun x y h => (hab x y).mp (hw x y h)
  · rcases List.mem_singleton.mp he with ⟨⟩
    cases w <;> simp only [Imp] at hw ⊢
    exact fun x y h => hax x y (hw x y h)
  · rename_i rs
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := mem_allPairs he
    have hab := hax _ ha _ hb
    cases w <;> simp only [Imp] at hw ⊢
    exact fun x y h => (hab x y).mp (hw x y h)
  · cases he

/-- The edges of a list of axioms, as a set, and their successor lists (untrusted). -/
structure Graph where
  edges : Std.HashSet (Node × Node)
  adj : Std.HashMap Node (List Node)
  size : Nat

def mkGraph (axs : List Axiom) : Graph :=
  let es := axs.flatMap edgesOf
  { edges := es.foldl (fun s e => s.insert e) {}
    adj := es.foldl (fun m (u, v) => m.alter u fun l => some (v :: l.getD [])) {}
    size := es.length }

/-- Depth-first search; a successor is followed only when the edge set contains it. -/
def reachLoop (g : Graph) : Nat → List Node → Std.HashSet Node → Std.HashSet Node
  | 0, _, vis => vis
  | _, [], vis => vis
  | n + 1, z :: st, vis =>
    let nexts := (g.adj.getD z []).filter fun y => g.edges.contains (z, y) && !vis.contains y
    reachLoop g n (nexts ++ st) (nexts.foldl (fun s y => s.insert y) vis)

/-- The nodes reachable from `u`. -/
def reachSet (g : Graph) (u : Node) : Std.HashSet Node :=
  reachLoop g (g.size + 1) [u] (({} : Std.HashSet Node).insert u)

theorem foldl_insert_contains {l : List Node} {s : Std.HashSet Node} {x : Node}
    (h : (l.foldl (fun s y => s.insert y) s).contains x = true) : s.contains x = true ∨ x ∈ l :=
  SWRL.contains_foldl_insert l x s h

theorem reachLoop_inv (g : Graph) (P : Node → Prop)
    (hP : ∀ z y, g.edges.contains (z, y) = true → P z → P y) :
    ∀ n st vis, (∀ v ∈ st, P v) → (∀ v, vis.contains v = true → P v) →
      ∀ v, (reachLoop g n st vis).contains v = true → P v
  | 0, _, _, _, hv => hv
  | _ + 1, [], _, _, hv => hv
  | n + 1, z :: st, vis, hst, hv => by
    simp only [reachLoop]
    have hz := hst z (List.mem_cons_self ..)
    have hn : ∀ y ∈ (g.adj.getD z []).filter
        (fun y => g.edges.contains (z, y) && !vis.contains y), P y := by
      intro y hy
      simp only [List.mem_filter, Bool.and_eq_true] at hy
      exact hP z y hy.2.1 hz
    apply reachLoop_inv g P hP n
    · intro v hv'
      rcases List.mem_append.mp hv' with h | h
      · exact hn v h
      · exact hst v (List.mem_cons_of_mem _ h)
    · intro v hv'
      rcases foldl_insert_contains hv' with h | h
      · exact hv v h
      · exact hn v h

theorem mem_of_mkGraph {axs : List Axiom} {z y : Node}
    (h : (mkGraph axs).edges.contains (z, y) = true) : ∃ ax ∈ axs, (z, y) ∈ edgesOf ax := by
  have := SWRL.mem_of_contains_fold h
  exact List.mem_flatMap.mp this

/-- **Reaching is sound**: in an interpretation of `axs`, a reached node is implied. -/
theorem reachSet_sound {i : Interpretation d} {axs : List Axiom} (hs : satisfies i axs)
    {u : Node} (hu : Imp i u u) {v : Node} (hv : (reachSet (mkGraph axs) u).contains v = true) :
    Imp i u v := by
  refine reachLoop_inv (mkGraph axs) (Imp i u) (fun z y he hz => ?_) _ _ _ ?_ ?_ v hv
  · obtain ⟨ax, hax, hmem⟩ := mem_of_mkGraph he
    exact edgesOf_ok (hs ax hax) hmem u hz
  · intro w hw; rw [List.mem_singleton.mp hw]; exact hu
  · intro w hw
    rw [Std.HashSet.contains_insert] at hw
    simp only [Std.HashSet.contains_empty, Bool.or_false, beq_iff_eq] at hw
    rw [← hw]; exact hu

/-! ## 2. The reach checks, one per candidate kind -/

/-- `a ⊑ b` is reached from `R = reachSet g (.cls a)`. -/
def subReached (R : Std.HashSet Node) (b : IRI) : Bool :=
  b == thing || R.contains (.cls b) || R.contains (.cls nothing)

/-- `c(a)` is reached from `R = reachSet g (.ind a)`. -/
def typeReached (R : Std.HashSet Node) (c : IRI) : Bool :=
  c == thing || R.contains (.cls c) || R.contains (.cls nothing)

/-- `a = b` is reached from `R = reachSet g (.ind a)`. -/
def sameReached (R : Std.HashSet Node) (b : IRI) : Bool := R.contains (.ind b)

/-- `r ⊑ s` is reached from `R = reachSet g (.obj r)`. -/
def objReached (R : Std.HashSet Node) (s : IRI) : Bool :=
  s == topObjectProperty || R.contains (.obj s) || R.contains (.obj bottomObjectProperty)

/-- `r ⊑ s` (data) is reached from `R = reachSet g (.dat r)`. -/
def datReached (R : Std.HashSet Node) (s : IRI) : Bool :=
  s == topDataProperty || R.contains (.dat s) || R.contains (.dat bottomDataProperty)

theorem subReached_holds {i : Interpretation d} {axs : List Axiom} (hs : satisfies i axs)
    {a b : IRI} (h : subReached (reachSet (mkGraph axs) (.cls a)) b = true) :
    axiomHolds i (.subClassOf (.named a) (.named b)) := by
  intro x hx
  simp only [subReached, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · exact i.thingExt x
  · exact reachSet_sound hs (imp_refl_cls i a) h x hx
  · exact absurd (reachSet_sound hs (imp_refl_cls i a) h x hx) (i.nothingExt x)

theorem typeReached_holds {i : Interpretation d} {axs : List Axiom} (hs : satisfies i axs)
    {a c : IRI} (h : typeReached (reachSet (mkGraph axs) (.ind a)) c = true) :
    axiomHolds i (.classAssertion (.named c) (.named a)) := by
  show classHolds i (i.individuals (.named a)) (.named c)
  simp only [typeReached, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · exact i.thingExt _
  · exact reachSet_sound hs (imp_refl_ind i a) h
  · exact absurd (reachSet_sound hs (imp_refl_ind i a) h) (i.nothingExt _)

theorem sameReached_holds {i : Interpretation d} {axs : List Axiom} (hs : satisfies i axs)
    {a b : IRI} (h : sameReached (reachSet (mkGraph axs) (.ind a)) b = true) :
    axiomHolds i (.sameIndividuals [.named a, .named b]) := by
  have he : i.individuals (.named a) = i.individuals (.named b) :=
    reachSet_sound hs (imp_refl_ind i a) h
  intro u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact he
  · exact he.symm
  · rfl

theorem objReached_holds {i : Interpretation d} {axs : List Axiom} (hs : satisfies i axs)
    {r s : IRI} (h : objReached (reachSet (mkGraph axs) (.obj r)) s = true) :
    axiomHolds i (.subObjectProperty (.named r) (.named s)) := by
  intro x y hxy
  simp only [objReached, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · exact i.topObjectExt x y
  · exact reachSet_sound hs (imp_refl_obj i r) h x y hxy
  · exact absurd (reachSet_sound hs (imp_refl_obj i r) h x y hxy) (i.bottomObjectExt x y)

theorem datReached_holds {i : Interpretation d} {axs : List Axiom} (hs : satisfies i axs)
    {r s : IRI} (h : datReached (reachSet (mkGraph axs) (.dat r)) s = true) :
    axiomHolds i (.subDataProperty r s) := by
  intro x y hxy
  simp only [datReached, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · exact i.topDataExt x y
  · exact reachSet_sound hs (imp_refl_dat i r) h x y hxy
  · exact absurd (reachSet_sound hs (imp_refl_dat i r) h x y hxy) (i.bottomDataExt x y)

/-! ## 3. Refuting: verified models of the current ontology with the rules -/

/-- A verified model of `cur` in which the lazy rules hold. -/
def GoodModel (N : List IRI) (cur : Ontology) (lazy : List SWRLRule) (m : SROIQD.SROIQDModel) :
    Prop :=
  ∃ (defs : DatatypeDefs) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
    satisfies (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) cur ∧
    ∀ r ∈ lazy, satisfiesDLSafeRule stdBuiltinSem N
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) r

/-- A verified probe on `cur ++ extra` gives a good model of `cur`. -/
theorem probe_good {cur extra : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {m : SROIQD.SROIQDModel}
    (h : proposeAndVerifyModelForCEGAR (cur ++ extra) N lazy = .verifiedModel m) :
    GoodModel N cur lazy m := by
  unfold proposeAndVerifyModelForCEGAR at h
  split at h
  · cases h
  rename_i defs p hn
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ev hprop
  split at h
  · cases h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hchk
  split at h
  · cases h
  split at h
  · cases h
  rename_i m' _
  split at h
  · rename_i hRules
    simp only [CEGARProbeResult.verifiedModel.injEq] at h
    subst h
    have hcm : SROIQD.checkModel p m' = true := hchk.2
    obtain ⟨hlit, hbi, hsat⟩ :=
      Normalize.normalizeWithDefs_satisfies_bwd hn _ (SROIQD.checkModel_models hcm)
    exact ⟨defs, hlit, hbi, fun ax hax => hsat ax (List.mem_append_left _ hax),
      findViolatedGroundRules_sound hRules defs hlit hbi⟩
  · split at h <;> cases h
  · cases h

/-! ### Indexed models

A pool entry keeps hash sets of the model's atoms and edges, proved to agree with the model's
lists (`atomIdx_iff`, `edgeIdx_iff`), and lookup maps that only guide the search: every hit they
suggest is checked against the hash sets. -/

theorem contains_fold_mono {α β : Type} [BEq β] [Hashable β] [LawfulBEq β] (f : α → β) :
    ∀ (l : List α) (s : Std.HashSet β) (y : β), s.contains y = true →
      (l.foldl (fun s a => s.insert (f a)) s).contains y = true
  | [], _, _, h => h
  | a :: l, s, y, h => by
    simp only [List.foldl_cons]
    exact contains_fold_mono f l _ y (by rw [Std.HashSet.contains_insert]; simp [h])

theorem contains_fold_of_mem {α β : Type} [BEq β] [Hashable β] [LawfulBEq β] (f : α → β) :
    ∀ (l : List α) (s : Std.HashSet β) (x : α), x ∈ l →
      (l.foldl (fun s a => s.insert (f a)) s).contains (f x) = true
  | [], _, _, h => by cases h
  | a :: l, s, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact contains_fold_mono f l _ _ (by rw [Std.HashSet.contains_insert]; simp)
    · exact contains_fold_of_mem f l _ x h

theorem mem_of_contains_fold' {α β : Type} [BEq β] [Hashable β] [LawfulBEq β] (f : α → β) :
    ∀ (l : List α) (s : Std.HashSet β) (y : β),
      (l.foldl (fun s a => s.insert (f a)) s).contains y = true →
      s.contains y = true ∨ ∃ x ∈ l, f x = y
  | [], _, _, h => .inl h
  | a :: l, s, y, h => by
    simp only [List.foldl_cons] at h
    rcases mem_of_contains_fold' f l _ y h with h | ⟨x, hx, he⟩
    · rw [Std.HashSet.contains_insert] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact .inr ⟨a, List.mem_cons_self .., h⟩
      · exact .inl h
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- The model's atoms, by world number. -/
def atomIdx (m : SROIQD.SROIQDModel) : Std.HashSet (String × Nat) :=
  m.graph.atoms.foldl (fun s (e : String × m.graph.World) => s.insert (e.1, e.2.val)) {}

/-- The model's edges, by world numbers. -/
def edgeIdx (m : SROIQD.SROIQDModel) : Std.HashSet (String × Nat × Nat) :=
  m.graph.edges.foldl
    (fun s (e : String × m.graph.World × m.graph.World) => s.insert (e.1, e.2.1.val, e.2.2.val)) {}

theorem atomIdx_iff (m : SROIQD.SROIQDModel) (p : String) (w : m.graph.World) :
    (atomIdx m).contains (p, w.val) = true ↔ m.graph.atom p w = true := by
  simp only [RoleChains.Graph.atom, List.contains_iff_mem]
  constructor
  · intro h
    rcases mem_of_contains_fold' (fun (e : String × m.graph.World) => (e.1, e.2.val))
      m.graph.atoms {} _ h with h | ⟨⟨p', w'⟩, hx, he⟩
    · simp at h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hw⟩ := he
      rwa [show w' = w from Fin.ext hw] at hx
  · intro h
    exact contains_fold_of_mem (fun (e : String × m.graph.World) => (e.1, e.2.val))
      m.graph.atoms {} (p, w) h

theorem edgeIdx_iff (m : SROIQD.SROIQDModel) (r : String) (u v : m.graph.World) :
    (edgeIdx m).contains (r, u.val, v.val) = true ↔ m.graph.edge r u v = true := by
  simp only [RoleChains.Graph.edge, List.contains_iff_mem]
  constructor
  · intro h
    rcases mem_of_contains_fold'
      (fun (e : String × m.graph.World × m.graph.World) => (e.1, e.2.1.val, e.2.2.val))
      m.graph.edges {} _ h with h | ⟨⟨r', u', v'⟩, hx, he⟩
    · simp at h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hu, hv⟩ := he
      rwa [show u' = u from Fin.ext hu, show v' = v from Fin.ext hv] at hx
  · intro h
    exact contains_fold_of_mem
      (fun (e : String × m.graph.World × m.graph.World) => (e.1, e.2.1.val, e.2.2.val))
      m.graph.edges {} (r, u, v) h

/-- The worlds of the named individuals; the first entry of a name wins, as in `List.lookup`. -/
def nomIdx (m : SROIQD.SROIQDModel) : Std.HashMap IRI Nat :=
  m.nominals.foldr (fun (e : IRI × m.graph.World) mp => mp.insert e.1 e.2.val) {}

theorem nomIdx_lookup {W : Type} (f : W → Nat) :
    ∀ (l : List (IRI × W)) (a : IRI),
      (l.foldr (fun (e : IRI × W) mp => mp.insert e.1 (f e.2)) ({} : Std.HashMap IRI Nat))[a]? =
        (l.lookup a).map f
  | [], a => by simp [List.lookup]
  | (k, v) :: l, a => by
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup]
    by_cases h : k = a
    · subst h; simp
    · have h' : (a == k) = false := by simp [Ne.symm h]
      simp [h, h', nomIdx_lookup f l a]

theorem nomIdx_val (m : SROIQD.SROIQDModel) (a : IRI) :
    ((nomIdx m)[a]?).getD 0 = (m.nomVal a).val := by
  unfold nomIdx SROIQD.SROIQDModel.nomVal
  rw [nomIdx_lookup (fun (w : m.graph.World) => w.val) m.nominals a]
  cases m.nominals.lookup a <;> rfl

/-- A pool entry: a model, its trusted indexes, and untrusted lookup maps. -/
structure PoolM where
  m : SROIQD.SROIQDModel
  atoms : Std.HashSet (String × Nat)
  edges : Std.HashSet (String × Nat × Nat)
  noms : Std.HashMap IRI Nat
  classWorlds : Std.HashMap String (Array Nat)
  propEdges : Std.HashMap String (Array (Nat × Nat))
  dataByProp : Std.HashMap String (List (m.graph.World × Datatypes.Value))

def mkPoolM (m : SROIQD.SROIQDModel) : PoolM where
  m := m
  atoms := atomIdx m
  edges := edgeIdx m
  noms := nomIdx m
  classWorlds := m.graph.atoms.foldl (fun mp (p, w) => mp.alter p fun l => some ((l.getD #[]).push w.val)) {}
  propEdges := m.graph.edges.foldl
    (fun mp (r, u, v) => mp.alter r fun l => some ((l.getD #[]).push (u.val, v.val))) {}
  dataByProp := m.dataEdges.foldl (fun mp (r, w, v) => mp.alter r fun l => some ((w, v) :: l.getD [])) {}

/-- The trusted fields of a pool entry agree with its model. -/
def PoolM.Faithful (p : PoolM) : Prop :=
  p.atoms = atomIdx p.m ∧ p.edges = edgeIdx p.m ∧ p.noms = nomIdx p.m

theorem mkPoolM_faithful (m : SROIQD.SROIQDModel) : (mkPoolM m).Faithful := ⟨rfl, rfl, rfl⟩

/-- The world number of a named individual, by the index. -/
def PoolM.nom (p : PoolM) (a : IRI) : Nat := (p.noms[a]?).getD 0

theorem PoolM.nom_eq {p : PoolM} (hp : p.Faithful) (a : IRI) : p.nom a = (p.m.nomVal a).val := by
  unfold PoolM.nom; rw [hp.2.2]; exact nomIdx_val p.m a

/-- `a ⋢ b` read off an entry: a world in `a` and not in `b`. -/
def subP (p : PoolM) (a b : IRI) : Bool :=
  a != thing && a != nothing && b != thing && b != nothing &&
  (p.classWorlds.getD a #[]).any fun w =>
    if w < p.m.graph.additionalWorlds + 1 then
      p.atoms.contains (a, w) && !p.atoms.contains (b, w) else false

/-- `¬ c(a)` read off an entry. -/
def typeP (p : PoolM) (c a : IRI) : Bool :=
  c != thing && c != nothing && !p.atoms.contains (c, p.nom a)

/-- `a ≠ b` read off an entry. -/
def sameP (p : PoolM) (a b : IRI) : Bool := p.nom a != p.nom b

/-- `r ⋢ s` read off an entry: an `r`-edge that is not an `s`-edge. -/
def objP (p : PoolM) (r s : IRI) : Bool :=
  r != topObjectProperty && r != bottomObjectProperty && s != topObjectProperty &&
    s != bottomObjectProperty &&
  (p.propEdges.getD r #[]).any fun (u, v) =>
    if u < p.m.graph.additionalWorlds + 1 ∧ v < p.m.graph.additionalWorlds + 1 then
      p.edges.contains (r, u, v) && !p.edges.contains (s, u, v) else false

/-- `r ⋢ s` (data) read off an entry: an `r`-value that is not an `s`-value. -/
def datP (p : PoolM) (r s : IRI) : Bool :=
  r != topDataProperty && r != bottomDataProperty && s != topDataProperty &&
    s != bottomDataProperty &&
  (p.dataByProp.getD r []).any fun (w, v) => p.m.hasDataEdge r w v && !p.m.hasDataEdge s w v

section
variable (p : PoolM) (hp : p.Faithful) (defs : DatatypeDefs)
  (hlit : defs.lookup literalDatatype = none)
  (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none)
include hp

theorem subP_fails {a b : IRI} (h : subP p a b = true) :
    ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.subClassOf (.named a) (.named b)) := by
  simp only [subP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨haT, haN⟩, hbT⟩, hbN⟩, hw⟩ := h
  obtain ⟨w, -, hw⟩ := Array.any_eq_true'.mp hw
  split at hw
  · rename_i hlt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨hxa, hxb⟩ := hw
    rw [hp.1] at hxa hxb
    let x : p.m.graph.World := ⟨w, hlt⟩
    have hxa' := (atomIdx_iff p.m a x).mp hxa
    have hxb' : p.m.graph.atom b x = false := by
      cases hc : p.m.graph.atom b x
      · rfl
      · rw [← atomIdx_iff] at hc; simp [x, hxb] at hc
    intro hs
    have := hs x (by simp [classHolds, haT, haN, hxa'])
    simp [classHolds, hbT, hbN, hxb'] at this
  · cases hw

theorem typeP_fails {c a : IRI} (h : typeP p c a = true) :
    ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.classAssertion (.named c) (.named a)) := by
  simp only [typeP, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hT, hN⟩, hat⟩ := h
  rw [hp.1, PoolM.nom_eq hp] at hat
  have hat' : p.m.graph.atom c (p.m.nomVal a) = false := by
    cases hc : p.m.graph.atom c (p.m.nomVal a)
    · rfl
    · rw [← atomIdx_iff] at hc; simp [hat] at hc
  intro hc
  simp [axiomHolds, classHolds, hT, hN, SROIQD.SROIQDModel.indVal, hat'] at hc

theorem sameP_fails {a b : IRI} (h : sameP p a b = true) :
    ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.sameIndividuals [.named a, .named b]) := by
  simp only [sameP, bne_iff_ne, ne_eq, PoolM.nom_eq hp] at h
  intro hs
  exact h (congrArg Fin.val
    (hs _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem objP_fails {r s : IRI} (h : objP p r s = true) :
    ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.subObjectProperty (.named r) (.named s)) := by
  simp only [objP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hrT, hrB⟩, hsT⟩, hsB⟩, hw⟩ := h
  obtain ⟨⟨u, v⟩, -, hw⟩ := Array.any_eq_true'.mp hw
  split at hw
  · rename_i hlt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨hr, hs⟩ := hw
    rw [hp.2.1] at hr hs
    let x : p.m.graph.World := ⟨u, hlt.1⟩
    let y : p.m.graph.World := ⟨v, hlt.2⟩
    have hr' := (edgeIdx_iff p.m r x y).mp hr
    have hs' : p.m.graph.edge s x y = false := by
      cases hc : p.m.graph.edge s x y
      · rfl
      · rw [← edgeIdx_iff] at hc; simp [x, y, hs] at hc
    intro hsub
    have := hsub x y (by simp [objectHolds, hrT, hrB, hr'])
    simp [objectHolds, hsT, hsB, hs'] at this
  · cases hw

omit hp in
theorem datP_fails {r s : IRI} (h : datP p r s = true) :
    ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi)
      (.subDataProperty r s) := by
  simp only [datP, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hrT, hrB⟩, hsT⟩, hsB⟩, hw⟩ := h
  obtain ⟨⟨w, v⟩, -, hw⟩ := List.any_eq_true.mp hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hr, hs⟩ := hw
  intro hsub
  have := hsub w (some v) (by simp [hrT, hrB, hr])
  simp [hsT, hsB, hs] at this

end

/-- **A refutation transfers to the official semantics.** An interpretation of `o ++ act` in which
    the rolled-up rules hold and `φ` fails shows that `o` with the rules does not entail `φ`. -/
theorem not_entails_of_model {N : List IRI} {o act : Ontology} {rules : List SWRLRule}
    {φ : Axiom} (hrf : (o ++ act).realFree = true)
    (hsafe : rulesRealSafeBuiltins (rules.map rollupLocalDataVars) = true)
    (hφ : φ.isHierarchyFact = true) (hφrf : Ontology.realFree [φ] = true)
    (j : Interpretation datatypeMap) (hj : satisfies j (o ++ act))
    (hr : ∀ r ∈ rules.map rollupLocalDataVars, satisfiesDLSafeRule stdBuiltinSem N j r)
    (hn : ¬ axiomHolds j φ) :
    ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ] := by
  intro hE
  have hE' : EntailsWithRules realDatatypeMap realBuiltinSem N (o ++ act)
      (rules.map rollupLocalDataVars) [φ] := by
    rintro i ⟨assign, hs, hrl⟩
    exact hE i ⟨assign, fun ax hax => hs ax (List.mem_append_left _ hax), fun r hr0 =>
      (rollupLocalDataVars_real_holds_iff N _ r).mp (hrl _ (List.mem_map_of_mem hr0))⟩
  have hD := (entailsWithRules_real_iff_builtins N hrf hsafe hφrf).mpr hE'
  obtain ⟨assign, hq⟩ := hD j ⟨fun d l => j.individuals (.anonymous d l),
    by rw [Interpretation.withAnonymous_self']; exact hj,
    by rw [Interpretation.withAnonymous_self']; exact hr⟩
  have h1 := hq φ (List.mem_singleton_self _)
  have h2 := (axiomHolds_withAnonymous_agree j (a1 := fun d l => j.individuals (.anonymous d l))
    (a2 := assign) (fun d hd => by simp [anonDocs_of_hierarchyFact hφ] at hd)).mpr h1
  rw [Interpretation.withAnonymous_self'] at h2
  exact hn h2

theorem good_not_entails {N : List IRI} {o act : Ontology} {rules : List SWRLRule}
    {m : SROIQD.SROIQDModel} (hg : GoodModel N (o ++ act) (rules.map rollupLocalDataVars) m)
    (hrf : (o ++ act).realFree = true)
    (hsafe : rulesRealSafeBuiltins (rules.map rollupLocalDataVars) = true)
    {φ : Axiom} (hφ : φ.isHierarchyFact = true) (hφrf : Ontology.realFree [φ] = true)
    (hn : ∀ defs hlit hbi,
      ¬ axiomHolds (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) φ) :
    ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ] := by
  obtain ⟨defs, hlit, hbi, hs, hr⟩ := hg
  exact not_entails_of_model hrf hsafe hφ hφrf _ hs hr (hn defs hlit hbi)

/-! ## 4. Candidates, the model pool, and the sub-data step -/

/-- Sub-class pairs over `NC` that are not reached. -/
def subCands (g : Graph) (NC : List IRI) : List (IRI × IRI) :=
  NC.flatMap fun a =>
    let R := reachSet g (.cls a)
    (NC.filter fun b => !subReached R b).map (a, ·)

/-- (individual, class) pairs that are not reached. -/
def typeCands (g : Graph) (inds NC : List IRI) : List (IRI × IRI) :=
  inds.flatMap fun a =>
    let R := reachSet g (.ind a)
    (NC.filter fun c => !typeReached R c).map (a, ·)

/-- Pairs of distinct individuals that are not reached. -/
def sameCands (g : Graph) (inds : List IRI) : List (IRI × IRI) :=
  inds.flatMap fun a =>
    let R := reachSet g (.ind a)
    (inds.filter fun b => a != b && !sameReached R b).map (a, ·)

/-- Pairs of distinct object properties that are not reached. -/
def objCands (g : Graph) (ps : List IRI) : List (IRI × IRI) :=
  ps.flatMap fun r =>
    let R := reachSet g (.obj r)
    (ps.filter fun s => r != s && !objReached R s).map (r, ·)

/-- Pairs of distinct data properties that are not reached (not written, under
    `--all-inferred`). -/
def datCands (g : Graph) (all : Bool) (written : List Axiom) (dps : List IRI) : List (IRI × IRI) :=
  dps.flatMap fun r =>
    let R := reachSet g (.dat r)
    (dps.filter fun s => r != s &&
      (if all then !written.contains (.subDataProperty r s) else !datReached R s)).map (r, ·)

theorem mem_cands {xs : List IRI} {f : IRI → List IRI} {a b : IRI} (ha : a ∈ xs)
    (hb : b ∈ f a) : (a, b) ∈ xs.flatMap fun a => (f a).map (a, ·) :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- The result of growing the pool. -/
inductive Grow where
  | ok (pool : Array PoolM)
  | violated (axs : List Axiom)
  | failed

/-- Add a probe model for each candidate the pool does not refute yet. -/
def grow (cur : Ontology) (N : List IRI) (lazy : List SWRLRule)
    (refuted : PoolM → IRI × IRI → Bool) (witness : IRI × IRI → Axiom) :
    Array PoolM → List (IRI × IRI) → Grow
  | pool, [] => .ok pool
  | pool, p :: ps =>
    if pool.any (refuted · p) then grow cur N lazy refuted witness pool ps
    else match Observability.timed "certify.probe"
        (fun _ => proposeAndVerifyModelForCEGAR (cur ++ [witness p]) N lazy)
        (fun _ => [("pool", .nat pool.size), ("left", .nat ps.length)]) with
      | .verifiedModel m => grow cur N lazy refuted witness (pool.push (mkPoolM m)) ps
      | .violated axs => .violated axs
      | _ => .failed

/-- A pool entry of a good model, with faithful indexes. -/
def GoodP (N : List IRI) (cur : Ontology) (lazy : List SWRLRule) (p : PoolM) : Prop :=
  GoodModel N cur lazy p.m ∧ p.Faithful

/-- What a grow result guarantees: a pool of good models, or axioms that hold wherever the rules
    do. -/
def GrowOK (N : List IRI) (cur : Ontology) (lazy : List SWRLRule) : Grow → Prop
  | .ok pool => ∀ p ∈ pool, GoodP N cur lazy p
  | .violated axs => ActOK N lazy axs
  | .failed => True

theorem grow_ok {cur : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {refuted : PoolM → IRI × IRI → Bool} {witness : IRI × IRI → Axiom} :
    ∀ (pool : Array PoolM) (ps : List (IRI × IRI)),
      (∀ p ∈ pool, GoodP N cur lazy p) →
      GrowOK N cur lazy (grow cur N lazy refuted witness pool ps)
  | pool, [], h => h
  | pool, p :: ps, h => by
    simp only [grow, Observability.timed]
    split
    · exact grow_ok pool ps h
    · split
      · rename_i m hm
        apply grow_ok
        intro m' hm'
        rcases Array.mem_push.mp hm' with hm' | rfl
        · exact h m' hm'
        · exact ⟨probe_good hm, mkPoolM_faithful m⟩
      · rename_i axs hv
        exact fun j hr => probe_violated hv j hr
      · trivial

/-- Continue with the pool, or pass on a violation or failure. -/
def Grow.bind : Grow → (Array PoolM → Grow) → Grow
  | .ok pool, k => k pool
  | .violated axs, _ => .violated axs
  | .failed, _ => .failed

theorem Grow.bind_ok {N : List IRI} {cur : Ontology} {lazy : List SWRLRule} {g : Grow}
    {k : Array PoolM → Grow} (hg : GrowOK N cur lazy g)
    (hk : ∀ pool, (∀ p ∈ pool, GoodP N cur lazy p) → GrowOK N cur lazy (k pool)) :
    GrowOK N cur lazy (g.bind k) := by
  cases g with
  | ok pool => exact hk pool hg
  | violated axs => exact hg
  | failed => trivial

/-- Grow the pool for every kind of candidate, in turn. -/
def growAll (cur : Ontology) (N : List IRI) (lazy : List SWRLRule) (fresh F : IRI)
    (pool : Array PoolM) (subs types sames objs dats : List (IRI × IRI)) : Grow :=
  (grow cur N lazy (fun p (a, b) => subP p a b)
      (fun (a, b) => .classAssertion (.intersection (.named a) (.complement (.named b))) (.named fresh))
      pool subs).bind fun pool =>
  (grow cur N lazy (fun p (a, c) => typeP p c a)
      (fun (a, c) => .classAssertion (.complement (.named c)) (.named a)) pool types).bind fun pool =>
  (grow cur N lazy (fun p (a, b) => sameP p a b)
      (fun (a, b) => .differentIndividuals [.named a, .named b]) pool sames).bind fun pool =>
  (grow cur N lazy (fun p (r, s) => objP p r s)
    (fun (r, s) => .classAssertion (.intersection (.objectSome (.named r) (.named F))
      (.objectAll (.named s) (.complement (.named F)))) (.named fresh)) pool objs).bind fun pool =>
  -- data: a value of `r` on a fresh individual; then the value `v` of `r` some model has, as an
  -- `r`-value that is no `s`-value; pairs neither refutes go to the rule check
  (growData cur N lazy (fun (r, _) =>
      .classAssertion (.dataSome r (.datatype literalDatatype)) (.named fresh)) pool dats).bind
    fun pool =>
      let litOf := fun (r : IRI) => pool.findSome? fun p =>
        (p.dataByProp.getD r []).findSome? fun (_, v) => valueToLiteral? v
      growData cur N lazy (fun (r, s) => match litOf r with
        | some l => .classAssertion (.intersection (.dataValue r l)
            (.dataAll s (.complement (.oneOf [l])))) (.named fresh)
        | none => .classAssertion (.dataSome r (.datatype literalDatatype)) (.named fresh))
        pool dats
where
  /-- Like `grow`, but an undecided probe skips the pair: the rule check decides it. -/
  growData (cur : Ontology) (N : List IRI) (lazy : List SWRLRule) (witness : IRI × IRI → Axiom) :
      Array PoolM → List (IRI × IRI) → Grow
    | pool, [] => .ok pool
    | pool, (r, s) :: ps =>
      if pool.any (datP · r s) then growData cur N lazy witness pool ps
      else match Observability.timed "certify.dprobe"
          (fun _ => proposeAndVerifyModelForCEGAR (cur ++ [witness (r, s)]) N lazy)
          (fun r => [("result", .str (match r with
            | .verifiedModel _ => "model" | .violated _ => "violated" | .refuted => "refuted"
            | .unknown => "unknown"))]) with
        | .verifiedModel m => growData cur N lazy witness (pool.push (mkPoolM m)) ps
        | .violated axs => .violated axs
        | _ => growData cur N lazy witness pool ps

theorem growData_ok {cur : Ontology} {N : List IRI} {lazy : List SWRLRule}
    {witness : IRI × IRI → Axiom} :
    ∀ (pool : Array PoolM) (ps : List (IRI × IRI)),
      (∀ p ∈ pool, GoodP N cur lazy p) →
      GrowOK N cur lazy (growAll.growData cur N lazy witness pool ps)
  | pool, [], h => h
  | pool, (r, s) :: ps, h => by
    simp only [growAll.growData, Observability.timed]
    split
    · exact growData_ok pool ps h
    · split
      · rename_i m hm
        apply growData_ok
        intro p' hp'
        rcases Array.mem_push.mp hp' with hp' | rfl
        · exact h p' hp'
        · exact ⟨probe_good hm, mkPoolM_faithful m⟩
      · rename_i axs hv
        exact fun j hr => probe_violated hv j hr
      · exact growData_ok pool ps h

theorem growAll_ok {cur : Ontology} {N : List IRI} {lazy : List SWRLRule} {fresh F : IRI}
    {pool : Array PoolM} {subs types sames objs dats : List (IRI × IRI)}
    (h : ∀ p ∈ pool, GoodP N cur lazy p) :
    GrowOK N cur lazy (growAll cur N lazy fresh F pool subs types sames objs dats) :=
  Grow.bind_ok (grow_ok _ _ h) fun _ h1 => Grow.bind_ok (grow_ok _ _ h1) fun _ h2 =>
    Grow.bind_ok (grow_ok _ _ h2) fun _ h3 => Grow.bind_ok (grow_ok _ _ h3) fun _ h4 =>
      Grow.bind_ok (growData_ok _ _ h4) fun _ h5 => growData_ok _ _ h5

/-- Every candidate is refuted by an entry of the pool. -/
def covered (pool : Array PoolM) (subs types sames objs : List (IRI × IRI)) : Bool :=
  subs.all (fun (a, b) => pool.any (subP · a b)) &&
  types.all (fun (a, c) => pool.any (typeP · c a)) &&
  sames.all (fun (a, b) => pool.any (sameP · a b)) &&
  objs.all (fun (r, s) => pool.any (objP · r s))

/-- The entailed pairs among the data candidates, each decided by `SWRL.subDataRuleCheck` on `o`
    with the rules; `none` when one is undecided. -/
def dataExtra (o : Ontology) (rules : List SWRLRule) (N : List IRI) (cands : List (IRI × IRI)) :
    Option (List Axiom) :=
  (cands.mapM fun (r, s) =>
    (SWRL.subDataRuleCheck o rules N r s).map fun (b : Bool) =>
      cond b [Axiom.subDataProperty r s] []).map List.flatten

theorem dataExtra_spec {o : Ontology} {rules : List SWRLRule} {N : List IRI}
    {cands : List (IRI × IRI)} {extra : List Axiom} (h : dataExtra o rules N cands = some extra) :
    (∀ ax ∈ extra, EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax]) ∧
    (∀ r s, (r, s) ∈ cands →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules [.subDataProperty r s] →
      Axiom.subDataProperty r s ∈ extra) := by
  unfold dataExtra at h
  obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.mp h
  have hsp := Classifiers.mapM_some_spec _ rows hrows
  constructor
  · intro ax hax
    obtain ⟨row, hrow, hax'⟩ := List.mem_flatten.mp hax
    obtain ⟨⟨r, s⟩, -, hf⟩ := hsp.1 row hrow
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
    cases b with
    | false => simp at hax'
    | true =>
      simp only [Bool.cond_true, List.mem_singleton] at hax'
      subst hax'
      exact (SWRL.subDataRuleCheck_sound hb).mp rfl
  · intro r s hc hent
    obtain ⟨row, hrow, hf⟩ := hsp.2 _ hc
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
    have hbt := (SWRL.subDataRuleCheck_sound hb).mpr hent
    subst hbt
    exact List.mem_flatten.mpr ⟨_, hrow, by simp⟩

/-! ## 5. Facts about the candidate axioms -/

theorem sub_fact (a b : IRI) : (Axiom.subClassOf (.named a) (.named b)).isHierarchyFact = true := rfl
theorem type_fact (c a : IRI) :
    (Axiom.classAssertion (.named c) (.named a)).isHierarchyFact = true := rfl
theorem same_fact (a b : IRI) :
    (Axiom.sameIndividuals [.named a, .named b]).isHierarchyFact = true := rfl
theorem obj_fact (r s : IRI) :
    (Axiom.subObjectProperty (.named r) (.named s)).isHierarchyFact = true := rfl
theorem dat_fact (r s : IRI) : (Axiom.subDataProperty r s).isHierarchyFact = true := rfl

theorem sub_rf (a b : IRI) : Ontology.realFree [Axiom.subClassOf (.named a) (.named b)] = true := rfl
theorem type_rf (c a : IRI) :
    Ontology.realFree [Axiom.classAssertion (.named c) (.named a)] = true := rfl
theorem same_rf (a b : IRI) :
    Ontology.realFree [Axiom.sameIndividuals [.named a, .named b]] = true := rfl
theorem obj_rf (r s : IRI) :
    Ontology.realFree [Axiom.subObjectProperty (.named r) (.named s)] = true := rfl

/-! ## 6. One certification round -/

/-- The class of the object-property witness `∃r.F ⊓ ∀s.¬F`. -/
def witnessClass : IRI := "urn:sabrina:certify#F"

/-- The result of a round. -/
inductive Round where
  | ok (extra : List Axiom)
  | violated (axs : List Axiom)
  | failed

/-- The candidates of a round: those not reached in the hierarchy facts of `o ++ out`. -/
structure Cands where
  subs : List (IRI × IRI)
  types : List (IRI × IRI)
  sames : List (IRI × IRI)
  objs : List (IRI × IRI)
  dats : List (IRI × IRI)

def candsOf (o : Ontology) (decls : List EntityDecl) (opts : MaterializeOptions)
    (out : List Axiom) : Cands :=
  let g := mkGraph (hierarchyFacts (o ++ out))
  let NC := CoupledMaterialize.matClasses o decls
  let inds := Classification.collectNamedIndividuals o decls
  { subs := if CoupledMaterialize.wantSub opts then subCands g NC else []
    types := if CoupledMaterialize.wantTypes opts then typeCands g inds NC else []
    sames := if opts.includeSameIndividuals then sameCands g inds else []
    objs := if opts.includeSubObjectProperties then
      objCands g (collectNamedObjectProperties o decls) else []
    dats := if opts.includeSubDataProperties then
      datCands g opts.includeAllSubDataProperties (o ++ out) (namedDataProperties o decls) else [] }

/-- Certify `out` for `cur = o ++ act`: grow the pool from `m0`, check that it refutes every
    candidate, then decide the data candidates. -/
def certifyRound (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (N : List IRI) (lazy : List SWRLRule) (cur : Ontology)
    (out : List Axiom) (m0 : SROIQD.SROIQDModel) : Round :=
  let c := Observability.timed "certify.cands" (fun _ => candsOf o decls opts out)
    (fun c => [("subs", .nat c.subs.length), ("types", .nat c.types.length),
      ("sames", .nat c.sames.length), ("objs", .nat c.objs.length), ("dats", .nat c.dats.length)])
  match Observability.timed "certify.grow"
      (fun _ => growAll cur N lazy (freshWitnessInd N) witnessClass #[mkPoolM m0] c.subs c.types
        c.sames c.objs c.dats)
      (fun g => [("result", .str (match g with | .ok p => s!"ok:{p.size}" | .violated _ => "violated" | .failed => "failed"))]) with
  | .violated axs => .violated axs
  | .failed => .failed
  | .ok pool =>
    if !covered pool c.subs c.types c.sames c.objs then .failed else
    Observability.emit "certify.data_left"
      (fun _ => [("left", .nat (c.dats.filter fun (r, s) => !pool.any (datP · r s)).length)
        ]) fun _ =>
    match Observability.timed "certify.data"
        (fun _ => dataExtra o rules N (c.dats.filter fun (r, s) => !pool.any (datP · r s)))
        (fun r => [("answered", .bool r.isSome),
          ("left", .nat (c.dats.filter fun (r, s) => !pool.any (datP · r s)).length)]) with
    | none => .failed
    | some extra => .ok extra

theorem mem_hf_mono {o out extra : List Axiom} :
    ∀ ax ∈ o ++ out, ax.isHierarchyFact = true → ax ∈ o ++ (out ++ extra) := by
  intro ax hax _
  simp only [List.mem_append] at hax ⊢
  rcases hax with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **A certified round is complete.** -/
theorem certifyRound_spec {o act : Ontology} {decls : List EntityDecl} {rules : List SWRLRule}
    {opts : MaterializeOptions} {N : List IRI} {out : List Axiom} {m0 : SROIQD.SROIQDModel}
    (hrf : (o ++ act).realFree = true)
    (hsafe : rulesRealSafeBuiltins (rules.map rollupLocalDataVars) = true)
    (hm0 : GoodModel N (o ++ act) (rules.map rollupLocalDataVars) m0) :
    (∀ axs, certifyRound o decls rules opts N (rules.map rollupLocalDataVars) (o ++ act) out m0 =
        .violated axs → ActOK N (rules.map rollupLocalDataVars) axs) ∧
    (∀ extra, certifyRound o decls rules opts N (rules.map rollupLocalDataVars) (o ++ act) out m0 =
        .ok extra →
      (∀ ax ∈ extra, EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax]) ∧
      SWRLCoreComplete N opts o decls rules (out ++ extra)) := by
  have hpool0 : ∀ p ∈ (#[mkPoolM m0] : Array PoolM),
      GoodP N (o ++ act) (rules.map rollupLocalDataVars) p := by
    intro p hp; simp at hp; subst hp; exact ⟨hm0, mkPoolM_faithful m0⟩
  have hgrow := growAll_ok (fresh := freshWitnessInd N) (F := witnessClass)
    (subs := (candsOf o decls opts out).subs) (types := (candsOf o decls opts out).types)
    (sames := (candsOf o decls opts out).sames) (objs := (candsOf o decls opts out).objs)
    (dats := (candsOf o decls opts out).dats) hpool0
  unfold certifyRound
  dsimp only [Observability.timed, Observability.emit]
  constructor
  · intro axs h
    try dsimp only at h
    split at h
    · rename_i axs' he
      rw [he] at hgrow
      cases h; exact hgrow
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  · intro extra h
    try dsimp only at h
    split at h
    · cases h
    · cases h
    rename_i pool he
    rw [he] at hgrow
    split at h
    · cases h
    rename_i hcov
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hcov
    split at h
    · cases h
    rename_i extra hext
    cases h
    obtain ⟨hextS, hextC⟩ := dataExtra_spec hext
    simp only [covered, Bool.and_eq_true, List.all_eq_true] at hcov
    obtain ⟨⟨⟨hcS, hcT⟩, hcQ⟩, hcO⟩ := hcov
    -- refutation by a pool model
    have refute : ∀ {φ : Axiom} (ref : PoolM → Bool),
        φ.isHierarchyFact = true → Ontology.realFree [φ] = true →
        (∀ p, p.Faithful → ∀ defs hlit hbi, ref p = true →
          ¬ axiomHolds (Normalize.withExpandedDefs p.m.toInterpretation defs hlit hbi) φ) →
        pool.any ref = true →
        ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules [φ] := by
      intro φ ref hφ hφrf hfail hany
      obtain ⟨p, hp, hr⟩ := array_any_mem hany
      exact good_not_entails (hgrow p hp).1 hrf hsafe hφ hφrf
        fun defs hlit hbi => hfail p (hgrow p hp).2 defs hlit hbi hr
    refine ⟨hextS, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro hw a b ha hb hent
      refine entails_hierarchyFacts_mono mem_hf_mono
        (entails_hierarchyFacts_of_holds fun J hJ => ?_)
      cases hr : subReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.cls a)) b
      · have hmem : (a, b) ∈ (candsOf o decls opts out).subs := by
          simp only [candsOf, hw, ↓reduceIte, subCands]
          exact mem_cands ha (List.mem_filter.mpr ⟨hb, by simp [hr]⟩)
        exact absurd hent (refute _ (sub_fact a b) (sub_rf a b)
          (fun p hp _ _ _ h => subP_fails p hp _ _ _ h) (hcS _ hmem))
      · exact subReached_holds hJ hr
    · intro hw a c ha hc hent
      refine entails_hierarchyFacts_mono mem_hf_mono
        (entails_hierarchyFacts_of_holds fun J hJ => ?_)
      cases hr : typeReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.ind a)) c
      · have hmem : (a, c) ∈ (candsOf o decls opts out).types := by
          simp only [candsOf, hw, ↓reduceIte, typeCands]
          exact mem_cands ha (List.mem_filter.mpr ⟨hc, by simp [hr]⟩)
        exact absurd hent (refute _ (type_fact c a) (type_rf c a)
          (fun p hp _ _ _ h => typeP_fails p hp _ _ _ h) (hcT _ hmem))
      · exact typeReached_holds hJ hr
    · intro hw a b ha hb hne hent
      refine entails_hierarchyFacts_mono mem_hf_mono
        (entails_hierarchyFacts_of_holds fun J hJ => ?_)
      cases hr : sameReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.ind a)) b
      · have hmem : (a, b) ∈ (candsOf o decls opts out).sames := by
          simp only [candsOf, hw, ↓reduceIte, sameCands]
          exact mem_cands ha (List.mem_filter.mpr ⟨hb, by simp [hr, hne]⟩)
        exact absurd hent (refute _ (same_fact a b) (same_rf a b)
          (fun p hp _ _ _ h => sameP_fails p hp _ _ _ h) (hcQ _ hmem))
      · exact sameReached_holds hJ hr
    · intro hw r s hr' hs hne hent
      refine entails_hierarchyFacts_mono mem_hf_mono
        (entails_hierarchyFacts_of_holds fun J hJ => ?_)
      cases hr : objReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.obj r)) s
      · have hmem : (r, s) ∈ (candsOf o decls opts out).objs := by
          simp only [candsOf, hw, ↓reduceIte, objCands]
          exact mem_cands hr' (List.mem_filter.mpr ⟨hs, by simp [hr, hne]⟩)
        exact absurd hent (refute _ (obj_fact r s) (obj_rf r s)
          (fun p hp _ _ _ h => objP_fails p hp _ _ _ h) (hcO _ hmem))
      · exact objReached_holds hJ hr
    · intro hw r s hr' hs hne hent
      have hinExtra : (r, s) ∈ (candsOf o decls opts out).dats →
          Axiom.subDataProperty r s ∈ o ++ (out ++ extra) := fun hm => by
        cases hd : pool.any (datP · r s)
        · exact List.mem_append_right _ (List.mem_append_right _
            (hextC r s (List.mem_filter.mpr ⟨hm, by simp [hd]⟩) hent))
        · obtain ⟨p, -, hp⟩ := array_any_mem hd
          have hrT : r ≠ topDataProperty := by
            simp only [datP, Bool.and_eq_true, bne_iff_ne] at hp; exact hp.1.1.1.1
          exact absurd hent (refute _ (dat_fact r s)
            (by simp [Ontology.realFree, Axiom.realFree, hrT])
            (fun p _ _ _ _ h => datP_fails p _ _ _ h) hd)
      have hmemOf : ∀ ax ∈ o ++ (out ++ extra), ax = .subDataProperty r s →
          Entails realDatatypeMap (hierarchyFacts (o ++ (out ++ extra))) [.subDataProperty r s] :=
        fun ax hax he => he ▸ entails_hierarchyFacts_of_mem hax (he ▸ dat_fact r s)
      cases hall : opts.includeAllSubDataProperties
      · refine ⟨?_, fun h => by cases h⟩
        cases hr : datReached (reachSet (mkGraph (hierarchyFacts (o ++ out))) (.dat r)) s
        · have hmem : (r, s) ∈ (candsOf o decls opts out).dats := by
            simp only [candsOf, hw, hall, ↓reduceIte, datCands]
            exact mem_cands hr' (List.mem_filter.mpr ⟨hs, by simp [hr, hne]⟩)
          exact hmemOf _ (hinExtra hmem) rfl
        · exact entails_hierarchyFacts_mono mem_hf_mono
            (entails_hierarchyFacts_of_holds fun J hJ => datReached_holds hJ hr)
      · have hin : Axiom.subDataProperty r s ∈ o ++ (out ++ extra) := by
          cases hc : (o ++ out).contains (.subDataProperty r s)
          · have hmem : (r, s) ∈ (candsOf o decls opts out).dats := by
              simp only [candsOf, hw, hall, ↓reduceIte, datCands]
              exact mem_cands hr' (List.mem_filter.mpr ⟨hs, by simp at hc; simp [hc, hne]⟩)
            exact hinExtra hmem
          · exact mem_hf_mono _ (List.elem_iff.mp hc) rfl
        exact ⟨hmemOf _ hin rfl, fun _ => hin⟩

/-! ## 7. The CEGAR loop -/

/-- The hierarchy facts of `act` that `o` does not assert. The pipeline on `o ++ act` treats them
    as asserted, so it does not write them. -/
def actFacts (o act : Ontology) : List Axiom :=
  act.filter fun ax => ax.isHierarchyFact && !o.contains ax

/-- Rounds of the loop: each adds the instances of violated rules; without a verified model
    after them the route declines. -/
def certRounds : Nat := 256

def certLoop (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (w : Nat) (strategy : Strategy) (N : List IRI) :
    Nat → List Axiom → Option MaterializeResult
  | 0, _ => none
  | n + 1, act =>
    if !(o ++ act).realFree then none else
    match Observability.timed "certify.base"
        (fun _ => proposeAndVerifyModelForCEGAR ((o ++ act) ++ []) N (rules.map rollupLocalDataVars))
        (fun r => [("act", .nat act.length), ("result", .str (match r with
          | .verifiedModel _ => "model" | .violated _ => "violated" | .refuted => "refuted"
          | .unknown => "unknown"))]) with
    | .violated axs => certLoop o decls rules opts w strategy N n (act ++ axs)
    | .verifiedModel m0 =>
      match Observability.timed "certify.pipeline"
          (fun _ => materializeRuleFreePipeline (o ++ act) decls opts w strategy)
          (fun r => [("answered", .bool r.isSome)]) with
      | none => none
      | some res =>
        if !res.consistent then none else
        let out := res.inferredAxioms ++ actFacts o act
        match certifyRound o decls rules opts N (rules.map rollupLocalDataVars) (o ++ act) out m0 with
        | .violated axs => certLoop o decls rules opts w strategy N n (act ++ axs)
        | .failed => none
        | .ok extra =>
          some { consistent := true, assertedAxioms := o, inferredAxioms := out ++ extra,
                 materializedOntology := o ++ (out ++ extra), assertionsComplete := false }
    | _ => none

/-- **Certified CEGAR materialization** of `o` with DL-safe rules, for any concrete grounding;
    `none` (the caller's earlier route answers) when the rules are not real-safe, a probe is
    undecided, or the rounds run out. -/
def materializeCertified (o : Ontology) (decls : List EntityDecl) (rules : List SWRLRule)
    (opts : MaterializeOptions) (w : Nat := 8) (strategy : Strategy := {}) :
    Option MaterializeResult :=
  let N := SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls)
  if rules.isEmpty || !rulesRealSafeBuiltins (rules.map rollupLocalDataVars) then none
  else certLoop o decls rules opts w strategy N certRounds []

section
variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

theorem actOK_append {lazy : List SWRLRule} {a b : List Axiom} (ha : ActOK N lazy a)
    (hb : ActOK N lazy b) : ActOK N lazy (a ++ b) := fun j hr ax hax =>
  (List.mem_append.mp hax).elim (ha j hr ax) (hb j hr ax)

/-- What `o ++ act` entails, `o` with the rules entails. -/
theorem entailsR_of_cur {act q : Ontology}
    (hact : ActOK N (rules.map rollupLocalDataVars) act) (h : Entails realDatatypeMap (o ++ act) q) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o rules q := by
  rintro i ⟨assign, hs, hr⟩
  have hl : ∀ r ∈ rules.map rollupLocalDataVars,
      satisfiesDLSafeRule realBuiltinSem N (i.withAnonymous assign) r := by
    intro r hr0
    obtain ⟨r0, hm0, rfl⟩ := List.mem_map.mp hr0
    exact (rollupLocalDataVars_real_holds_iff N _ r0).mpr (hr r0 hm0)
  have ha := hact _ hl
  exact h i ⟨assign, fun ax hax => (List.mem_append.mp hax).elim (hs ax) (ha ax)⟩

theorem entailsR_of_act {act : Ontology} (hact : ActOK N (rules.map rollupLocalDataVars) act)
    {ax : Axiom} (hax : ax ∈ act) : EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax] :=
  entailsR_of_cur hact fun _ ⟨assign, hs⟩ =>
    ⟨assign, fun a ha => by
      rw [List.mem_singleton.mp ha]; exact hs ax (List.mem_append_right _ hax)⟩

theorem satR_of_good {act : Ontology} {m : SROIQD.SROIQDModel}
    (hg : GoodModel N (o ++ act) (rules.map rollupLocalDataVars) m)
    (hrf : (o ++ act).realFree = true)
    (hsafe : rulesRealSafeBuiltins (rules.map rollupLocalDataVars) = true) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  obtain ⟨defs, hlit, hbi, hs, hr⟩ := hg
  let j := Normalize.withExpandedDefs m.toInterpretation defs hlit hbi
  have hD : SatisfiableWithRules datatypeMap stdBuiltinSem N (o ++ act)
      (rules.map rollupLocalDataVars) :=
    ⟨j, fun d l => j.individuals (.anonymous d l),
      by rw [Interpretation.withAnonymous_self']; exact hs,
      by rw [Interpretation.withAnonymous_self']; exact hr⟩
  obtain ⟨i, assign, hs', hr'⟩ := (satisfiableWithRules_real_iff_builtins N hrf hsafe).mp hD
  exact ⟨i, assign, fun ax hax => hs' ax (List.mem_append_left _ hax), fun r hr0 =>
    (rollupLocalDataVars_real_holds_iff N _ r).mp (hr' _ (List.mem_map_of_mem hr0))⟩

/-- What a certified answer guarantees. -/
def CertifiedSpec (N : List IRI) (opts : MaterializeOptions) (o : Ontology)
    (decls : List EntityDecl) (rules : List SWRLRule) (res : MaterializeResult) : Prop :=
  res.consistent = true ∧
  SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ∧
  (∀ ax ∈ res.inferredAxioms, EntailsWithRules realDatatypeMap realBuiltinSem N o rules [ax]) ∧
  SWRLCoreComplete N opts o decls rules res.inferredAxioms

theorem certLoop_spec {decls : List EntityDecl} {opts : MaterializeOptions} {w : Nat}
    {strategy : Strategy} {res : MaterializeResult}
    (hsafe : rulesRealSafeBuiltins (rules.map rollupLocalDataVars) = true) :
    ∀ n act, ActOK N (rules.map rollupLocalDataVars) act →
      certLoop o decls rules opts w strategy N n act = some res →
      CertifiedSpec N opts o decls rules res
  | 0, _, _, h => by simp [certLoop] at h
  | n + 1, act, hact, h => by
    unfold certLoop at h
    dsimp only [Observability.timed] at h
    split at h
    · cases h
    rename_i hrf
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hrf
    split at h
    · rename_i axs hv
      exact certLoop_spec hsafe n _ (actOK_append hact fun j hr => probe_violated hv j hr) h
    · rename_i m0 hm0
      have hg := probe_good hm0
      split at h
      · cases h
      rename_i res0 hres0
      split at h
      · cases h
      rename_i hcons
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hcons
      have hpipe := (materializeRuleFreePipeline_sound_complete hres0).2 hcons
      have hround := certifyRound_spec (decls := decls) (opts := opts)
        (out := res0.inferredAxioms ++ actFacts o act) hrf hsafe hg
      try dsimp only at h
      split at h
      · rename_i axs hv
        exact certLoop_spec hsafe n _ (actOK_append hact (hround.1 axs hv)) h
      · cases h
      · rename_i extra hok
        cases h
        obtain ⟨hextS, hcomp⟩ := hround.2 extra hok
        refine ⟨rfl, satR_of_good hg hrf hsafe, fun ax hax => ?_, hcomp⟩
        rcases List.mem_append.mp hax with hax | hax
        · rcases List.mem_append.mp hax with hax | hax
          · exact entailsR_of_cur hact (hpipe.2.1 ax hax)
          · exact entailsR_of_act hact (List.mem_filter.mp hax).1
        · exact hextS ax hax
    · cases h

/-- **Certified materialization is sound and complete**, for any concrete grounding: the
    consistency verdict, every written axiom entailed by `o` with the rules, and every entailed
    sub-class, type, same-individual, sub-object- and sub-data-property axiom following from the
    hierarchy facts of `o` and the output (`SWRLCoreComplete`). -/
theorem materializeCertified_sound_complete {decls : List EntityDecl}
    {opts : MaterializeOptions} {w : Nat} {strategy : Strategy} {res : MaterializeResult}
    (h : materializeCertified o decls rules opts w strategy = some res) :
    CertifiedSpec (SWRL.collectNamedIndividuals o rules (SWRL.declaredInds decls))
      opts o decls rules res := by
  unfold materializeCertified at h
  split at h
  · cases h
  rename_i hg
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
  exact certLoop_spec hg.2 _ [] (fun _ _ _ h => by cases h) h

end

end Sabrina.OWL2.MaterializeCertify
