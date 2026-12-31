import Sabrina.Services.Rules.SWRLReduction.RuleClassifySound
import Proofs.Semantics.Rules.RealTransfer
import Proofs.Semantics.Rules.SideBySide
import Proofs.Services.Rules.SWRLReduction.FastQuery
import Proofs.Services.Rules.SWRLReduction.RuledForm
import Proofs.Strategy.Pipeline.FastRuntimeSound

/-!
# Classification between two classifications is exact

Every answer of `classifyBetween` is exact for the ontology with the rules under the official
semantics (`classifyBetween_correct`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination.ExactQuery
open Sabrina.OWL2.Classification (ClassHierarchy HierarchyCorrect iriSet)

/-! ## 1. Sets and lists -/

private theorem foldl_set {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [LawfulHashable α]
    (xs : List α) : ∀ (s : Std.HashSet α) (a : α),
      (xs.foldl (fun s x => s.insert x) s).contains a = true ↔ s.contains a = true ∨ a ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro s a
    rw [List.foldl_cons, ih]
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h

private theorem iriSet_contains {xs : List IRI} {a : IRI} :
    (iriSet xs).contains a = true ↔ a ∈ xs := by
  unfold iriSet; rw [foldl_set]; simp

theorem mem_subsumptionsFrom {h : ClassHierarchy} {p : IRI → Bool} {x : IRI × IRI}
    (hx : x ∈ h.subsumptionsFrom p) : x ∈ h.subsumptions := by
  unfold Classification.ClassHierarchy.subsumptionsFrom at hx
  unfold Classification.ClassHierarchy.subsumptions
  split
  · rename_i hb; simpa [hb] using hx
  · rename_i b bs hb
    rw [hb] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, (List.mem_filter.mp ha).1, hx⟩)

theorem subsumptionsFrom_of_mem {h : ClassHierarchy} {p : IRI → Bool} {a b : IRI}
    (hp : p a = true) (hx : (a, b) ∈ h.subsumptions) : (a, b) ∈ h.subsumptionsFrom p := by
  unfold Classification.ClassHierarchy.subsumptions at hx
  unfold Classification.ClassHierarchy.subsumptionsFrom
  split at hx
  · exact List.mem_append_left _ hx
  · rename_i c cs hb
    rw [hb]
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hx
      cases heq
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a, List.mem_filter.mpr ⟨hd, hp⟩, List.mem_map.mpr ⟨b, he, rfl⟩⟩)

/-! ## 2. The pairs in question -/

theorem openPairs_sub {NC : List IRI} {low up : ClassHierarchy} {a b : IRI} (ha : a ∈ NC)
    (hs : a ∉ low.unsatisfiable) (hu : (a, b) ∈ up.subsumptions) (hl : (a, b) ∉ low.subsumptions) :
    ∃ g ∈ openPairs NC low up, g.1 = a ∧ b ∈ g.2 := by
  have hsat : (!(iriSet low.unsatisfiable).contains a) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, iriSet_contains]; exact hs
  unfold openPairs
  have hp : (a, b) ∈ (up.subsumptionsFrom fun c => !(iriSet low.unsatisfiable).contains c).filter
      fun p => !(iriSet low.unsatisfiable).contains p.1 &&
        !((low.subsumptionsFrom fun c => !(iriSet low.unsatisfiable).contains c).foldl
          (fun (s : Std.HashSet (IRI × IRI)) p => s.insert p) {}).contains p := by
    refine List.mem_filter.mpr ⟨subsumptionsFrom_of_mem (by exact hsat) hu, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨hsat, ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, foldl_set]
    rintro (h | h)
    · simp at h
    · exact hl (mem_subsumptionsFrom h)
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩, rfl, ?_⟩
  · rw [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨hsat, .inr (iriSet_contains.mpr (List.mem_map.mpr ⟨_, hp, rfl⟩))⟩
  · exact List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩

theorem openPairs_unsat {NC : List IRI} {low up : ClassHierarchy} {a : IRI} (ha : a ∈ NC)
    (hs : a ∉ low.unsatisfiable) (hu : a ∈ up.unsatisfiable) :
    ∃ g ∈ openPairs NC low up, g.1 = a := by
  have hsat : (!(iriSet low.unsatisfiable).contains a) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, iriSet_contains]; exact hs
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩, rfl⟩
  rw [Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨hsat, .inl (iriSet_contains.mpr hu)⟩

theorem clearableGaps_sub {NC : List IRI} {low : ClassHierarchy} {E : List IRI} {a b : IRI}
    (ha : a ∈ NC) (hb : b ∈ NC) (he : a ∈ E) (hs : a ∉ low.unsatisfiable)
    (hl : (a, b) ∉ low.subsumptions) :
    ∃ g ∈ clearableGaps NC low E, g.1 = a ∧ b ∈ g.2 := by
  have hsat : (!(iriSet low.unsatisfiable).contains a) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, iriSet_contains]; exact hs
  have haE : (iriSet E).contains a = true := iriSet_contains.mpr he
  unfold clearableGaps
  refine ⟨_, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨haE, hsat⟩⟩, rfl⟩,
    rfl, List.mem_filter.mpr ⟨hb, ?_⟩⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, foldl_set]
  rintro (h | h)
  · simp at h
  · exact hl (mem_subsumptionsFrom h)

theorem clearableGaps_unsat {NC : List IRI} {low : ClassHierarchy} {E : List IRI} {a : IRI}
    (ha : a ∈ NC) (he : a ∈ E) (hs : a ∉ low.unsatisfiable) :
    ∃ g ∈ clearableGaps NC low E, g.1 = a := by
  have hsat : (!(iriSet low.unsatisfiable).contains a) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, iriSet_contains]; exact hs
  have haE : (iriSet E).contains a = true := iriSet_contains.mpr he
  exact ⟨_, List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨haE, hsat⟩⟩, rfl⟩, rfl⟩

theorem topmost_covers (sups : Std.HashMap IRI (List IRI)) {bs : List IRI} {b : IRI} (hb : b ∈ bs) :
    b ∈ topmost sups bs ∨ ∃ c ∈ sups.getD b [], c ∈ topmost sups bs := by
  unfold topmost
  dsimp only
  split
  · rename_i h
    have := List.all_eq_true.mp h b hb
    rw [Bool.or_eq_true, iriSet_contains, List.any_eq_true] at this
    exact this.imp id fun ⟨c, hc, h⟩ => ⟨c, hc, iriSet_contains.mp h⟩
  · exact .inl hb

/-- The superclass lists hold subsumptions of the given pairs only. -/
theorem supsOf_sound (q : IRI → Bool) (ps : List (IRI × IRI)) :
    ∀ (m : Std.HashMap IRI (List IRI)) (b c : IRI),
      c ∈ (ps.foldl (fun m p => if q p.1 && q p.2 then
        m.alter p.1 fun l => some (p.2 :: l.getD []) else m) m).getD b [] →
      c ∈ m.getD b [] ∨ (b, c) ∈ ps := by
  induction ps with
  | nil => intro m b c h; exact .inl h
  | cons p ps ih =>
    intro m b c h
    rw [List.foldl_cons] at h
    rcases ih _ b c h with h1 | h1
    · split at h1
      · rw [Std.HashMap.getD_alter] at h1
        split at h1
        · rename_i hpb
          obtain rfl := eq_of_beq hpb
          simp only [Option.getD_some, List.mem_cons] at h1
          rcases h1 with rfl | h1
          · exact .inr List.mem_cons_self
          · rw [← Std.HashMap.getD_eq_getD_getElem?] at h1; exact .inl h1
        · exact .inl h1
      · exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)

/-- Every class of a gap is asked about, or `low` has it below one that is. -/
theorem askedGaps_covers {low : ClassHierarchy} {gaps : List (IRI × List IRI)}
    {g : IRI × List IRI} (hg : g ∈ gaps) : ∃ T, (g.1, T) ∈ askedGaps low gaps ∧
      ∀ b ∈ g.2, b ∈ T ∨ ∃ c ∈ T, (b, c) ∈ low.subsumptions := by
  refine ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, fun b hb => ?_⟩
  rcases topmost_covers _ hb with h | ⟨c, hc, h⟩
  · exact .inl h
  · refine .inr ⟨c, h, ?_⟩
    rcases supsOf_sound _ _ _ b c hc with h | h
    · simp at h
    · exact mem_subsumptionsFrom h

/-! ## 3. The witnesses -/

theorem unionOfClasses_holds {d : DatatypeMap} (i : Interpretation d) (x : i.Object) {c : IRI}
    (hx : i.classes c x) : ∀ (n : Nat) (cs : List IRI), c ∈ cs →
      classHolds i x (unionOfClasses n cs) := by
  intro n cs
  induction n, cs using unionOfClasses.induct with
  | case1 n => intro h; cases h
  | case2 n c' => intro h; rw [List.mem_singleton.mp h] at hx; unfold unionOfClasses; exact hx
  | case3 c' cs hne ih =>
    intro h
    rw [unionOfClasses.eq_3 _ _ hne]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (ih h)
  | case4 n cs h1 h2 ih1 ih2 =>
    intro h
    rw [unionOfClasses.eq_4 _ _ h1 h2]
    rw [← List.take_append_drop (cs.length / 2) cs] at h
    exact (List.mem_append.mp h).imp ih1 ih2

theorem unionOfClasses_noAnon : ∀ (n : Nat) (cs : List IRI),
    hasNoAnonIndsClassExpr (unionOfClasses n cs) = true := by
  intro n cs
  induction n, cs using unionOfClasses.induct with
  | case1 n => simp [unionOfClasses, hasNoAnonIndsClassExpr]
  | case2 n c' => simp [unionOfClasses, hasNoAnonIndsClassExpr]
  | case3 c' cs hne ih =>
    rw [unionOfClasses.eq_3 _ _ hne]; simp [hasNoAnonIndsClassExpr, ih]
  | case4 n cs h1 h2 ih1 ih2 =>
    rw [unionOfClasses.eq_4 _ _ h1 h2]; simp [hasNoAnonIndsClassExpr, ih1, ih2]

section Main

variable {N : List IRI} {o : Ontology} {rules : List SWRLRule}

/-- The check of the pairs in question, on the ontology with all its rules. -/
theorem decideDropped_sound {declInds : List IRI} {extra : List Axiom} {b : Bool}
    (h : fastDecide o (dropInertHeadObjPropRules (extra ++ o) rules) declInds N true extra =
      some b) :
    b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules :=
  (fastDecide_sound h).trans
    (dropInertHeadObjPropRules_sat_iff realBuiltinSem realBuiltinSem_extendObjProp).symm

theorem quickModel_sound (h : quickModel N o rules = true) :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold quickModel at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hx, h⟩ := h
  dsimp only at h
  split at h
  · cases h
  rename_i grounded hg
  split at h
  · cases h
  rename_i staticAxs lazyRules hs
  split at h
  · rename_i b w hc
    exact (fastCheck_chain hx hg hs).mpr ((cegarLoop_sound (fun _ h => by simp [realRulesOk, h]) 32 []
      (fun _ _ _ _ h => nomatch h) hc).mp h)
  · cases h

/-- `a` is satisfiable and below no class of `bs`. -/
def BelowNone (N : List IRI) (o : Ontology) (rules : List SWRLRule) (a : IRI) (bs : List IRI) :
    Prop :=
  ∀ b, b ∈ bs ∨ b = nothing → ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules
    [.subClassOf (.named a) (.named b)]

theorem belowNone_of_witness {x : IRI} {g : IRI × List IRI}
    (hw : SatisfiableWithRules realDatatypeMap realBuiltinSem N (besideWitness x g :: o) rules) :
    BelowNone N o rules g.1 g.2 := by
  have hn := not_entailsWithRules_of_witnessAssertion realBuiltinSem N o rules
    (qAx := .subClassOf (.named g.1) (unionOfClasses g.2.length g.2))
    (by simp [negateQueryAxiom, hasNoAnonIndsClassExpr, unionOfClasses_noAnon]) _ x hw
  intro b hb he
  refine hn fun i hm => ?_
  obtain ⟨as, hq⟩ := he i hm
  refine ⟨as, fun q hqm => ?_⟩
  rw [List.mem_singleton.mp hqm]
  intro y hy
  have hyb := hq _ (List.mem_singleton_self _) y hy
  rcases hb with hb | rfl
  · exact unionOfClasses_holds _ y hyb _ _ hb
  · exact absurd hyb ((i.withAnonymous as).nothingExt y)

/-- What no half of `gaps` has a class below, no gap has. -/
theorem halveGaps_sound {gaps l r : List (IRI × List IRI)} (h : halveGaps gaps = some (l, r))
    (hl : ∀ g ∈ l, BelowNone N o rules g.1 g.2) (hr : ∀ g ∈ r, BelowNone N o rules g.1 g.2) :
    ∀ g ∈ gaps, BelowNone N o rules g.1 g.2 := by
  intro g hg
  unfold halveGaps at h
  split at h
  · contradiction
  · rename_i a bs
    split at h
    · contradiction
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [List.mem_singleton.mp hg]
      have h₁ := hl _ (List.mem_singleton_self _)
      have h₂ := hr _ (List.mem_singleton_self _)
      intro b hb
      rcases hb with hb | hb
      · rw [← List.take_append_drop (bs.length / 2) bs] at hb
        exact (List.mem_append.mp hb).elim (fun h => h₁ b (.inl h)) fun h => h₂ b (.inl h)
      · exact h₁ b (.inr hb)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [← List.take_append_drop (gaps.length / 2) gaps] at hg
    exact (List.mem_append.mp hg).elim (hl g) (hr g)

theorem refuteGaps_sound {sat : Bool → List Axiom → Option Bool}
    (hsat : ∀ search extra, sat search extra = some true →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules) {x : IRI} :
    ∀ (n : Nat) (search : Bool) (gaps : List (IRI × List IRI)), refuteGaps sat x n search gaps = true →
      ∀ g ∈ gaps, BelowNone N o rules g.1 g.2 := by
  intro n
  induction n with
  | zero => intro _ gaps h; contradiction
  | succ n ih =>
    intro search gaps h
    rw [refuteGaps] at h
    split at h
    · contradiction
    · rename_i hsome
      intro g hg
      obtain ⟨i, assign, hs, hr⟩ := hsat _ _ hsome
      refine belowNone_of_witness (x := x) ⟨i, assign, fun ax hax => hs ax ?_, hr⟩
      rcases List.mem_cons.mp hax with rfl | hax
      · exact List.mem_append_left _ (List.mem_map_of_mem hg)
      · exact List.mem_append_right _ hax
    · split at h
      · contradiction
      · rename_i hh
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact halveGaps_sound hh (ih _ _ h₁) (ih _ _ h₂)

/-- A hierarchy exact for `L` is exact for `o` with `rules` when they agree on consistency and on
    the named subsumptions over `NC` (and unsatisfiability). -/
theorem hierarchyCorrectR_of_iffs {N : List IRI} {o L : Ontology} {rules : List SWRLRule}
    {NC : List IRI} {h : ClassHierarchy}
    (hs : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules ↔
      Satisfiable realDatatypeMap L)
    (he : ∀ a b, a ∈ NC → (b ∈ NC ∨ b = nothing) →
      (Entails realDatatypeMap L [.subClassOf (.named a) (.named b)] ↔
        EntailsWithRules realDatatypeMap realBuiltinSem N o rules
          [.subClassOf (.named a) (.named b)]))
    (hc : HierarchyCorrect realDatatypeMap L NC h) : HierarchyCorrectR N o rules NC h := by
  obtain ⟨hinc, hcons⟩ := hc
  refine ⟨fun hf hsat => hinc hf (hs.mp hsat), fun ht => ?_⟩
  obtain ⟨hsat, hunsat, hsub⟩ := hcons ht
  refine ⟨hs.mpr hsat, fun c => ?_, fun a b => ?_⟩
  · rw [hunsat c]
    constructor
    · rintro ⟨hc, he'⟩; exact ⟨hc, (he c nothing hc (.inr rfl)).mp he'⟩
    · rintro ⟨hc, he'⟩; exact ⟨hc, (he c nothing hc (.inr rfl)).mpr he'⟩
  · rw [hsub a b]
    constructor
    · rintro ⟨ha, hb, he'⟩; exact ⟨ha, hb, (he a b ha (.inl hb)).mp he'⟩
    · rintro ⟨ha, hb, he'⟩; exact ⟨ha, hb, (he a b ha (.inl hb)).mpr he'⟩

theorem subsumption_readsNoDatatype (a b : IRI) :
    (Axiom.subClassOf (.named a) (.named b)).readsNoDatatype := fun _ _ _ _ => Iff.rfl

/-- **A model of the known form is a model of the document** with one reading of its datatypes. -/
theorem knownForm_sat {o' : Ontology} {rules' : List SWRLRule}
    (h : knownForm o rules = some (o', rules'))
    (hs : SatisfiableWithRules realDatatypeMap realBuiltinSem N o' rules') :
    SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules := by
  unfold knownForm at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨i, assign, ho, hr⟩ := (unfoldRuled_sat_iff h).mpr hs
    exact ⟨i, assign, fun ax hax => ho ax (List.mem_append_right _ hax), hr⟩

/-- **The known form entails every named subsumption of the document.** -/
theorem knownForm_entails {o' : Ontology} {rules' : List SWRLRule}
    (h : knownForm o rules = some (o', rules')) {a b : IRI}
    (he : EntailsWithRules realDatatypeMap realBuiltinSem N o rules
      [.subClassOf (.named a) (.named b)]) :
    EntailsWithRules realDatatypeMap realBuiltinSem N o' rules'
      [.subClassOf (.named a) (.named b)] := by
  unfold knownForm at h
  dsimp only at h
  split at h
  · cases h
  · exact ent_unfoldRuled h (subsumption_readsNoDatatype a b) fun i ⟨assign, ho, hr⟩ =>
      he i ⟨assign, fun ax hax => ho ax (List.mem_append_right _ hax), hr⟩

/-- **Every answer of `classifyBetween` is exact under the official semantics**, for `o` with its
    rules, or for the ontology `o₁` with `rules₁` that `o` stands for: `o` has no other models, up to
    what named subsumptions say, and its own inconsistency is no answer. -/
theorem classifyBetween_correct_for {decls : List FunctionalSyntax.EntityDecl}
    {w : Nat} {pp : Bool} {strategy : Strategy} {cons : Unit → Option Bool}
    {sat : Bool → List Axiom → Option Bool} {x? : Unit → Option IRI} {NC : List IRI} {h : ClassHierarchy}
    {o₀? : Option Ontology} {o₁ : Ontology} {rules₁ : List SWRLRule}
    (h₁ : o₀?.getD o = o₁) (hsame : o₀? = none → rules₁ = rules)
    (hstr : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N o₁ rules₁)
    (hent : ∀ a b, EntailsWithRules realDatatypeMap realBuiltinSem N o₁ rules₁
        [.subClassOf (.named a) (.named b)] →
      EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)])
    (hdec : ∀ b, cons () = some b →
      (b = true → SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules) ∧
      (b = false → o₀? = none → ¬ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules))
    (hsat : ∀ search extra, sat search extra = some true →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules)
    (hcl : classifyBetween o decls rules w pp strategy cons sat x? NC o₀? = some h) :
    HierarchyCorrectR N o₁ rules₁ NC h := by
  unfold classifyBetween at hcl
  split at hcl
  · cases hcl
  rename_i happ
  simp only [Bool.not_eq_true', Bool.not_eq_false, besideApplies, Bool.and_eq_true] at happ
  simp only [Observability.timed_eq] at hcl
  -- What the rules entail, `beside o` entails.
  have hbes : SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules →
      ∀ a b, EntailsWithRules realDatatypeMap realBuiltinSem N o rules
        [.subClassOf (.named a) (.named b)] →
      Entails realDatatypeMap (beside o) [.subClassOf (.named a) (.named b)] := fun hcons a b he =>
    beside_of_entailsWithRules (kT := knownDatatype) (kL := knownLiteral)
      (fun t ht => (Bool.or_eq_true _ _ ▸ ht : _ ∨ _).imp id eq_of_beq)
      (fun l hl => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
        exact ⟨.inl v, by show (decodeLiteral l).map Sum.inl = _; rw [hv]; rfl⟩)
      happ.1 happ.2 hcons he
  have hup' : ∀ a b, Entails realDatatypeMap o₁ [.subClassOf (.named a) (.named b)] →
      EntailsWithRules realDatatypeMap realBuiltinSem N o₁ rules₁
        [.subClassOf (.named a) (.named b)] := fun a b he i ⟨as, hs, _⟩ => he i ⟨as, hs⟩
  have hrun : ∀ {L : Ontology} {h0 : ClassHierarchy},
      Classifiers.classifyOntologyFastRuntime L decls w none pp strategy (some NC) = some h0 →
      HierarchyCorrect realDatatypeMap L NC h0 := fun {L h0} hr => by
    have := Classifiers.classifyOntologyFastRuntime_correct (Classification.RealAgree.universal L) hr
    simpa using this
  split at hcl
  · cases hcl
  · rename_i hd
    split at hcl
    · cases hcl
    rename_i hno
    obtain rfl : o₀? = none := by simpa using hno
    obtain rfl := hsame rfl
    subst h₁
    obtain rfl := Option.some.inj hcl
    exact ⟨fun _ hs => (hdec _ hd).2 rfl rfl hs, fun ht => by cases ht⟩
  rename_i hd
  have hcons := (hdec _ hd).1 rfl
  replace hbes := hbes hcons
  split at hcl
  · -- `beside o` is a part of `o`, so its classification is the answer.
    rename_i hin
    rw [Bool.and_eq_true] at hin
    obtain ⟨hno, hin⟩ := hin
    obtain rfl : o₀? = none := by simpa using hno
    obtain rfl := hsame rfl
    subst h₁
    have hsub : ∀ i : Interpretation realDatatypeMap, models i o → models i (beside o) :=
        fun i ⟨as, hs⟩ => ⟨as, fun ax hax => by
      obtain ⟨ax', hax', hb⟩ := List.mem_filterMap.mp hax
      have := List.all_eq_true.mp hin ax' hax'
      rw [hb] at this
      exact hs ax (eq_of_beq this ▸ hax')⟩
    have hsat : Satisfiable realDatatypeMap (beside o) := by
      obtain ⟨i, as, hs, _⟩ := hcons
      exact ⟨i, hsub i ⟨as, hs⟩⟩
    exact hierarchyCorrectR_of_iffs ⟨fun _ => hsat, fun _ => hcons⟩ (fun a b _ _ =>
      ⟨fun he => hup' a b fun i hi => he i (hsub i hi), hbes a b⟩) (hrun hcl)
  split at hcl
  · -- `beside o` only clears classes in `E` to empty, so `low` alone plus gaps on `E` suffices.
    rename_i E hclr
    have ⟨hno, hbesClr⟩ : o₀? = none ∧ besideClearable? o = some E := by
      cases h₀ : o₀? with
      | none => simp [h₀] at hclr; exact ⟨rfl, hclr⟩
      | some _ => simp [h₀] at hclr
    subst hno
    obtain rfl := hsame rfl
    subst h₁
    split at hcl
    · cases hcl
    rename_i low hlow
    have hL := hrun hlow
    split at hcl
    · cases hcl
    rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    split at hcl
    · rename_i hgaps
      obtain rfl := Option.some.inj hcl
      obtain ⟨-, hLu, hLs⟩ := hL.2 hc
      have hcon : ∀ g ∈ clearableGaps NC low E, ∀ b, b ∈ g.2 ∨ b = nothing →
          ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o rules₁
            [.subClassOf (.named g.1) (.named b)] := by
        intro g hg b hb he
        rw [Bool.or_eq_true] at hgaps
        rcases hgaps with hem | hr
        · rw [List.isEmpty_iff, askedGaps, List.map_eq_nil_iff] at hem
          rw [hem] at hg; cases hg
        · obtain ⟨x, -, hr⟩ := (Option.any_eq_true _ _).mp hr
          obtain ⟨T, hgT, hT⟩ := askedGaps_covers (low := low) hg
          have hn := refuteGaps_sound hsat _ _ _ hr _ hgT
          rcases hb with hb | rfl
          · rcases hT b hb with h | ⟨c, hc', hbc⟩
            · exact hn b (.inl h) he
            · refine hn c (.inl hc') fun i hm => ?_
              obtain ⟨as, h1⟩ := he i hm
              obtain ⟨as', h2⟩ := hup' b c ((hLs b c).mp hbc).2.2 i hm
              refine ⟨as, fun q hq => ?_⟩
              rw [List.mem_singleton.mp hq]
              exact fun y hy => h2 _ (List.mem_singleton_self _) y (h1 _ (List.mem_singleton_self _) y hy)
          · exact hn _ (.inr rfl) he
      refine ⟨fun hf => absurd (hc.symm.trans hf) (by simp), fun _ => ⟨hcons, fun c => ?_, fun a b => ?_⟩⟩
      · rw [hLu c]
        refine ⟨fun ⟨hcN, he⟩ => ⟨hcN, hup' _ _ he⟩, fun ⟨hcN, he⟩ => ?_⟩
        refine Classical.byContradiction fun hn => ?_
        have hnl : c ∉ low.unsatisfiable := fun h => hn ((hLu c).mp h)
        by_cases hcE : c ∈ E
        · obtain ⟨g, hg, rfl⟩ := clearableGaps_unsat hcN hcE hnl
          exact hcon g hg nothing (.inr rfl) he
        · exact hn ⟨hcN, entails_of_beside_clearable hbesClr hcE (hbes c nothing he)⟩
      · rw [hLs a b]
        refine ⟨fun ⟨haN, hbN, he⟩ => ⟨haN, hbN, hup' _ _ he⟩, fun ⟨haN, hbN, he⟩ => ?_⟩
        refine Classical.byContradiction fun hn => ?_
        have hnl : (a, b) ∉ low.subsumptions := fun h => hn ((hLs a b).mp h)
        by_cases haE : a ∈ E
        · have hsa : a ∉ low.unsatisfiable := by
            intro h
            refine hn ⟨haN, hbN, fun i hm => ?_⟩
            obtain ⟨as, hq⟩ := ((hLu a).mp h).2 i hm
            refine ⟨as, fun q hqm => ?_⟩
            rw [List.mem_singleton.mp hqm]
            exact fun x hx => absurd (hq _ (List.mem_singleton_self _) x hx)
              ((i.withAnonymous as).nothingExt x)
          obtain ⟨g, hg, rfl, hb⟩ := clearableGaps_sub haN hbN haE hsa hnl
          exact hcon g hg b (.inl hb) he
        · exact hn ⟨haN, hbN, entails_of_beside_clearable hbesClr haE (hbes a b he)⟩
    · cases hcl
  split at hcl
  rotate_left
  · cases hcl
  rename_i up low hpar
  rw [Classifiers.par2_eq] at hpar
  obtain ⟨hup, hlow⟩ := Prod.mk.inj hpar
  rw [h₁] at hlow
  have hU := hrun hup
  have hL := hrun hlow
  split at hcl
  · cases hcl
  rename_i hc
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
  obtain ⟨huc, hc⟩ := hc
  split at hcl
  · rename_i hgaps
    obtain rfl := Option.some.inj hcl
    obtain ⟨-, hLu, hLs⟩ := hL.2 hc
    obtain ⟨-, hUu, hUs⟩ := hU.2 huc
    -- No class in question is below a class it is in question with.
    have hcon : ∀ g ∈ openPairs NC low up, ∀ b, b ∈ g.2 ∨ b = nothing →
        ¬ EntailsWithRules realDatatypeMap realBuiltinSem N o₁ rules₁
          [.subClassOf (.named g.1) (.named b)] := by
      intro g hg b hb he
      replace he := hent _ _ he
      rw [Bool.or_eq_true] at hgaps
      rcases hgaps with hem | hr
      · rw [List.isEmpty_iff, askedGaps, List.map_eq_nil_iff] at hem
        rw [hem] at hg; cases hg
      · obtain ⟨x, -, hr⟩ := (Option.any_eq_true _ _).mp hr
        obtain ⟨T, hgT, hT⟩ := askedGaps_covers (low := low) hg
        have hn := refuteGaps_sound hsat _ _ _ hr _ hgT
        rcases hb with hb | rfl
        · rcases hT b hb with h | ⟨c, hc, hbc⟩
          · exact hn b (.inl h) he
          · refine hn c (.inl hc) fun i hm => ?_
            obtain ⟨as, h1⟩ := he i hm
            obtain ⟨as', h2⟩ := hent _ _ (hup' b c ((hLs b c).mp hbc).2.2) i hm
            refine ⟨as, fun q hq => ?_⟩
            rw [List.mem_singleton.mp hq]
            exact fun y hy => h2 _ (List.mem_singleton_self _) y (h1 _ (List.mem_singleton_self _) y hy)
        · exact hn _ (.inr rfl) he
    refine ⟨fun hf => absurd (hc.symm.trans hf) (by simp), fun _ => ⟨hstr hcons, fun c => ?_, fun a b => ?_⟩⟩
    · rw [hLu c]
      refine ⟨fun ⟨hcN, he⟩ => ⟨hcN, hup' _ _ he⟩, fun ⟨hcN, he⟩ => ?_⟩
      refine Classical.byContradiction fun hn => ?_
      have hnl : c ∉ low.unsatisfiable := fun h => hn ((hLu c).mp h)
      obtain ⟨g, hg, rfl⟩ := openPairs_unsat hcN hnl ((hUu c).mpr ⟨hcN, hbes _ _ (hent _ _ he)⟩)
      exact hcon g hg nothing (.inr rfl) he
    · rw [hLs a b]
      refine ⟨fun ⟨haN, hbN, he⟩ => ⟨haN, hbN, hup' _ _ he⟩, fun ⟨haN, hbN, he⟩ => ?_⟩
      refine Classical.byContradiction fun hn => ?_
      have hnl : (a, b) ∉ low.subsumptions := fun h => hn ((hLs a b).mp h)
      have hsa : a ∉ low.unsatisfiable := by
        intro h
        refine hn ⟨haN, hbN, fun i hm => ?_⟩
        obtain ⟨as, hq⟩ := ((hLu a).mp h).2 i hm
        refine ⟨as, fun q hqm => ?_⟩
        rw [List.mem_singleton.mp hqm]
        exact fun x hx => absurd (hq _ (List.mem_singleton_self _) x hx)
          ((i.withAnonymous as).nothingExt x)
      obtain ⟨g, hg, rfl, hb⟩ := openPairs_sub haN hsa ((hUs a b).mpr ⟨haN, hbN, hbes _ _ (hent _ _ he)⟩) hnl
      exact hcon g hg b (.inl hb) he
  · cases hcl

/-- **Every answer of `classifyBetween` is exact for the ontology with its rules** under the
    official semantics. -/
theorem classifyBetween_correct {decls : List FunctionalSyntax.EntityDecl}
    {w : Nat} {pp : Bool} {strategy : Strategy} {cons : Unit → Option Bool}
    {sat : Bool → List Axiom → Option Bool} {x? : Unit → Option IRI} {NC : List IRI} {h : ClassHierarchy}
    (hdec : ∀ b, cons () = some b →
      (b = true ↔ SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules))
    (hsat : ∀ search extra, sat search extra = some true →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o) rules)
    (hcl : classifyBetween o decls rules w pp strategy cons sat x? NC = some h) :
    HierarchyCorrectR N o rules NC h :=
  classifyBetween_correct_for rfl (fun _ => rfl) id (fun _ _ => id)
    (fun b hb => ⟨(hdec b hb).mp, fun hf _ hs => by simp [(hdec b hb).mpr hs] at hf⟩) hsat hcl

/-- **Every answer from the known form is exact for the document.** -/
theorem classifyBetween_correct_of_knownForm {decls : List FunctionalSyntax.EntityDecl}
    {w : Nat} {pp : Bool} {strategy : Strategy} {cons : Unit → Option Bool}
    {sat : Bool → List Axiom → Option Bool} {x? : Unit → Option IRI} {NC : List IRI} {h : ClassHierarchy}
    {o' : Ontology} {rules' : List SWRLRule} (hk : knownForm o rules = some (o', rules'))
    (hdec : cons () = some true → SatisfiableWithRules realDatatypeMap realBuiltinSem N o' rules')
    (hsat : ∀ search extra, sat search extra = some true →
      SatisfiableWithRules realDatatypeMap realBuiltinSem N (extra ++ o') rules')
    (hcl : classifyBetween o' decls rules' w pp strategy cons sat x? NC (some o) = some h) :
    HierarchyCorrectR N o rules NC h :=
  classifyBetween_correct_for rfl (fun h => by cases h) (knownForm_sat hk)
    (fun _ _ => knownForm_entails hk) (fun b hb => ⟨fun ht => hdec (ht ▸ hb), fun _ h => by cases h⟩)
    hsat hcl

end Main

end Sabrina.OWL2.SWRL
