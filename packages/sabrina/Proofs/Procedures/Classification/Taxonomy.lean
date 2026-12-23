import Sabrina.Procedures.Classification.Taxonomy
import Proofs.Calculi.Saturation.CompactTaxonomy

/-! Proofs about `Sabrina.Procedures.Classification.Taxonomy`. -/

namespace Sabrina.OWL2.Classification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.ParallelEL

/-! ### 3. Correctness -/

private theorem contains_iriSet {xs : List IRI} {x : IRI} :
    (iriSet xs).contains x = true ↔ x ∈ xs := by
  have key : ∀ (xs : List IRI) (s : Std.HashSet IRI),
      (xs.foldl (fun s x => s.insert x) s).contains x = true ↔ s.contains x = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro s
      rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
        List.mem_cons, eq_comm (a := y)]
      constructor
      · rintro ((h | h) | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
  simpa [iriSet] using key xs {}

theorem ClassHierarchy.mem_satSubsumptions {h : ClassHierarchy} {a b : IRI} :
    (a, b) ∈ h.satSubsumptions ↔ (a, b) ∈ h.subsumptions ∧ a ∉ h.unsatisfiable := by
  have hu : ∀ x, ((!(iriSet h.unsatisfiable).contains x) = true ↔ x ∉ h.unsatisfiable) := fun x => by
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, contains_iriSet]
  unfold ClassHierarchy.satSubsumptions
  dsimp only
  rw [List.mem_filter, hu]
  split
  · rename_i hb
    rw [ClassHierarchy.mem_subsumptions]
    exact ⟨fun ⟨h1, h2⟩ => ⟨.inl h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.resolve_right fun hm =>
      h2 (contains_iriSet.mp (List.all_eq_true.mp hb a hm.1)), h2⟩⟩
  · rfl

private theorem contains_natSet {xs : Array Nat} {x : Nat} :
    (natSet xs).contains x = true ↔ x ∈ xs.toList := by
  have key : ∀ (xs : List Nat) (s : Std.HashSet Nat),
      (xs.foldl (fun s x => s.insert x) s).contains x = true ↔ s.contains x = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
      intro s
      rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
        List.mem_cons, eq_comm (a := y)]
      constructor
      · rintro ((h | h) | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
  unfold natSet
  rw [← Array.foldl_toList, key]
  simp

private theorem contains_selfClasses {subs : List (IRI × IRI)} {c : IRI} :
    (selfClasses subs).contains c = true ↔ (c, c) ∈ subs := by
  have key : ∀ (xs : List (IRI × IRI)) (s : Std.HashSet IRI),
      (xs.foldl (fun s p => if p.1 == p.2 then s.insert p.1 else s) s).contains c = true ↔
        s.contains c = true ∨ (c, c) ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨x, y⟩ := p
      intro s
      rw [List.foldl_cons, ih, List.mem_cons, Prod.mk.injEq]
      by_cases hxy : x = y
      · subst hxy
        simp only [BEq.rfl, ↓reduceIte, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
          and_self, eq_comm (a := x)]
        constructor
        · rintro ((h | h) | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]
      · simp only [beq_eq_false_iff_ne.mpr hxy, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (h | h) <;> simp [h]
        · rintro (h | ⟨rfl, rfl⟩ | h)
          · exact .inl h
          · exact absurd rfl hxy
          · exact .inr h
  simpa [selfClasses] using key subs {}

private theorem hashSet_nodup {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (s : Std.HashSet α) : s.toList.Nodup :=
  s.distinct_toList.imp fun h he => by simp [he] at h

private theorem contains_ownClasses {h : ClassHierarchy} {c : IRI} :
    (ownClasses h).contains c = true ↔ (c, c) ∈ h.subsumptions := by
  have key : ∀ (xs : List IRI) (s : Std.HashSet IRI),
      (xs.foldl (fun s c => if (iriSet h.classes).contains c then s.insert c else s) s).contains c = true ↔
        s.contains c = true ∨ c ∈ xs ∧ c ∈ h.classes := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro s
      rw [List.foldl_cons, ih, List.mem_cons]
      split
      · rename_i hx
        have hx := contains_iriSet.mp hx
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ((rfl | h) | h)
          · exact .inr ⟨.inl rfl, hx⟩
          · exact .inl h
          · exact .inr ⟨.inr h.1, h.2⟩
        · rintro (h | ⟨rfl | h, h'⟩)
          · exact .inl (.inr h)
          · exact .inl (.inl rfl)
          · exact .inr ⟨h, h'⟩
      · rename_i hx
        refine or_congr_right ⟨fun h => ⟨.inr h.1, h.2⟩, fun ⟨h, h'⟩ => ⟨h.resolve_left ?_, h'⟩⟩
        rintro rfl
        exact hx (contains_iriSet.mpr h')
  unfold ownClasses
  dsimp only
  rw [key, contains_selfClasses, ClassHierarchy.mem_subsumptions]

private theorem answerClasses_spec (h : ClassHierarchy) :
    (∀ c, c ∈ answerClasses h ↔ (c, c) ∈ h.subsumptions) ∧ (answerClasses h).Nodup := by
  have hown : ∀ c, c ∈ (ownClasses h).toList ↔ (c, c) ∈ h.subsumptions := fun c => by
    rw [Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem, contains_ownClasses]
  unfold answerClasses
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    refine ⟨fun c => ⟨fun hm => contains_ownClasses.mp (hc.1 c hm), fun hm => ?_⟩,
      dedupIRIs_nodup _⟩
    exact contains_iriSet.mp (hc.2 c ((hown c).mpr hm))
  · exact ⟨hown, hashSet_nodup _⟩

private theorem indexOf_spec {S : Array IRI} (hS : S.toList.Nodup) (c : IRI) (i : Nat) :
    (indexOf S)[c]? = some i ↔ i < S.size ∧ S.getD i thing = c := by
  have key : ∀ (l : List Nat) (m : Std.HashMap IRI Nat),
      (∀ c i, m[c]? = some i → i < S.size ∧ S.getD i thing = c) → (∀ i ∈ l, i < S.size) →
      (∀ c i, (l.foldl (fun m i => m.insert (S.getD i thing) i) m)[c]? = some i →
        i < S.size ∧ S.getD i thing = c) ∧
      (∀ c, (m[c]?.isSome ∨ ∃ i ∈ l, S.getD i thing = c) →
        (l.foldl (fun m i => m.insert (S.getD i thing) i) m)[c]?.isSome) := by
    intro l
    induction l with
    | nil => intro m hm _; exact ⟨hm, fun c h => by simpa using h⟩
    | cons k l ih =>
      intro m hm hl
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (m.insert (S.getD k thing) k) (fun c i h => by
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i he
          cases h
          exact ⟨hl k (List.mem_cons_self ..), beq_iff_eq.mp he⟩
        · exact hm c i h) (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      refine ⟨h1, fun c h => h2 c ?_⟩
      rw [Std.HashMap.getElem?_insert]
      by_cases hk : S.getD k thing = c
      · simp [hk]
      · rcases h with h | ⟨i, hi, he⟩
        · left; rw [ite_eq_right fun he => hk (beq_iff_eq.mp he)]; exact h
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact absurd he hk
          · exact .inr ⟨i, hi, he⟩
  obtain ⟨h1, h2⟩ := key (List.range S.size) {} (by simp) (fun i hi => List.mem_range.mp hi)
  refine ⟨h1 c i, fun ⟨hi, he⟩ => ?_⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (h2 c (.inr ⟨i, List.mem_range.mpr hi, he⟩))
  obtain ⟨hjn, hje⟩ := h1 c j hj
  have : j = i := by
    refine (hS.getElem_inj (hi := by simpa using hjn) (hj := by simpa using hi)).mp ?_
    have := hje.trans he.symm
    simpa [Array.getD_eq_getD_getElem?, hjn, hi] using this
  rw [← this]; exact hj

private theorem rawRows_spec {idx : Std.HashMap IRI Nat} {n : Nat} {subs : List (IRI × IRI)}
    (hidx : ∀ (c : IRI) (i : Nat), idx[c]? = some i → i < n) (k j : Nat) :
    j ∈ ((rawRows idx n subs).getD k #[]).toList ↔
      ∃ a b, (a, b) ∈ subs ∧ idx[a]? = some k ∧ idx[b]? = some j := by
  have key : ∀ (subs : List (IRI × IRI)) (st : IRI × Option Nat × Array (Array Nat)),
      st.2.1 = idx[st.1]? → st.2.2.size = n →
      (j ∈ ((subs.foldl (rowStep idx) st).2.2.getD k #[]).toList ↔
        j ∈ (st.2.2.getD k #[]).toList ∨
          ∃ a b, (a, b) ∈ subs ∧ idx[a]? = some k ∧ idx[b]? = some j) := by
    intro subs
    induction subs with
    | nil => intro st _ _; simp
    | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      rintro ⟨cur, id, rows⟩ hid hsz
      dsimp only at hid hsz
      have hcur : (if cur == a then id else idx[a]?) = idx[a]? := by
        split
        · rename_i he; rw [hid, beq_iff_eq.mp he]
        · rfl
      rw [List.foldl_cons]
      have hstep : (rowStep idx (cur, id, rows) (a, b)).2.1 =
            idx[(rowStep idx (cur, id, rows) (a, b)).1]? ∧
          (rowStep idx (cur, id, rows) (a, b)).2.2.size = n ∧
          (j ∈ ((rowStep idx (cur, id, rows) (a, b)).2.2.getD k #[]).toList ↔
            j ∈ (rows.getD k #[]).toList ∨ (idx[a]? = some k ∧ idx[b]? = some j)) := by
        unfold rowStep
        dsimp only
        rw [hcur]
        cases ha : idx[a]? with
        | none => simp [ha, hsz]
        | some i =>
          have hi : i < rows.size := by rw [hsz]; exact hidx a i ha
          cases hb : idx[b]? with
          | none => simp [ha, hsz]
          | some j' =>
            refine ⟨ha.symm, by simp [hsz], ?_⟩
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Option.some.injEq]
            by_cases hik : i = k
            · subst hik
              simp [hi, eq_comm]
            · simp [hik]
      obtain ⟨h1, h2, h3⟩ := hstep
      rw [ih _ h1 h2, h3, or_assoc]
      refine or_congr_right ?_
      constructor
      · rintro (⟨ha, hb⟩ | ⟨a', b', hm, h⟩)
        · exact ⟨a, b, List.mem_cons_self .., ha, hb⟩
        · exact ⟨a', b', List.mem_cons_of_mem _ hm, h⟩
      · rintro ⟨a', b', hm, h⟩
        rcases List.mem_cons.mp hm with he | hm
        · cases he; exact .inl h
        · exact .inr ⟨a', b', hm, h⟩
  unfold rawRows
  rw [key subs _ rfl (by simp)]
  have : (Array.replicate n (#[] : Array Nat)).getD k #[] = #[] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  simp [this]

private theorem compactOf_spec {S : Array IRI} {subs : List (IRI × IRI)} {nw : Nat}
    {Sub : IRI → IRI → Prop} (hS : S.toList.Nodup)
    (hsub : ∀ a ∈ S.toList, ∀ b ∈ S.toList, ((a, b) ∈ subs ↔ Sub a b))
    (hrefl : ∀ a ∈ S.toList, Sub a a)
    (htrans : ∀ a b c, Sub a b → Sub b c → Sub a c) :
    TaxonomySpec S.size (fun _ => False) (fun i j => Sub (S.getD i thing) (S.getD j thing))
      (compactOf S subs nw) := by
  have hmem : ∀ i, i < S.size → S.getD i thing ∈ S.toList := fun i hi => by
    simp [Array.getD_eq_getD_getElem?, hi]
  let sets := mapRangePar S.size (fun i => natSet ((rawRows (indexOf S) S.size subs).getD i #[])) nw
  have hsets : ∀ i j, i < S.size → ((sets.getD i {}).contains j = true ↔
      j < S.size ∧ Sub (S.getD i thing) (S.getD j thing)) := by
    intro i j hi
    rw [mapRangePar_getD _ _ hi, contains_natSet,
      rawRows_spec (fun c i h => ((indexOf_spec hS c i).mp h).1)]
    constructor
    · rintro ⟨a, b, hm, ha, hb⟩
      obtain ⟨_, rfl⟩ := (indexOf_spec hS _ _).mp ha
      obtain ⟨hj, rfl⟩ := (indexOf_spec hS _ _).mp hb
      exact ⟨hj, (hsub _ (hmem i hi) _ (hmem j hj)).mp hm⟩
    · rintro ⟨hj, h⟩
      exact ⟨_, _, (hsub _ (hmem i hi) _ (hmem j hj)).mpr h, (indexOf_spec hS _ _).mpr ⟨hi, rfl⟩,
        (indexOf_spec hS _ _).mpr ⟨hj, rfl⟩⟩
  have harr : ∀ i, (sets.getD i {}).toArray.toList = (sets.getD i {}).toList :=
    fun i => Std.HashSet.toList_toArray
  refine taxonomyOf_spec (fun i _ => by simp) (fun i hi _ j => ?_) (fun i _ _ => ?_)
    (fun i j hi hj _ => ?_) (fun i hi => hrefl _ (hmem i hi)) (fun i j k _ _ _ => htrans _ _ _)
    (fun _ _ _ _ _ _ h => h)
  · change j ∈ (sets.getD i {}).toArray.toList ↔ _
    rw [harr, Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem, hsets i j hi]
  · change (sets.getD i {}).toArray.toList.Nodup
    rw [harr]; exact hashSet_nodup _
  · change (sets.getD i {}).contains j = true ↔ _
    rw [hsets i j hi]; exact and_iff_right hj

/-- **Everything a classification prints is exact**, given that its consistency verdict, its
    unsatisfiable classes and its subsumption pairs are, and that `Sub` is a preorder under which
    the unsatisfiable classes are below everything and closed downwards. -/
theorem answer_correct {Sat : Prop} {NC : List IRI} {Bot : IRI → Prop} {Sub : IRI → IRI → Prop}
    {h : ClassHierarchy} {nw : Nat}
    (hinc : h.consistent = false → ¬ Sat)
    (hcon : h.consistent = true → Sat ∧ (∀ c, c ∈ h.unsatisfiable ↔ c ∈ NC ∧ Bot c) ∧
      (∀ a b, (a, b) ∈ h.subsumptions ↔ a ∈ NC ∧ b ∈ NC ∧ Sub a b))
    (hrefl : ∀ a, Sub a a) (htrans : ∀ a b c, Sub a b → Sub b c → Sub a c)
    (hdown : ∀ a b, Sub a b → Bot b → Bot a) :
    AnswerCorrect Sat NC Bot Sub (h.answer (fun _ => NC) nw) := by
  unfold ClassHierarchy.answer
  split
  · rename_i hc
    obtain ⟨hsat, hun, hsub⟩ := hcon hc
    refine ⟨(fun h => by cases h), fun _ => ⟨hsat, ?_⟩⟩
    dsimp only
    obtain ⟨hcls, hclsNd⟩ := answerClasses_spec h
    have hcls : ∀ c, c ∈ answerClasses h ↔ c ∈ NC := fun c => by
      rw [hcls, hsub]; exact ⟨fun h => h.1, fun h => ⟨h, h, hrefl c⟩⟩
    have hunC : ∀ c, (iriSet h.unsatisfiable).contains c = true ↔ c ∈ NC ∧ Bot c := fun c => by
      rw [contains_iriSet, hun]
    generalize hSdef : ((answerClasses h).filter fun c =>
      !(iriSet h.unsatisfiable).contains c).toArray = S
    have hSmem : ∀ c, c ∈ S.toList ↔ c ∈ NC ∧ ¬ Bot c := fun c => by
      rw [← hSdef, List.toList_toArray, List.mem_filter, hcls, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, hunC]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h1, h⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.2⟩⟩
    have hSnd : S.toList.Nodup := by
      rw [← hSdef, List.toList_toArray]; exact hclsNd.filter _
    have hget : ∀ i, i < S.size → S.getD i thing ∈ S.toList := fun i hi => by
      simp [Array.getD_eq_getD_getElem?, hi]
    have hidx : ∀ c, c ∈ NC → ¬ Bot c → ∃ i, i < S.size ∧ S.getD i thing = c := fun c hc hb => by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ((hSmem c).mpr ⟨hc, hb⟩)
      have hi' : i < S.size := by simpa using hi
      exact ⟨i, hi', by simpa [Array.getD_eq_getD_getElem?, hi'] using he⟩
    have hinj : ∀ i j, i < S.size → j < S.size → S.getD i thing = S.getD j thing → i = j := by
      intro i j hi hj he
      refine (hSnd.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp ?_
      simpa [Array.getD_eq_getD_getElem?, hi, hj] using he
    generalize hsubs : (if h.bots.all (iriSet h.unsatisfiable).contains then h.pairs
      else h.subsumptions) = subs
    have hsubs : ∀ a ∈ S.toList, ∀ b, ((a, b) ∈ subs ↔ (a, b) ∈ h.subsumptions) := fun a ha b => by
      rw [← hsubs]
      split
      · rename_i hb
        rw [ClassHierarchy.mem_subsumptions]
        exact ⟨.inl, fun hm => hm.resolve_right fun hm =>
          ((hSmem a).mp ha).2 ((hunC a).mp (List.all_eq_true.mp hb a hm.1)).2⟩
      · rfl
    have hspec := compactOf_spec (nw := nw) (subs := subs) (Sub := Sub) hSnd
      (fun a ha b hb => by
        rw [hsubs a ha, hsub]; exact ⟨fun h => h.2.2, fun h => ⟨((hSmem a).mp ha).1, ((hSmem b).mp hb).1, h⟩⟩)
      (fun a _ => hrefl a) htrans
    generalize compactOf S subs nw = ch at hspec ⊢
    have names_mem : ∀ (row : Array Nat) c,
        c ∈ row.toList.map (S.getD · thing) ↔ ∃ i ∈ row.toList, S.getD i thing = c := fun row c =>
      List.mem_map
    have names_nodup : ∀ row : Array Nat, row.toList.Nodup → (∀ i ∈ row.toList, i < S.size) →
        (row.toList.map (S.getD · thing)).Nodup := fun row hnd hlt => by
      rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun ha hb hne he => hne (hinj _ _ (hlt _ ha) (hlt _ hb) he)) hnd
    -- Direct superclasses of a satisfiable class, by index and by name.
    have hdir : ∀ i, i < S.size → ∀ p, DirectSuper NC Sub (S.getD i thing) p ↔
        ∃ j, DirectSup S.size (fun i j => Sub (S.getD i thing) (S.getD j thing)) i j ∧
          S.getD j thing = p := by
      intro i hi p
      have hbi := ((hSmem _).mp (hget i hi)).2
      constructor
      · rintro ⟨hp, h1, h2, h3⟩
        obtain ⟨j, hj, rfl⟩ := hidx p hp fun hb => hbi (hdown _ _ h1 hb)
        refine ⟨j, ⟨hj, h1, h2, ?_⟩, rfl⟩
        rintro ⟨m, hm, h⟩
        exact h3 ⟨_, ((hSmem _).mp (hget m hm)).1, h⟩
      · rintro ⟨j, ⟨hj, h1, h2, h3⟩, rfl⟩
        refine ⟨((hSmem _).mp (hget j hj)).1, h1, h2, ?_⟩
        rintro ⟨m, hm, h4, h⟩
        obtain ⟨k, hk, rfl⟩ := hidx m hm fun hb => hbi (hdown _ _ h4 hb)
        exact h3 ⟨k, hk, h4, h⟩
    have hkeys : ∀ f : Nat → List IRI,
        ((List.range S.size).map fun i => (S.getD i thing, f i)).map Prod.fst = S.toList := by
      intro f
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hi : i < S.size := by simpa using h2
        simp [Array.getD_eq_getD_getElem?, hi]
    have hunA : ∀ c, c ∈ (answerClasses h).filter (fun c => (iriSet h.unsatisfiable).contains c) ↔
        c ∈ NC ∧ Bot c := fun c => by
      simp only [List.mem_filter, hcls, hunC]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hsubA : ∀ un eqs dps c d, (c, d) ∈ ClassHierarchy.subsumptions
        { consistent := true, classes := answerClasses h, unsatisfiable := un
          pairs := if answerClasses h == h.classes then h.pairs else h.subsumptions
          bots := if answerClasses h == h.classes then h.bots else []
          equivalences := eqs, directParents := dps } ↔ c ∈ NC ∧ d ∈ NC ∧ Sub c d := by
      intro un eqs dps c d
      rw [← hsub, ClassHierarchy.mem_subsumptions]
      dsimp only
      split
      · rename_i he
        rw [beq_iff_eq.mp he, ClassHierarchy.mem_subsumptions]
      · simp
    refine
      { classes := hcls
        classesNodup := hclsNd
        unsat := hunA
        unsatNodup := hclsNd.filter _
        sub := hsubA _ _ _
        satSub := fun c d => by
          rw [ClassHierarchy.mem_satSubsumptions, hsubA, hunA]
          exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, fun hb => h4 ⟨h1, hb⟩, h2, h3⟩,
            fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, fun hb => h2 hb.2⟩⟩
        count := ?_
        parentKeys := fun c => ?_
        parentKeysNodup := ?_
        parent := fun c ps hm => ?_
        group := fun g hg => ?_
        covered := fun c hc hb => ?_
        disjoint := ?_ }
    · obtain ⟨pairs, hnd, hm, hlen⟩ := hspec.subsumptionCount_eq
      refine ⟨pairs.map fun p => (S.getD p.1 thing, S.getD p.2 thing), ?_, fun c d => ?_, ?_⟩
      · rw [List.Nodup, List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {p q} hp hq hne he => hne ?_) hnd
        obtain ⟨p1, p2⟩ := p
        obtain ⟨q1, q2⟩ := q
        obtain ⟨h1, -, h2, -⟩ := (hm _ _).mp hp
        obtain ⟨h3, -, h4, -⟩ := (hm _ _).mp hq
        obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [hinj _ _ h1 h3 e1, hinj _ _ h2 h4 e2]
      · rw [List.mem_map]
        constructor
        · rintro ⟨⟨i, j⟩, hp, he⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          obtain ⟨hi, -, hj, hs⟩ := (hm _ _).mp hp
          have := (hSmem _).mp (hget i hi)
          exact ⟨this.1, this.2, ((hSmem _).mp (hget j hj)).1, hs⟩
        · rintro ⟨hc, hb, hd, hs⟩
          obtain ⟨i, hi, rfl⟩ := hidx c hc hb
          obtain ⟨j, hj, rfl⟩ := hidx d hd fun h => hb (hdown _ _ hs h)
          exact ⟨(i, j), (hm _ _).mpr ⟨hi, fun h => h, hj, hs⟩, rfl⟩
      · rw [List.length_map]; exact hlen
    · dsimp only; rw [hkeys]; exact hSmem c
    · dsimp only; rw [hkeys]; exact hSnd
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
      have hi := List.mem_range.mp hi
      obtain ⟨hci, hpsi⟩ := Prod.mk.inj he
      have hci : S.getD i thing = c := hci
      subst hpsi
      have hd := hdir i hi
      rw [hci] at hd
      have hrow := hspec.parent i hi
      have hps : ∀ p, p ∈ ((ch.directParents.getD i #[]).toList.map (S.getD · thing)) ↔
          DirectSuper NC Sub c p := fun p => by
        rw [names_mem, hd]
        exact ⟨fun ⟨j, hj, he⟩ => ⟨j, ((hrow j).mp hj).2, he⟩,
          fun ⟨j, hj, he⟩ => ⟨j, (hrow j).mpr ⟨fun h => h, hj⟩, he⟩⟩
      split
      · rename_i hemp
        rw [List.isEmpty_iff] at hemp
        refine ⟨by simp, .inr ⟨?_, rfl⟩⟩
        rintro ⟨p, hp⟩
        have := (hps p).mpr hp
        rw [hemp] at this; cases this
      · rename_i hne
        refine ⟨names_nodup _ (hspec.parentNodup i) fun j hj => ((hrow j).mp hj).2.1,
          .inl ⟨?_, hps⟩⟩
        rw [List.isEmpty_iff] at hne
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨p, (hps p).mp hp⟩
    · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hi, -, hj⟩ := hspec.group row hrow
      have hbi := (hSmem _).mp (hget i hi)
      refine ⟨names_nodup _ (hspec.groupNodup row hrow) fun j h => ((hj j).mp h).1,
        _, hbi.1, hbi.2, fun d => ?_⟩
      rw [names_mem]
      constructor
      · rintro ⟨j, hm, rfl⟩
        obtain ⟨hjn, h1, h2⟩ := (hj j).mp hm
        exact ⟨((hSmem _).mp (hget j hjn)).1, h1, h2⟩
      · rintro ⟨hd, h1, h2⟩
        obtain ⟨j, hjn, rfl⟩ := hidx d hd fun hb => hbi.2 (hdown _ _ h1 hb)
        exact ⟨j, (hj j).mpr ⟨hjn, h1, h2⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := hidx c hc hb
      obtain ⟨g, hg, hm⟩ := hspec.covered i hi fun h => h
      exact ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, (names_mem _ _).mpr ⟨i, hm, rfl⟩⟩
    · dsimp only
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {g g'} hg hg' hd c hc hc' => ?_) hspec.disjoint
      obtain ⟨i, hi, he⟩ := (names_mem _ _).mp hc
      obtain ⟨j, hj, he'⟩ := (names_mem _ _).mp hc'
      obtain ⟨_, _, _, h1⟩ := hspec.group g hg
      obtain ⟨_, _, _, h2⟩ := hspec.group g' hg'
      have : i = j := hinj _ _ ((h1 i).mp hi).1 ((h2 j).mp hj).1 (he.trans he'.symm)
      exact hd i hi (this ▸ hj)
  · rename_i hc
    refine ⟨fun _ => ⟨hinc (Bool.eq_false_iff.mpr hc), fun c => mem_dedupIRIs_iff,
      dedupIRIs_nodup _, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩

/-- The answer printed for a hierarchy that is exact for `o`. -/
theorem HierarchyCorrect.answer {dm : DatatypeMap} {o : Ontology} {NC : List IRI}
    {h : ClassHierarchy} {nw : Nat} (hc : HierarchyCorrect dm o NC h) :
    AnswerCorrect (Satisfiable dm o) NC
      (fun c => Entails dm o [.subClassOf (.named c) (.named nothing)])
      (fun a b => Entails dm o [.subClassOf (.named a) (.named b)]) (h.answer (fun _ => NC) nw) :=
  answer_correct hc.1 hc.2 entails_sub_refl (fun _ _ _ => entails_sub_trans)
    (fun _ _ => entails_sub_trans)

end Sabrina.OWL2.Classification
