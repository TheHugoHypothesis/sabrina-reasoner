import Sabrina.Kernel.Data.DataCertificates
import Proofs.Semantics.Data.DataRanges

/-! Proofs about `Sabrina.Kernel.Data.DataCertificates`. -/

namespace Sabrina.OWL2.DataCertificates

open Datatypes

private theorem dataHolds_interpretation_eq_base {edges : List Edge} {classFacts : List ClassFact}
    {o : Ontology} (prepared : CompiledOntology o) :
    ∀ (r : DataRange) (y : Option Value), hasDefinedDatatype prepared.defs r = false →
      (dataHolds (interpretation edges classFacts prepared) y r ↔
        dataHolds (baseInterpretation edges classFacts) y r)
  | .datatype t, y, hno => by
    have hnone : prepared.expandedDefs.lookup t = none := by
      rw [prepared.expanded_ok, lookup_map_snd]
      cases h : prepared.defs.lookup t with
      | none => rfl
      | some _ => simp [hasDefinedDatatype, h] at hno
    simp [dataHolds, interpretation, baseInterpretation, hnone]
  | .complement r, y, hno =>
    not_congr (dataHolds_interpretation_eq_base prepared r y hno)
  | .intersection a b, y, hno => by
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at hno
    exact and_congr (dataHolds_interpretation_eq_base prepared a y hno.1)
      (dataHolds_interpretation_eq_base prepared b y hno.2)
  | .union a b, y, hno => by
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at hno
    exact or_congr (dataHolds_interpretation_eq_base prepared a y hno.1)
      (dataHolds_interpretation_eq_base prepared b y hno.2)
  | .oneOf _, _, _ => Iff.rfl
  | .restriction t fs, y, hno => by
    have hnone : prepared.expandedDefs.lookup t = none := by
      rw [prepared.expanded_ok, lookup_map_snd]
      cases h : prepared.defs.lookup t with
      | none => rfl
      | some _ => simp [hasDefinedDatatype, h] at hno
    exact and_congr (by simp [interpretation, baseInterpretation, hnone]) Iff.rfl

private theorem expandRange_noDefined_step (defs : DatatypeDefs) (r : DataRange)
    (h : hasDefinedDatatype defs r = false) : expandOnce defs r = r := by
  induction r with
  | datatype d =>
    simp only [hasDefinedDatatype] at h
    cases hl : defs.lookup d with
    | none => simp [expandOnce, hl]
    | some _ => simp [hl] at h
  | complement r ih => simp [expandOnce, ih h]
  | intersection a b iha ihb =>
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at h
    simp [expandOnce, iha h.1, ihb h.2]
  | union a b iha ihb =>
    simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at h
    simp [expandOnce, iha h.1, ihb h.2]
  | oneOf _ => rfl
  | restriction _ _ => rfl

private theorem expandRange_fixpoint (defs : DatatypeDefs) (n : Nat) (r : DataRange)
    (h : hasDefinedDatatype defs r = false) : expandRange defs n r = r := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [expandRange, expandRange_noDefined_step defs r h]
    exact ih

private theorem expandRange_add (defs : DatatypeDefs) (a b : Nat) (r : DataRange) :
    expandRange defs (a + b) r = expandRange defs b (expandRange defs a r) := by
  induction a generalizing r with
  | zero => simp [expandRange]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (expandOnce defs r)

private theorem expandRange_eq_of_noDefined {defs : DatatypeDefs} {k n : Nat} {r : DataRange}
    (hk : hasDefinedDatatype defs (expandRange defs k r) = false)
    (hn : hasDefinedDatatype defs (expandRange defs n r) = false) :
    expandRange defs k r = expandRange defs n r := by
  have h1 : expandRange defs (k + n) r = expandRange defs k r := by
    rw [expandRange_add, expandRange_fixpoint defs n _ hk]
  have h2 : expandRange defs (n + k) r = expandRange defs n r := by
    rw [expandRange_add, expandRange_fixpoint defs k _ hn]
  rw [Nat.add_comm] at h1
  exact h1.symm.trans h2

private theorem dataHolds_interpretation_expand_iff {edges : List Edge} {classFacts : List ClassFact}
    {o : Ontology} (prepared : CompiledOntology o) (y : Option Value) :
    ∀ (k : Nat) (r : DataRange),
      hasDefinedDatatype prepared.defs (expandRange prepared.defs k r) = false →
      (dataHolds (interpretation edges classFacts prepared) y r ↔
        dataHolds (baseInterpretation edges classFacts) y (expandRange prepared.defs k r))
  | 0, r, hno => dataHolds_interpretation_eq_base prepared r y hno
  | k + 1, r, hno => by
    induction r with
    | datatype d =>
      simp only [expandRange, expandOnce] at hno ⊢
      cases h : prepared.defs.lookup d with
      | none =>
        have hno' : hasDefinedDatatype prepared.defs (.datatype d) = false := by
          simp [hasDefinedDatatype, h]
        have hfix := expandRange_fixpoint prepared.defs k (.datatype d) hno'
        rw [hfix]
        exact dataHolds_interpretation_eq_base prepared (.datatype d) y hno'
      | some body =>
        simp only [h] at hno ⊢
        have hexp : prepared.expandedDefs.lookup d =
            some (expandRange prepared.defs prepared.defs.length body) := by
          rw [prepared.expanded_ok, lookup_map_snd, h]; rfl
        have hnoBody : hasDefinedDatatype prepared.defs
            (expandRange prepared.defs prepared.defs.length body) = false :=
          prepared.expanded_acyclic d _ hexp
        have heq := expandRange_eq_of_noDefined hnoBody hno
        simp only [dataHolds, interpretation, hexp, heq]
    | complement r ih =>
      have hcomm : ∀ (m : Nat) (x : DataRange),
          expandRange prepared.defs m (.complement x) = .complement (expandRange prepared.defs m x) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm => intro x; exact ihm (expandOnce prepared.defs x)
      rw [hcomm (k + 1) r] at hno ⊢
      exact not_congr (ih hno)
    | intersection a b iha ihb =>
      have hcomm : ∀ (m : Nat) (x y : DataRange),
          expandRange prepared.defs m (.intersection x y) =
            .intersection (expandRange prepared.defs m x) (expandRange prepared.defs m y) := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm => intro x y; exact ihm (expandOnce prepared.defs x) (expandOnce prepared.defs y)
      rw [hcomm (k + 1) a b] at hno ⊢
      simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at hno
      exact and_congr (iha hno.1) (ihb hno.2)
    | union a b iha ihb =>
      have hcomm : ∀ (m : Nat) (x y : DataRange),
          expandRange prepared.defs m (.union x y) =
            .union (expandRange prepared.defs m x) (expandRange prepared.defs m y) := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm => intro x y; exact ihm (expandOnce prepared.defs x) (expandOnce prepared.defs y)
      rw [hcomm (k + 1) a b] at hno ⊢
      simp only [hasDefinedDatatype, Bool.or_eq_false_iff] at hno
      exact or_congr (iha hno.1) (ihb hno.2)
    | oneOf ls =>
      have hcomm : ∀ m, expandRange prepared.defs m (.oneOf ls) = .oneOf ls := by
        intro m; induction m with | zero => rfl | succ m ihm => exact ihm
      rw [hcomm]
      exact Iff.rfl
    | restriction t fs =>
      have hcomm : ∀ m, expandRange prepared.defs m (.restriction t fs) = .restriction t fs := by
        intro m; induction m with | zero => rfl | succ m ihm => exact ihm
      rw [hcomm] at hno ⊢
      exact dataHolds_interpretation_eq_base prepared (.restriction t fs) y hno

private theorem defsHold_interpretation (edges : List Edge) (classFacts : List ClassFact)
    {o : Ontology} (prepared : CompiledOntology o) :
    DefsHold (interpretation edges classFacts prepared) prepared.defs := by
  intro d body h y
  have hexp : prepared.expandedDefs.lookup d =
      some (expandRange prepared.defs prepared.defs.length body) := by
    rw [prepared.expanded_ok, lookup_map_snd, h]; rfl
  have hnoBody : hasDefinedDatatype prepared.defs
      (expandRange prepared.defs prepared.defs.length body) = false :=
    prepared.expanded_acyclic d _ hexp
  have hiff := dataHolds_interpretation_expand_iff (edges := edges) (classFacts := classFacts)
    prepared y prepared.defs.length body hnoBody
  exact (by simp [interpretation, hexp] :
    (interpretation edges classFacts prepared).datatypes d y ↔
      dataHolds (baseInterpretation edges classFacts) y
        (expandRange prepared.defs prepared.defs.length body)).trans hiff.symm

private theorem embedded (edges : List Edge) (classFacts : List ClassFact)
    {o : Ontology} (prepared : CompiledOntology o) :
    EmbeddedEdges (interpretation edges classFacts prepared) := by
  intro r x y h
  rcases h with htop | ⟨_,v,hv,_⟩
  · exact False.elim (r.property.1 htop)
  · exact ⟨v,hv⟩

private theorem ordinary_edge_iff (edges : List Edge) (classFacts : List ClassFact)
    {o : Ontology} (prepared : CompiledOntology o) (r : OrdinaryRole) (a : IRI) (v : Value) :
    (interpretation edges classFacts prepared).dataProperties r.val a
      ((interpretation edges classFacts prepared).embedValue v) ↔
      (⟨r.val,a,v⟩ : Edge) ∈ edges := by
  change (r.val = topDataProperty ∨
    (r.val ≠ bottomDataProperty ∧ ∃ w, some w = some v ∧ (⟨r.val,a,w⟩ : Edge) ∈ edges)) ↔ _
  simp [r.property.1, r.property.2]

private theorem ordinary_class_iff (edges : List Edge) (classFacts : List ClassFact)
    {o : Ontology} (prepared : CompiledOntology o) (c : OrdinaryClass) (a : IRI) :
    (interpretation edges classFacts prepared).classes c.val a ↔
      (⟨c.val, a⟩ : ClassFact) ∈ classFacts := by
  change (c.val = thing ∨ (c.val ≠ nothing ∧ (⟨c.val, a⟩ : ClassFact) ∈ classFacts)) ↔ _
  simp [c.property.1, c.property.2]

private theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons a tail ih =>
    simp only [dedup]
    split
    · rename_i ha
      constructor
      · intro hx; exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact ih.mpr hx'
    · simp [ih]

private theorem dedup_nodup {α : Type} [DecidableEq α] : ∀ (xs : List α), (dedup xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    simp only [dedup]
    split
    · exact dedup_nodup xs
    · rename_i hnot
      exact List.nodup_cons.mpr ⟨hnot, dedup_nodup xs⟩

private theorem nodup_map_injective {α β : Type} {f : α → β}
    (hinj : ∀ {a b}, f a = f b → a = b) {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun hne he => hne (hinj he))

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun (he : z = x) => hnd'.1 (he ▸ hz))).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have ih := length_le_of_nodup_subset xs (ys.erase x) hnd'.2 hsub'
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

private theorem matchingValues_sound {edges : List Edge} {classFacts : List ClassFact}
    {o : Ontology} {prepared : CompiledOntology o}
    {r : OrdinaryRole} {a : IRI} {t : DataRange} (test : DataRanges.Compiled t)
    {v : Value} (hv : v ∈ matchingValues edges r a test.holds) :
    (interpretation edges classFacts prepared).dataProperties r.val
      ((interpretation edges classFacts prepared).individuals (.named a))
      ((interpretation edges classFacts prepared).embedValue v) ∧
    dataHolds (interpretation edges classFacts prepared)
      ((interpretation edges classFacts prepared).embedValue v) t := by
  have hmem := mem_dedup.mp hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨he_in, hcond⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  rcases hcond with ⟨⟨hr, ha⟩, hholds⟩
  have hedge : (⟨r.val, a, e.value⟩ : Edge) ∈ edges := by
    rcases e with ⟨er, ea, ev⟩
    subst hr ha
    exact he_in
  exact ⟨(ordinary_edge_iff edges classFacts prepared r a e.value).mpr hedge,
    (test.holds_iff (interpretation edges classFacts prepared) e.value).mp hholds⟩

private theorem atLeast_of_matchingValues {edges : List Edge} {classFacts : List ClassFact}
    {o : Ontology} {prepared : CompiledOntology o}
    {r : OrdinaryRole} {a : IRI} {t : DataRange} (test : DataRanges.Compiled t) {n : Nat}
    (h : n ≤ (matchingValues edges r a test.holds).length) :
    AtLeast n (fun y =>
      (interpretation edges classFacts prepared).dataProperties r.val
        ((interpretation edges classFacts prepared).individuals (.named a)) y ∧
      dataHolds (interpretation edges classFacts prepared) y t) := by
  let embed : Value → (interpretation edges classFacts prepared).Data :=
    (interpretation edges classFacts prepared).embedValue
  let vs := (matchingValues edges r a test.holds).take n
  refine ⟨vs.map embed, ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_take, Nat.min_eq_left h]
  · exact nodup_map_injective Option.some.inj
      (List.Nodup.sublist (List.take_sublist n _) (dedup_nodup _))
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact matchingValues_sound test (List.mem_of_mem_take hv)

private theorem not_atLeast_of_matchingValues {edges : List Edge} {classFacts : List ClassFact}
    {o : Ontology} {prepared : CompiledOntology o}
    {r : OrdinaryRole} {a : IRI} {t : DataRange} (test : DataRanges.Compiled t) {n : Nat}
    (h : (matchingValues edges r a test.holds).length ≤ n) :
    ¬ AtLeast (n + 1) (fun y =>
      (interpretation edges classFacts prepared).dataProperties r.val
        ((interpretation edges classFacts prepared).individuals (.named a)) y ∧
      dataHolds (interpretation edges classFacts prepared) y t) := by
  let embed : Value → (interpretation edges classFacts prepared).Data :=
    (interpretation edges classFacts prepared).embedValue
  rintro ⟨xs, hlen, hnd, hp⟩
  have hsub : ∀ y ∈ xs, y ∈ (matchingValues edges r a test.holds).map embed := by
    intro y hy
    obtain ⟨hedge, hrange⟩ := hp y hy
    obtain ⟨(v : Value), rfl⟩ := embedded edges classFacts prepared r a y hedge
    refine List.mem_map.mpr ⟨v, ?_, rfl⟩
    apply mem_dedup.mpr
    refine List.mem_map.mpr ⟨⟨r.val, a, v⟩, ?_, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨(ordinary_edge_iff edges classFacts prepared r a v).mp hedge, ?_⟩
    simp [(test.holds_iff (interpretation edges classFacts prepared) v).mpr hrange]
  have hle : xs.length ≤ ((matchingValues edges r a test.holds).map embed).length := by
    classical
    exact length_le_of_nodup_subset xs _ hnd hsub
  have hmap : ((matchingValues edges r a test.holds).map embed).length =
      (matchingValues edges r a test.holds).length := List.length_map ..
  omega

private theorem checkModelClause_sound {edges : List Edge} {classFacts : List ClassFact}
    {o : Ontology} {prepared : CompiledOntology o}
    {c : Clause} (hc_mem : c ∈ prepared.clauses)
    (hdef : ∀ d body, .datatypeDef d body ∈ prepared.clauses → prepared.defs.lookup d = some body)
    (h : checkModelClause edges classFacts c = true) :
    c.Holds (interpretation edges classFacts prepared) := by
  cases c with
  | positive r a v =>
    exact (ordinary_edge_iff edges classFacts prepared r a v).mpr (of_decide_eq_true h)
  | negative r a v =>
    exact fun hv => (of_decide_eq_true h) ((ordinary_edge_iff edges classFacts prepared r a v).mp hv)
  | functional r =>
    intro a v w hv hw
    have hall := List.all_eq_true.mp h _ ((ordinary_edge_iff edges classFacts prepared r a v).mp hv)
    have pair := of_decide_eq_true (List.all_eq_true.mp hall _
      ((ordinary_edge_iff edges classFacts prepared r a w).mp hw))
    exact pair rfl rfl rfl
  | range r t test _ _ =>
    intro a y hy
    obtain ⟨v, rfl⟩ := embedded edges classFacts prepared r a y hy
    have hall := List.all_eq_true.mp h _ ((ordinary_edge_iff edges classFacts prepared r a v).mp hy)
    exact (test.holds_iff (interpretation edges classFacts prepared) v).mp (by simpa using hall)
  | someRange r a t solved =>
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hr, ha⟩, hholds⟩
    have hedge : (⟨r.val, a, e.value⟩ : Edge) ∈ edges := by
      rcases e with ⟨er, ea, ev⟩
      subst hr ha
      exact he
    exact ⟨(interpretation edges classFacts prepared).embedValue e.value,
      (ordinary_edge_iff edges classFacts prepared r a e.value).mpr hedge,
      (solved.compiled.holds_iff (interpretation edges classFacts prepared) e.value).mp hholds⟩
  | dataMin n r a t solved =>
    exact atLeast_of_matchingValues solved.compiled (of_decide_eq_true h)
  | dataMax n r a t test =>
    exact not_atLeast_of_matchingValues test (of_decide_eq_true h)
  | dataExact n r a t solved =>
    have heq : (matchingValues edges r a solved.compiled.holds).length = n := of_decide_eq_true h
    exact ⟨atLeast_of_matchingValues solved.compiled (Nat.le_of_eq heq.symm),
      not_atLeast_of_matchingValues solved.compiled (Nat.le_of_eq heq)⟩
  | classMember c a =>
    exact (ordinary_class_iff edges classFacts prepared c a).mpr (of_decide_eq_true h)
  | subClassSomeIntInterval c r t interval =>
    intro a ha
    have hmem : (⟨c.val, a⟩ : ClassFact) ∈ classFacts :=
      (ordinary_class_iff edges classFacts prepared c a).mp ha
    have hall := List.all_eq_true.mp h ⟨c.val, a⟩ hmem
    simp only [bne_self_eq_false, Bool.false_or] at hall
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.mp hall
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hr, ha'⟩, hholds⟩
    have ha'' : e.subject = a := beq_iff_eq.mp ha'
    have hedge : (⟨r.val, a, e.value⟩ : Edge) ∈ edges := by
      rcases e with ⟨er, ea, ev⟩
      subst hr ha''
      exact he
    exact ⟨(interpretation edges classFacts prepared).embedValue e.value,
      (ordinary_edge_iff edges classFacts prepared r a e.value).mpr hedge,
      (interval.compiled.holds_iff (interpretation edges classFacts prepared) e.value).mp hholds⟩
  | different inds =>
    exact (of_decide_eq_true h : inds.Nodup)
  | hasKey c ds =>
    intro (x : IRI) (y : IRI) hx hy _ _ hds
    have hfx : (⟨c.val, x⟩ : ClassFact) ∈ classFacts :=
      (ordinary_class_iff edges classFacts prepared c x).mp hx
    have hfy : (⟨c.val, y⟩ : ClassFact) ∈ classFacts :=
      (ordinary_class_iff edges classFacts prepared c y).mp hy
    have hstep := List.all_eq_true.mp (List.all_eq_true.mp h ⟨c.val, x⟩ hfx) ⟨c.val, y⟩ hfy
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hstep
    rcases hstep with hxy | hnotall
    · exact hxy
    · exfalso
      have hall : (ds.all fun r => edges.any fun e1 =>
          e1.role == r.val && e1.subject == x &&
          edges.any fun e2 => e2.role == r.val && e2.subject == y && e2.value == e1.value) = true := by
        apply List.all_eq_true.mpr
        intro r hr
        obtain ⟨z, hzx, hzy⟩ := hds r hr
        obtain ⟨(v : Value), rfl⟩ := embedded edges classFacts prepared r x z hzx
        have he1 : (⟨r.val, x, v⟩ : Edge) ∈ edges :=
          (ordinary_edge_iff edges classFacts prepared r x v).mp hzx
        have he2 : (⟨r.val, y, v⟩ : Edge) ∈ edges :=
          (ordinary_edge_iff edges classFacts prepared r y v).mp hzy
        apply List.any_eq_true.mpr
        refine ⟨⟨r.val, x, v⟩, he1, ?_⟩
        simp only [beq_self_eq_true, Bool.true_and]
        apply List.any_eq_true.mpr
        exact ⟨⟨r.val, y, v⟩, he2, by simp⟩
      rw [hall] at hnotall
      cases hnotall
  | datatypeDef d body =>
    exact defsHold_interpretation edges classFacts prepared d body (hdef d body hc_mem)

private theorem extractDistinctValues_sound {cs : List Clause} {r : OrdinaryRole} {a : IRI}
    {t : DataRange} {test : DataRanges.Compiled t} {ms : List Nat} {vs : List Value}
    (h : extractDistinctValues cs r a test.holds ms = some vs)
    {j : Interpretation datatypeMap} (holds : ∀ c ∈ cs, c.Holds j) :
    vs.length = ms.length ∧ vs.Nodup ∧
      ∀ v ∈ vs, j.dataProperties r.val (j.individuals (.named a)) (j.embedValue v) ∧
        dataHolds j (j.embedValue v) t := by
  induction ms generalizing vs with
  | nil =>
    cases h
    exact ⟨rfl, List.nodup_nil, by simp⟩
  | cons m tail ih =>
    simp only [extractDistinctValues] at h
    split at h
    next s b v hm =>
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨rfl, rfl⟩, htest⟩
        obtain ⟨rest, hrest, hres⟩ := Option.bind_eq_some_iff.mp h
        split at hres
        · rename_i hnotmem
          cases hres
          obtain ⟨hlen, hnd, hall⟩ := ih hrest
          refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨holds _ (List.mem_of_getElem? hm), (test.holds_iff j w).mp htest⟩
          · exact hall w hw'
        · cases hres
      · cases h
    next => cases h

private theorem pairwise_ne_of_mem {α : Type} {p : α → α → Prop} {xs : List α}
    (hp : xs.Pairwise p) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    p a b ∨ p b a := by
  induction xs with
  | nil => cases ha
  | cons x tail ih =>
    have hcons := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact False.elim (hne rfl)
    · exact Or.inl (hcons.1 b hb')
    · exact Or.inr (hcons.1 a ha')
    · exact ih hcons.2 ha' hb'

private theorem atLeast_contradicts_finite {j : Interpretation datatypeMap} {r : OrdinaryRole}
    {a : IRI} {t : DataRange} {solved : DataRanges.SolvedRange t} {n : Nat} {vs : List Value}
    (hvs : solved.finiteValues? = some vs) (hlt : vs.length < n)
    (hat : AtLeast n (fun y => j.dataProperties r.val (j.individuals (.named a)) y ∧ dataHolds j y t)) :
    False := by
  let embed : Value → j.Data := j.embedValue
  obtain ⟨xs, hlen, hnd, hp⟩ := hat
  have hsub : ∀ y ∈ xs, y ∈ vs.map embed := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := solved.finiteValues?_sound hvs j y (hp y hy).2
    exact List.mem_map_of_mem hv
  have hle : xs.length ≤ (vs.map embed).length := by
    classical
    exact length_le_of_nodup_subset xs (vs.map embed) hnd hsub
  rw [List.length_map] at hle
  omega

private theorem checkPrepared_sound {o : Ontology} (prepared : CompiledOntology o)
    {cert : Certificate} (h : checkPrepared prepared.clauses cert = true) : Claim o cert := by
  cases cert with
  | model edges classFacts =>
    simp only [checkPrepared, Bool.and_eq_true] at h
    exact ⟨interpretation edges classFacts prepared, satisfies_models (prepared.backward _
      (embedded edges classFacts prepared) (defsHold_interpretation edges classFacts prepared)
      (fun _ hc => checkModelClause_sound hc prepared.defs_clauses (List.all_eq_true.mp h.2 _ hc)))⟩
  | functionalClash k n m =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r s a v t b w hk hn hm =>
      obtain ⟨rfl,rfl,rfl,hne⟩ := of_decide_eq_true h
      exact hne (holds _ (List.mem_of_getElem? hk) (j.individuals (.named a)) v w
        (holds _ (List.mem_of_getElem? hn)) (holds _ (List.mem_of_getElem? hm)))
    next => contradiction
  | rangeClash k n =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r t test _ _ s a v hk hn =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hr,hv⟩ := h
      have he : r = s := of_decide_eq_true hr
      subst s
      have hin := holds _ (List.mem_of_getElem? hk) (j.individuals (.named a)) (j.embedValue v)
        (holds _ (List.mem_of_getElem? hn))
      rw [(test.holds_iff j v).mpr hin] at hv
      contradiction
    next => contradiction
  | assertionClash n m =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r a v s b w hn hm =>
      obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true h
      exact holds _ (List.mem_of_getElem? hm) (holds _ (List.mem_of_getElem? hn))
    next => contradiction
  | emptyRangeClash n lo hi =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r a t interval hn =>
      obtain ⟨hlo, hhi, hlt⟩ := of_decide_eq_true h
      obtain ⟨y, _, hy⟩ := holds _ (List.mem_of_getElem? hn)
      exact interval.empty_sound hlo hhi hlt j y hy
    next => contradiction
  | existentialRangeClash n k lo hi =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r a t1 i1 s t2 _ i2 _ hn hk =>
      obtain ⟨rfl, hlo, hhi, hlt⟩ := of_decide_eq_true h
      obtain ⟨y, hedge, hy1⟩ := holds _ (List.mem_of_getElem? hn)
      have hy2 := holds _ (List.mem_of_getElem? hk) (j.individuals (.named a)) y hedge
      exact i1.disjoint_sound i2 hlo hhi hlt j y ⟨hy1, hy2⟩
    next => contradiction
  | functionalExistentialClash k n m =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r s a t interval t' b v hk hn hm =>
      rw [Bool.and_eq_true] at h
      obtain ⟨heqs, hnot⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true heqs
      obtain ⟨y, hedge, hy⟩ := holds _ (List.mem_of_getElem? hn)
      obtain ⟨z, _, rfl⟩ := interval.member_bounds j y hy
      have hpos := holds _ (List.mem_of_getElem? hm)
      have hveq : Value.integer z = v :=
        holds _ (List.mem_of_getElem? hk) (j.individuals (.named a)) (.integer z) v hedge hpos
      rw [hveq] at hy
      rw [(interval.compiled.holds_iff j v).mpr hy] at hnot
      contradiction
    next => contradiction
  | negativeExistentialClash n negs lo hi =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r a t interval hn =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hbounds, hcov⟩ := h
      obtain ⟨hlo, hhi, hle⟩ := of_decide_eq_true hbounds
      obtain ⟨y, hedge, hy⟩ := holds _ (List.mem_of_getElem? hn)
      obtain ⟨z, hz, rfl⟩ := interval.member_bounds j y hy
      simp only [IntegerBounds.contains, hlo, hhi, Option.elim] at hz
      have hmem : (z - lo).toNat ∈ List.range ((hi - lo).toNat + 1) := by
        rw [List.mem_range]
        omega
      have hstep := List.all_eq_true.mp hcov _ hmem
      have hsum : lo + ((z - lo).toNat : Int) = z := by omega
      rw [hsum] at hstep
      obtain ⟨m, _, hm⟩ := List.any_eq_true.mp hstep
      split at hm
      next s b v hget =>
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hm
        exact holds _ (List.mem_of_getElem? hget) hedge
      next => contradiction
    next => contradiction
  | subclassEmptyRangeClash k n lo hi =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next c r t interval d a hk hn =>
      obtain ⟨rfl, hlo, hhi, hlt⟩ := of_decide_eq_true h
      have hmem := holds _ (List.mem_of_getElem? hn)
      obtain ⟨y, _, hy⟩ := holds _ (List.mem_of_getElem? hk) (j.individuals (.named a)) hmem
      exact interval.empty_sound hlo hhi hlt j y hy
    next => contradiction
  | emptySolvedRangeClash n =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r a t solved hn =>
      obtain ⟨y, _, hy⟩ := holds _ (List.mem_of_getElem? hn)
      exact solved.isEmpty_sound h j y hy
    next => contradiction
  | existentialSolvedRangeClash n k =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next r a t1 s1 s t2 _ _ s2 hn hk =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hr, hdisj⟩ := h
      have heq : r = s := of_decide_eq_true hr
      subst s
      obtain ⟨y, hedge, hy1⟩ := holds _ (List.mem_of_getElem? hn)
      have hy2 := holds _ (List.mem_of_getElem? hk) (j.individuals (.named a)) y hedge
      exact s1.disjoint_sound s2 hdisj j y ⟨hy1, hy2⟩
    next => contradiction
  | dataMaxClash k assertions =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    let embed : Value → j.Data := j.embedValue
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next n r a t test hk =>
      split at h
      next vs hvs =>
        have hlen : vs.length = n + 1 := of_decide_eq_true h
        obtain ⟨_, hnd, hall⟩ := extractDistinctValues_sound hvs holds
        apply holds _ (List.mem_of_getElem? hk)
        refine ⟨vs.map embed, by rw [List.length_map, hlen],
          nodup_map_injective j.embedValue_injective hnd, ?_⟩
        intro y hy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        exact hall v hv
      next => contradiction
    next n r a t solved hk =>
      split at h
      next vs hvs =>
        have hlen : vs.length = n + 1 := of_decide_eq_true h
        obtain ⟨_, hnd, hall⟩ := extractDistinctValues_sound hvs holds
        apply (holds _ (List.mem_of_getElem? hk)).2
        refine ⟨vs.map embed, by rw [List.length_map, hlen],
          nodup_map_injective j.embedValue_injective hnd, ?_⟩
        intro y hy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        exact hall v hv
      next => contradiction
    next => contradiction
  | dataMinFiniteClash k =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next n r a t solved hk =>
      split at h
      next vs hvs =>
        exact atLeast_contradicts_finite hvs (of_decide_eq_true h)
          (holds _ (List.mem_of_getElem? hk))
      next => contradiction
    next n r a t solved hk =>
      split at h
      next vs hvs =>
        exact atLeast_contradicts_finite hvs (of_decide_eq_true h)
          (holds _ (List.mem_of_getElem? hk)).1
      next => contradiction
    next => contradiction
  | keyClash k d ma mb pairs =>
    rintro ⟨i,assign,hs⟩
    let j := i.withAnonymous assign
    have holds := prepared.forward j hs
    simp only [checkPrepared] at h
    split at h
    next c ds inds ca a cb b hk hd hma hmb =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hcond, hpairs⟩ := h
      obtain ⟨rfl, rfl, hne, ha, hb⟩ := of_decide_eq_true hcond
      have hkey := holds _ (List.mem_of_getElem? hk)
      have hdiff := holds _ (List.mem_of_getElem? hd)
      have hmA := holds _ (List.mem_of_getElem? hma)
      have hmB := holds _ (List.mem_of_getElem? hmb)
      have heq : j.individuals (.named a) = j.individuals (.named b) := by
        apply hkey _ _ hmA hmB (j.namedIndividual a) (j.namedIndividual b)
        intro r hr
        have hm := List.all_eq_true.mp hpairs r hr
        simp only [keyPairMatches] at hm
        obtain ⟨⟨pa, pb⟩, _, hmatch⟩ := List.any_eq_true.mp hm
        split at hmatch
        next ra xa va rb xb vb hpa hpb =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true hmatch
          exact ⟨j.embedValue va, holds _ (List.mem_of_getElem? hpa), holds _ (List.mem_of_getElem? hpb)⟩
        next => contradiction
      rcases pairwise_ne_of_mem hdiff ha hb hne with h1 | h2
      · exact h1 heq
      · exact h2 heq.symm
    next => contradiction

theorem check_sound {o : Ontology} {cert : Certificate} (h : check o cert = true) :
    Claim o cert := by
  unfold check at h
  split at h
  next prepared _ => exact checkPrepared_sound prepared h
  next => contradiction

theorem solve_checked {o : Ontology} {cert : Certificate} (h : solve o = .checked cert) :
    check o cert = true := by
  unfold solve at h
  split at h
  next prepared hp =>
    simp only [solvePrepared] at h
    simp only [check, hp]
    split at h
    next hc => cases h; exact hc
    next =>
      split at h
      next =>
        split at h
        next hc => cases h; exact hc
        next => contradiction
      next => contradiction
  next => contradiction

theorem solve_sound {o : Ontology} {cert : Certificate} (h : solve o = .checked cert) :
    Claim o cert :=
  check_sound (solve_checked h)

end Sabrina.OWL2.DataCertificates
