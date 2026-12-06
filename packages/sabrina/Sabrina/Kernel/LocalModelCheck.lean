import Sabrina.Kernel.SaturationCompleteness

/-! # Certified local completion-graph models (Grafted onto Global Saturation)

    Verifies small finite completion graphs `LocalGraph` over interned `CoreTBox p`
    integer IDs whose outgoing edges may graft directly onto active non-critical nodes
    of a certified global saturation `(st, crit)`.

    Soundness (`checkLocalModel_sound`) constructs a virtual grafted state
    `graftState st g` (erased at runtime), proves `SatClosed c (graftState st g) (graftCrit crit g)`
    by combining the pre-verified saturation closure on `v < st.rep.size` with the O(|g|)
    local closure check on `st.rep.size + u`, and invokes the unravelling lemma's `unravel_models`,
    `unravel_holds_label`, and `unravel_named_iff` as a black box.

    Runtime cost: `O(|g|)` per local model (typically 1–10 nodes), independent of
    `st.rep.size` (10k–100k nodes), once `LocalCertCtx` is built and certified once
    per ontology.
-/

namespace Sabrina.OWL2.SatGraph.Coupled

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.SatGraph.Verification

/-! ### 1. LocalGraph & Virtual Grafted State -/

/-- Target of an outgoing edge from a local completion-graph node:
    either another local node `u < g.rep.size` or an active saturation node `v < st.rep.size`. -/
inductive LocalTarget where
  | localNode (u : Nat)
  | satNode (v : Nat)
  deriving DecidableEq, Repr

/-- Directed witness edge originating at a local completion-graph node. -/
structure LocalEdge where
  role : Nat
  filler : Nat
  target : LocalTarget
  count : Nat := 1
  group : Nat := 0
  deriving DecidableEq, Repr

/-- Small finite completion graph over `CoreTBox p` integer IDs.
    Every node `u < rep.size` is active (non-critical, non-clashed); node `0` is the query root.
    `nomOverrides` lists `(r, u)` pairs where an isolated nominal saturation node `r < st.rep.size`
    is safely deactivated and redirected to local node `u < rep.size`; `nomDeact` lists any
    additional non-nominal active saturation nodes carrying an overridden nominal (e.g. a class
    equivalent to `{a}`) that are also safely deactivated in `graftCrit`. -/
structure LocalGraph where
  rep : Array Nat
  labels : Array (Std.HashSet Nat)
  labelList : Array (Array Nat)
  out : Array (Array LocalEdge)
  loops : Array (Std.HashSet Nat)
  nomOverrides : Array (Nat × Nat) := #[]
  nomDeact : Array Nat := #[]

/-- Lookup whether saturation node `r` is overridden by a local node `u` in `ov`. -/
def overrideLookup (ov : Array (Nat × Nat)) (r : Nat) : Option Nat :=
  ov.findSome? fun p => if p.1 == r then some p.2 else none

/-- Whether saturation node `r` is overridden in `ov`. -/
def isOverridden (ov : Array (Nat × Nat)) (r : Nat) : Bool :=
  (overrideLookup ov r).isSome

/-- Whether saturation node `v` is deactivated in `graftCrit crit g` (either overridden or listed
    in `g.nomDeact`). -/
def isDeactivated (g : LocalGraph) (v : Nat) : Bool :=
  isOverridden g.nomOverrides v || g.nomDeact.contains v

/-- Whether concept id `j` is a positive nominal in either `c.table.nodes` or `c.table.concepts`. -/
def isPosNomConcept (c : CoreTBox p) (j : Nat) : Bool :=
  (match c.table.nodes.getD j .top with | .atom (.nom _ true) => true | _ => false) ||
  (match c.table.concepts[j]? with | some (.nom _ true) => true | _ => false)

/-- Redirect `st.nodeOf` entries targeting overridden saturation nodes `r` to `st.rep.size + u`. -/
def graftNodeOf (st : State) (g : LocalGraph) : Std.HashMap Nat Nat :=
  let n := st.rep.size
  st.nodeOf.map fun _ v =>
    match overrideLookup g.nomOverrides v with
    | some u => n + u
    | none => v

/-- Map a `LocalTarget` to its node index in `graftState st g` (where `n = st.rep.size`). -/
def resolveTarget (n : Nat) : LocalTarget → Nat
  | .localNode u => n + u
  | .satNode v => v

/-- Convert a `LocalEdge` to a `WitnessEdge` in `graftState st g`. -/
def toWitnessEdge (n : Nat) (e : LocalEdge) : WitnessEdge :=
  { role := e.role, filler := e.filler, target := resolveTarget n e.target,
    count := e.count, group := e.group }

/-- Extra incoming edges contributed by `g.out` to node `w` in `graftState st g`. -/
def graftExtraInn (n : Nat) (g : LocalGraph) (w : Nat) : Array (Nat × Nat) :=
  (List.range g.rep.size).foldl (init := #[]) fun acc u =>
    (g.out.getD u #[]).foldl (init := acc) fun acc e =>
      if resolveTarget n e.target == w then acc.push (e.role, n + u) else acc

/-- Combined incoming-edge array of `graftState st g`. -/
def graftInn (st : State) (g : LocalGraph) : Array (Array (Nat × Nat)) :=
  Array.ofFn fun i : Fin (st.rep.size + g.rep.size) =>
    if i.val < st.rep.size then st.inn.getD i.val #[] ++ graftExtraInn st.rep.size g i.val
    else graftExtraInn st.rep.size g i.val

/-- Virtual saturation state obtained by grafting `g` onto `st` (used only in proofs). -/
def graftState (st : State) (g : LocalGraph) : State :=
  let n := st.rep.size
  let m := g.rep.size
  { st with
    rep := st.rep ++ g.rep
    nodeOf := graftNodeOf st g
    labels := st.labels ++ g.labels
    labelList := st.labelList ++ g.labelList
    out := st.out ++ g.out.map (·.map (toWitnessEdge n))
    inn := graftInn st g
    loops := st.loops ++ g.loops
    clashed := st.clashed ++ Array.replicate m false }

/-- Virtual critical array for `graftState st g`: deactivated saturation nodes are marked
    critical, and every local node is non-critical. -/
def graftCrit (crit : Array Bool) (g : LocalGraph) : Array Bool :=
  (Array.ofFn fun i : Fin crit.size =>
    if isDeactivated g i.val then true else crit[i]) ++
  Array.replicate g.rep.size false

/-! ### 2. Indexing & Helper Lemmas -/

private def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => if f i then allRangeAux f rem (i + 1) else false

private def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

private theorem allRangeAux_sound (f : Nat → Bool) (rem i : Nat)
    (h : allRangeAux f rem i = true) :
    ∀ k, i ≤ k → k < i + rem → f k = true := by
  induction rem generalizing i with
  | zero => intro k h1 h2; omega
  | succ rem ih =>
    intro k h1 h2
    unfold allRangeAux at h
    cases hfi : f i with
    | false => rw [hfi] at h; simp at h
    | true =>
      rw [hfi] at h; simp only [↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hfi
      · exact ih (i + 1) h k hlt (by omega)

private theorem allRange_sound {n : Nat} {f : Nat → Bool} (h : allRange n f = true) :
    ∀ k, k < n → f k = true :=
  fun k hk => allRangeAux_sound f n 0 h k (Nat.zero_le _) (by simpa using hk)

private def parAllRange4 (n : Nat) (f : Nat → Bool) : Bool :=
  if n < 8192 then allRange n f
  else
    let q := n / 4
    let t1 := Task.spawn fun _ => allRangeAux f q 0
    let t2 := Task.spawn fun _ => allRangeAux f q q
    let t3 := Task.spawn fun _ => allRangeAux f q (2 * q)
    let b4 := allRangeAux f (n - 3 * q) (3 * q)
    t1.get && t2.get && t3.get && b4

private theorem parAllRange4_sound {n : Nat} {f : Nat → Bool} (h : parAllRange4 n f = true) :
    ∀ k, k < n → f k = true := by
  unfold parAllRange4 at h
  by_cases hlt : n < 8192
  · rw [ite_eq_left hlt] at h
    exact allRange_sound h
  · rw [ite_eq_right hlt] at h
    dsimp only at h
    simp only [Task.spawn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro k hk
    by_cases hk1 : k < n / 4
    · exact allRangeAux_sound f (n / 4) 0 h1 k (Nat.zero_le _) (by omega)
    · by_cases hk2 : k < 2 * (n / 4)
      · exact allRangeAux_sound f (n / 4) (n / 4) h2 k (by omega) (by omega)
      · by_cases hk3 : k < 3 * (n / 4)
        · exact allRangeAux_sound f (n / 4) (2 * (n / 4)) h3 k (by omega) (by omega)
        · exact allRangeAux_sound f (n - 3 * (n / 4)) (3 * (n / 4)) h4 k (by omega) (by omega)

private def allHashSet {α : Type} [BEq α] [Hashable α] (s : Std.HashSet α) (f : α → Bool) : Bool :=
  s.fold (fun acc x => acc && f x) true

private theorem allHashSet_sound {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {f : α → Bool} (h : allHashSet s f = true) :
    ∀ x ∈ s, f x = true := by
  unfold allHashSet at h
  rw [Std.HashSet.fold_eq_foldl_toList] at h
  have hfold : ∀ (l : List α) (init : Bool),
      l.foldl (fun acc x => acc && f x) init = true → init = true ∧ ∀ x ∈ l, f x = true := by
    intro l
    induction l with
    | nil => intro init h0; exact ⟨h0, fun _ hx => by cases hx⟩
    | cons a rest ih =>
      intro init h0
      simp only [List.foldl_cons] at h0
      obtain ⟨h1, hrest⟩ := ih _ h0
      obtain ⟨hi, ha⟩ := Bool.and_eq_true_iff.mp h1
      exact ⟨hi, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ha
        · exact hrest x hxr⟩
  intro x hx
  exact (hfold s.toList true h).2 x (Std.HashSet.mem_toList.mpr hx)

private def allHashMap {α β : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α β) (f : α → β → Bool) : Bool :=
  m.fold (fun acc k v => acc && f k v) true

private theorem allHashMap_sound {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {m : Std.HashMap α β} {f : α → β → Bool} (h : allHashMap m f = true) :
    ∀ k v, m[k]? = some v → f k v = true := by
  unfold allHashMap at h
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  have hfold : ∀ (l : List (α × β)) (init : Bool),
      l.foldl (fun acc p => acc && f p.1 p.2) init = true →
      init = true ∧ ∀ p ∈ l, f p.1 p.2 = true := by
    intro l
    induction l with
    | nil => intro init h0; exact ⟨h0, fun _ hx => by cases hx⟩
    | cons a rest ih =>
      intro init h0
      simp only [List.foldl_cons] at h0
      obtain ⟨h1, hrest⟩ := ih _ h0
      obtain ⟨hi, ha⟩ := Bool.and_eq_true_iff.mp h1
      exact ⟨hi, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ha
        · exact hrest x hxr⟩
  intro k v hkv
  exact (hfold m.toList true h).2 (k, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hkv)

private theorem array_all_sound {α : Type} {a : Array α} {f : α → Bool}
    (h : a.all f = true) : ∀ x ∈ a.toList, f x = true := by
  intro x hx
  have h1 := Array.all_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h1 i hi

private theorem mem_of_contains_array {α : Type} [BEq α] [LawfulBEq α] {a : Array α} {x : α}
    (h : a.contains x = true) : x ∈ a.toList :=
  Array.mem_def.mp (Array.contains_iff_mem.mp h)

private theorem not_mem_of_not_contains_array {α : Type} [BEq α] [LawfulBEq α] {a : Array α} {x : α}
    (h : (!a.contains x) = true) : x ∉ a.toList := by
  intro hm
  rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hm)] at h
  cases h

private theorem array_eq_empty_of_toList_nil {α : Type} {a : Array α} (h : a.toList = []) :
    a = #[] := by
  cases a with
  | mk l => simp at h; subst h; rfl

private theorem not_mem_of_hashSet_isEmpty {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} (h : s.isEmpty = true) : ∀ x, x ∉ s :=
  Std.HashSet.isEmpty_iff_forall_not_mem.mp h

private theorem mem_getD_hashMap_hashSet {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] [BEq β] [Hashable β]
    {m : Std.HashMap α (Std.HashSet β)} {k : α} {x : β}
    (h : x ∈ m.getD k {}) : ∃ s, m[k]? = some s ∧ x ∈ s := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hk : m[k]? with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some s => rw [hk] at h; exact ⟨s, rfl, h⟩

private def isActiveB (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  decide (v < st.rep.size) && !crit.getD v false && !st.clashed.getD v false

private theorem isActiveB_iff {st : State} {crit : Array Bool} {v : Nat} :
    isActiveB st crit v = true ↔ ActiveNode st crit v := by
  unfold isActiveB ActiveNode
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

private def hasPosNomList (c : CoreTBox p) (ll : Array Nat) : Bool :=
  ll.any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

private theorem hasPosNomList_iff (c : CoreTBox p) {lab : Std.HashSet Nat} {ll : Array Nat}
    (hll : ∀ j, j ∈ ll.toList ↔ j ∈ lab) :
    hasPosNomList c ll = true ↔
      ∃ j ∈ lab, j < c.table.concepts.size ∧ ∃ a, c.concept j = .nom a true := by
  unfold hasPosNomList
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨idx, hidx, hc⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hjMem : ll[idx] ∈ lab := (hll _).mp (Array.mem_def.mp (Array.getElem_mem hidx))
    cases hcj : c.concept ll[idx] with
    | nom a pos =>
      cases pos with
      | true => exact ⟨ll[idx], hjMem, hc.1, a, hcj⟩
      | false => rw [hcj] at hc; cases hc.2
    | _ => rw [hcj] at hc; cases hc.2
  · rintro ⟨j, hj, hjlt, a, hcj⟩
    have hmem : j ∈ ll.toList := (hll j).mpr hj
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    refine ⟨idx, hidx, ?_⟩
    change (decide (ll[idx] < c.table.concepts.size) && _) = true
    have hEq' : ll[idx] = j := heq
    rw [hEq', hcj]; simp [hjlt]

private theorem array_getD_append_left {α : Type} {a b : Array α} {i : Nat} {d : α}
    (hi : i < a.size) : (a ++ b).getD i d = a.getD i d := by
  have hlt : i < (a ++ b).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hi]
  simp [Array.getElem_append_left hi]

private theorem array_getD_append_right {α : Type} {a b : Array α} {i : Nat} {d : α}
    (hge : a.size ≤ i) (hlt : i < a.size + b.size) :
    (a ++ b).getD i d = b.getD (i - a.size) d := by
  have hlt1 : i < (a ++ b).size := by simp; omega
  have hlt2 : i - a.size < b.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2]
  simp [Array.getElem_append_right hge]

private theorem mem_graftExtraInn_iff {n : Nat} {g : LocalGraph} {w : Nat} {pair : Nat × Nat} :
    pair ∈ (graftExtraInn n g w).toList ↔
      ∃ u, u < g.rep.size ∧ ∃ e ∈ (g.out.getD u #[]).toList,
        resolveTarget n e.target = w ∧ pair = (e.role, n + u) := by
  unfold graftExtraInn
  have hinner : ∀ (u : Nat) (es : List LocalEdge) (init : Array (Nat × Nat)),
      pair ∈ (es.foldl (fun acc e =>
        if resolveTarget n e.target == w then acc.push (e.role, n + u) else acc) init).toList ↔
      pair ∈ init.toList ∨ ∃ e ∈ es, resolveTarget n e.target = w ∧ pair = (e.role, n + u) := by
    intro u es
    induction es with
    | nil => intro init; simp
    | cons e rest ih =>
      intro init
      simp only [List.foldl_cons, ih]
      by_cases ht : (resolveTarget n e.target == w) = true
      · have hteq : resolveTarget n e.target = w := beq_iff_eq.mp ht
        simp only [ht, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ((h0 | heq) | ⟨e', he', h1, h2⟩)
          · exact .inl h0
          · exact .inr ⟨e, .inl rfl, hteq, heq⟩
          · exact .inr ⟨e', .inr he', h1, h2⟩
        · rintro (h0 | ⟨e', rfl | he', h1, h2⟩)
          · exact .inl (.inl h0)
          · exact .inl (.inr h2)
          · exact .inr ⟨e', he', h1, h2⟩
      · have hne : resolveTarget n e.target ≠ w := fun heq => ht (beq_iff_eq.mpr heq)
        simp only [ht, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (h0 | ⟨e', he', h1, h2⟩)
          · exact .inl h0
          · exact .inr ⟨e', .inr he', h1, h2⟩
        · rintro (h0 | ⟨e', rfl | he', h1, h2⟩)
          · exact .inl h0
          · exact absurd h1 hne
          · exact .inr ⟨e', he', h1, h2⟩
  have houter : ∀ (us : List Nat) (init : Array (Nat × Nat)),
      pair ∈ (us.foldl (fun acc u =>
        (g.out.getD u #[]).foldl (init := acc) fun acc e =>
          if resolveTarget n e.target == w then acc.push (e.role, n + u) else acc) init).toList ↔
      pair ∈ init.toList ∨
        ∃ u ∈ us, ∃ e ∈ (g.out.getD u #[]).toList,
          resolveTarget n e.target = w ∧ pair = (e.role, n + u) := by
    intro us
    induction us with
    | nil => intro init; simp
    | cons u rest ih =>
      intro init
      simp only [List.foldl_cons, ih]
      rw [← Array.foldl_toList, hinner]
      constructor
      · rintro ((h0 | ⟨e, he, h1, h2⟩) | ⟨u', hu', e, he, h1, h2⟩)
        · exact .inl h0
        · exact .inr ⟨u, List.mem_cons_self .., e, he, h1, h2⟩
        · exact .inr ⟨u', List.mem_cons_of_mem _ hu', e, he, h1, h2⟩
      · rintro (h0 | ⟨u', hu', e, he, h1, h2⟩)
        · exact .inl (.inl h0)
        · rcases List.mem_cons.mp hu' with rfl | hu'r
          · exact .inl (.inr ⟨e, he, h1, h2⟩)
          · exact .inr ⟨u', hu'r, e, he, h1, h2⟩
  rw [houter]
  simp only [List.mem_range, List.not_mem_nil, false_or]

private theorem mem_graftInn_lt {st : State} {g : LocalGraph} {w : Nat}
    (hw : w < st.rep.size) {pair : Nat × Nat} :
    pair ∈ ((graftInn st g).getD w #[]).toList ↔
      pair ∈ (st.inn.getD w #[]).toList ∨
      ∃ u, u < g.rep.size ∧ ∃ e ∈ (g.out.getD u #[]).toList,
        resolveTarget st.rep.size e.target = w ∧ pair = (e.role, st.rep.size + u) := by
  have hlt : w < (graftInn st g).size := by simp [graftInn]; omega
  have hget : (graftInn st g).getD w #[] =
      st.inn.getD w #[] ++ graftExtraInn st.rep.size g w := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    simp [graftInn, hw]
  rw [hget, Array.toList_append, List.mem_append, mem_graftExtraInn_iff]

private theorem mem_graftInn_ge {st : State} {g : LocalGraph} {u' : Nat}
    (hu' : u' < g.rep.size) {pair : Nat × Nat} :
    pair ∈ ((graftInn st g).getD (st.rep.size + u') #[]).toList ↔
      ∃ u, u < g.rep.size ∧ ∃ e ∈ (g.out.getD u #[]).toList,
        resolveTarget st.rep.size e.target = st.rep.size + u' ∧
        pair = (e.role, st.rep.size + u) := by
  have hlt : st.rep.size + u' < (graftInn st g).size := by simp [graftInn]; omega
  have hge : ¬ st.rep.size + u' < st.rep.size := by omega
  have hget : (graftInn st g).getD (st.rep.size + u') #[] =
      graftExtraInn st.rep.size g (st.rep.size + u') := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    simp [graftInn, hge]
  rw [hget, mem_graftExtraInn_iff]

private theorem overrideLookup_mem {ov : Array (Nat × Nat)} {r u : Nat}
    (h : overrideLookup ov r = some u) : (r, u) ∈ ov.toList := by
  unfold overrideLookup at h
  rw [Array.findSome?_eq_some_iff] at h
  obtain ⟨_, p, _, hlst, hp, _⟩ := h
  split at hp
  · rename_i heq
    have hr := beq_iff_eq.mp heq
    injection hp with hu
    have hmem : p ∈ ov.toList := by rw [hlst]; simp
    rcases p with ⟨r', u'⟩
    simp only at hr hu
    subst hr hu
    exact hmem
  · cases hp

private theorem graftNodeOf_getElem? (st : State) (g : LocalGraph) (k : Nat) :
    (graftNodeOf st g)[k]? =
      st.nodeOf[k]?.map fun v =>
        match overrideLookup g.nomOverrides v with
        | some u => st.rep.size + u
        | none => v := by
  simp [graftNodeOf, Std.HashMap.getElem?_map]

private theorem activeNode_graft_iff {st : State} {crit : Array Bool} {g : LocalGraph}
    (hcs : st.clashed.size = st.rep.size) (hcr : crit.size = st.rep.size) {w : Nat} :
    ActiveNode (graftState st g) (graftCrit crit g) w ↔
      (w < st.rep.size ∧ ActiveNode st crit w ∧ isDeactivated g w = false) ∨
      (st.rep.size ≤ w ∧ w < st.rep.size + g.rep.size) := by
  unfold ActiveNode graftState graftCrit
  simp only [Array.size_append]
  have hbaseSz : (Array.ofFn fun i : Fin crit.size =>
      if isDeactivated g i.val then true else crit[i]).size = st.rep.size := by
    simp [hcr]
  constructor
  · rintro ⟨hlt, hcritF, hclashF⟩
    by_cases hw : w < st.rep.size
    · rw [array_getD_append_left (hbaseSz.symm ▸ hw)] at hcritF
      have hwC : w < crit.size := hcr.symm ▸ hw
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hwC])] at hcritF
      simp only [Array.getElem_ofFn, Option.getD_some] at hcritF
      cases hov : isDeactivated g w with
      | true => rw [hov] at hcritF; simp at hcritF
      | false =>
        rw [hov] at hcritF; simp only [Bool.false_eq_true, ↓reduceIte] at hcritF
        have hcritOrig : crit.getD w false = false := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwC]; exact hcritF
        rw [array_getD_append_left (hcs.symm ▸ hw)] at hclashF
        exact .inl ⟨hw, ⟨hw, hcritOrig, hclashF⟩, rfl⟩
    · exact .inr ⟨by omega, hlt⟩
  · rintro (⟨hw, ⟨_, hcritF, hclashF⟩, hov⟩ | ⟨hge, hlt⟩)
    · refine ⟨by omega, ?_, ?_⟩
      · rw [array_getD_append_left (hbaseSz.symm ▸ hw)]
        have hwC : w < crit.size := hcr.symm ▸ hw
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hwC])]
        simp only [Array.getElem_ofFn, Option.getD_some, hov, Bool.false_eq_true, ↓reduceIte]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hwC] at hcritF
        exact hcritF
      · rw [array_getD_append_left (hcs.symm ▸ hw)]; exact hclashF
    · refine ⟨hlt, ?_, ?_⟩
      · rw [array_getD_append_right (by rw [hbaseSz]; omega) (by rw [hbaseSz, Array.size_replicate]; omega)]
        rw [hbaseSz]
        simp [Array.getD_eq_getD_getElem?, (by omega : w - st.rep.size < g.rep.size)]
      · rw [array_getD_append_right (by omega) (by rw [hcs, Array.size_replicate]; omega)]
        simp [Array.getD_eq_getD_getElem?, Array.size_replicate, (by omega : w - st.clashed.size < g.rep.size)]

/-! ### 3. Precomputed One-Time Saturation Context (`LocalCertCtx`) -/

private def mapPush {α β : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α (Array β)) (k : α) (v : β) : Std.HashMap α (Array β) :=
  m.alter k fun old => some ((old.getD #[]).push v)

/-- Collect all positive subterms of TBox antecedents. -/
private def posSubtermSet (c : CoreTBox p) : Std.HashSet Nat := Id.run do
  let t := c.table
  let mut seen : Std.HashSet Nat := {}
  let mut work : Array Nat := c.tbox.map Prod.fst
  let mut head := 0
  while head < work.size do
    let k := work[head]!
    head := head + 1
    if seen.contains k then continue
    seen := seen.insert k
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r | .disj l r => work := work.push l |>.push r
      | .some _ f | .min 1 _ f => work := work.push f
      | _ => pure ()
  return seen

private def checkPosSetClosed (c : CoreTBox p) (posSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  c.tbox.all (fun e => posSet.contains e.1) &&
  allHashSet posSet fun k =>
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r | .disj l r => posSet.contains l && posSet.contains r
      | .some _ f | .min 1 _ f => posSet.contains f
      | _ => true
    else true

private theorem posSet_closed_sound (c : CoreTBox p) {posSet : Std.HashSet Nat}
    (h : checkPosSetClosed c posSet = true) {a k : Nat}
    (ha : a ∈ posSet) (hsub : PosSubterm c.table a k) : k ∈ posSet := by
  have hall := allHashSet_sound (Bool.and_eq_true_iff.mp h).2
  induction hsub with
  | refl => exact ha
  | @conjL a l r k hnd _ ih =>
    have h1 := hall a ha
    by_cases hlt : a < c.table.nodes.size
    · simp only [hlt, ↓reduceIte, hnd, Bool.and_eq_true] at h1
      exact ih (Std.HashSet.contains_iff_mem.mp h1.1)
    · have hget : c.table.nodes.getD a .top = .top := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget] at hnd; cases hnd
  | @conjR a l r k hnd _ ih =>
    have h1 := hall a ha
    by_cases hlt : a < c.table.nodes.size
    · simp only [hlt, ↓reduceIte, hnd, Bool.and_eq_true] at h1
      exact ih (Std.HashSet.contains_iff_mem.mp h1.2)
    · have hget : c.table.nodes.getD a .top = .top := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget] at hnd; cases hnd
  | @disjL a l r k hnd _ ih =>
    have h1 := hall a ha
    by_cases hlt : a < c.table.nodes.size
    · simp only [hlt, ↓reduceIte, hnd, Bool.and_eq_true] at h1
      exact ih (Std.HashSet.contains_iff_mem.mp h1.1)
    · have hget : c.table.nodes.getD a .top = .top := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget] at hnd; cases hnd
  | @disjR a l r k hnd _ ih =>
    have h1 := hall a ha
    by_cases hlt : a < c.table.nodes.size
    · simp only [hlt, ↓reduceIte, hnd, Bool.and_eq_true] at h1
      exact ih (Std.HashSet.contains_iff_mem.mp h1.2)
    · have hget : c.table.nodes.getD a .top = .top := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget] at hnd; cases hnd
  | @someF a r f k hnd _ ih =>
    have h1 := hall a ha
    by_cases hlt : a < c.table.nodes.size
    · simp only [hlt, ↓reduceIte, hnd] at h1
      exact ih (Std.HashSet.contains_iff_mem.mp h1)
    · have hget : c.table.nodes.getD a .top = .top := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget] at hnd; cases hnd
  | @min1F a r f k hnd _ ih =>
    have h1 := hall a ha
    by_cases hlt : a < c.table.nodes.size
    · simp only [hlt, ↓reduceIte, hnd] at h1
      exact ih (Std.HashSet.contains_iff_mem.mp h1)
    · have hget : c.table.nodes.getD a .top = .top := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rw [hget] at hnd; cases hnd

private theorem mem_posSet_of_tbox_posSubterm (c : CoreTBox p) {posSet : Std.HashSet Nat}
    (h : checkPosSetClosed c posSet = true)
    {k : Nat} (hk : ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) : k ∈ posSet := by
  obtain ⟨e, he, hsub⟩ := hk
  have he1 : e.1 ∈ posSet :=
    Std.HashSet.contains_iff_mem.mp (array_all_sound (Bool.and_eq_true_iff.mp h).1 e he)
  exact posSet_closed_sound c h he1 hsub

private def checkAffSetClosed (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      (ix.superRoles.getD h #[]).all affSet.contains &&
      (ix.superRoles.getD (ix.inverse.getD h h) #[]).all affSet.contains

private theorem mem_affSet_of_affected (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    {ρ : Nat} (hρlt : ρ < c.table.roles.size) (ha : AffectedRole p (c.role ρ)) :
    ρ ∈ affSet := by
  obtain ⟨ch, hch, hsub | hsub⟩ := ha
  · have hchOk := List.all_eq_true.mp haff ch hch
    cases hlk : c.table.lookupRole (ch.head, false) with
    | none => rw [hlk] at hchOk; simp at hchOk
    | some h =>
      rw [hlk] at hchOk
      obtain ⟨hfwd, _⟩ := Bool.and_eq_true_iff.mp hchOk
      have hspec := Table.lookupRole_spec hlk
      have hlt : h < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role h = (ch.head, false) := c.role_eq_of_getElem? hspec
      have hsup := superRoles_of_roleSubStar c hcore.canon hlt hρlt (heq.symm ▸ hsub)
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hfwd ρ hsup)
  · have hchOk := List.all_eq_true.mp haff ch hch
    cases hlk : c.table.lookupRole (ch.head, false) with
    | none => rw [hlk] at hchOk; simp at hchOk
    | some h =>
      rw [hlk] at hchOk
      obtain ⟨_, hrev⟩ := Bool.and_eq_true_iff.mp hchOk
      have hspec := Table.lookupRole_spec hlk
      have hlt : h < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role h = (ch.head, false) := c.role_eq_of_getElem? hspec
      have hinv := c.index_inverse_sound hlt
      have hinvEq : c.role (c.index.inverse.getD h h) = (ch.head, true) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD h h) = flipRole (c.role h) at h2
        rw [h2, heq]; rfl
      have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvEq.symm ▸ hsub)
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hrev ρ hsup)

private theorem not_affected_of_not_mem_affSet (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    {ρ : Nat} (hρlt : ρ < c.table.roles.size) (hnot : affSet.contains ρ = false) :
    ¬ AffectedRole p (c.role ρ) := by
  intro ha
  have hmem := mem_affSet_of_affected c hcore haff hρlt ha
  rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnot
  cases hnot

/-- Check whether a conjunction antecedent `k` is refuted at `lab` (either by an absent positive
    sub-conjunct or by a sub-conjunct whose dual is present in `lab`), reading duals from a
    certified table `dualOf` instead of rebuilding and hashing each dual concept. -/
private def conjRefutedLocalD (c : CoreTBox p) (dualOf : Array (Option Nat)) (lab : Std.HashSet Nat) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !isUnsupportedAntecedent c.table (k + 1) k &&
       !lab.contains k then true
    else if decide (k < c.table.concepts.size) && (match dualOf.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedLocalD c dualOf lab fuel l || conjRefutedLocalD c dualOf lab fuel r
      | _ => false
    else false

private theorem conjRefutedLocalD_sound (c : CoreTBox p) {dualOf : Array (Option Nat)}
    (hdual : ∀ k, k < c.table.concepts.size → dualOf.getD k none = c.table.lookup (c.concept k).dual)
    {st : State} {v fuel k : Nat}
    (h : conjRefutedLocalD c dualOf (st.labels.getD v {}) fuel k = true) : ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedLocalD at h
    by_cases h1 : (decide (k < c.table.concepts.size) &&
        !isUnsupportedAntecedent c.table (k + 1) k &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact .posAbsent h1.1.1 h1.1.2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [if_neg h1] at h
      by_cases hdual' : (decide (k < c.table.concepts.size) && (match dualOf.getD k none with
          | some nk => (st.labels.getD v {}).contains nk
          | none => false)) = true
      · rw [Bool.and_eq_true, decide_eq_true_eq] at hdual'
        obtain ⟨hk, hd⟩ := hdual'
        rw [hdual k hk] at hd
        cases hlk : c.table.lookup (c.concept k).dual with
        | none => rw [hlk] at hd; cases hd
        | some nk =>
          rw [hlk] at hd
          have hsp := Table.lookup_spec hlk
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hd)
      · rw [if_neg hdual'] at h
        by_cases hkN : k < c.table.nodes.size
        · rw [if_pos hkN] at h
          cases hnd : c.table.nodes.getD k .top with
          | conj l r =>
            rw [hnd] at h; dsimp only at h
            rcases Bool.or_eq_true_iff.mp h with hl | hr
            · exact .conjL hkN hnd (ih hl)
            · exact .conjR hkN hnd (ih hr)
          | _ => rw [hnd] at h; cases h
        · rw [if_neg hkN] at h; cases h

/-- Precomputed, once-per-ontology context enabling O(|g|) verification of local completion graphs
    grafted onto a certified global saturation `(st, crit)`. -/
structure LocalCertCtx where
  posSet : Std.HashSet Nat
  affSet : Std.HashSet Nat
  auto? : Option RoleAuto
  topOpt : Option Nat
  hasNonSimpleChar : Bool
  hasActiveChainAll : Bool
  toldMap : Std.HashMap Nat (Array Nat)
  conjByL : Std.HashMap Nat (Array (Nat × Nat))
  disjByArg : Std.HashMap Nat (Array Nat)
  existByRole : Std.HashMap Nat (Array (Nat × Nat))
  existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat)
  dualOf : Array (Option Nat)
  chainExistTriples : Array (Nat × Nat × Nat)
  selfByRole : Std.HashMap Nat (Array Nat)
  unsupTBox : Array (Nat × Nat)
  dataAnte : Array Nat
  tightList : Array (Array (Nat × Nat))
  stHasNom : Array Bool
  stIsolated : Array Bool
  -- Chain-universal forward-closure cache on `st` (non-empty only when `hasActiveChainAll = true`).
  stChainAlls : Array (Array (Nat × Nat))
  visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat))
  visByNode : Array (Array (Nat × Nat × Nat))
  -- Chain-existential backward-closure cache on `st` (non-empty only when `!chainExistTriples.isEmpty`).
  reachByRole : Std.HashMap Nat (Std.HashSet Nat)
  relStates : Std.HashSet Nat
  accStatesForFiller : Std.HashMap Nat (Array Nat)
  revStepMap : Array (Std.HashMap Nat (Array Nat))
  witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat)
  initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat)
  -- Nominal-collapse tables for active saturation nodes (non-empty only when `auto?.isSome`).
  stCanonArr : Array Nat
  stNomMembers : Array (Array Nat)
  -- Role-characteristic role-ID lists (for fast O(1) checks on local nodes).
  asymIds : Array Nat
  disjIds : Array (Nat × Nat)
  irrefIds : Array Nat
  refIds : Array Nat
  selfRoleIds : Array Nat
  -- Nominal override eligibility & ABox ID lists for O(1) override checks.
  stNomUsers : Std.HashMap Nat (Array Nat)
  stNoActiveInn : Array Bool
  stNomCanOverride : Array Bool
  /-- Active saturation nodes that fail `rootOkB` (they may rely on predecessor witnessing). -/
  stPredSet : Std.HashSet Nat := {}
  diffIndIds : Array (Nat × Nat)
  negObjIds : Array (Nat × Nat × Nat)

/-- Build the untrusted `LocalCertCtx` once per ontology after global saturation. -/
def buildLocalCertCtx (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) :
    LocalCertCtx := Id.run do
  let t := c.table
  let n := st.rep.size
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? : Option RoleAuto :=
    if p.chains.isEmpty then none
    else match RoleAuto.build c ix with
      | some a => if certifyRoleAuto c a then some a else none
      | none => none
  let topOpt := t.lookup .top
  let hasNonSimpleChar : Bool :=
    p.chars.irreflexive.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.asymmetric.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.disjoint.any (fun rs => (t.lookupRole rs.1).any affSet.contains ||
      (t.lookupRole rs.2).any affSet.contains) ||
    selfCharAffected c affSet.contains
  let toldMap := c.tbox.foldl (init := ({} : Std.HashMap Nat (Array Nat))) fun m e => mapPush m e.1 e.2
  let mut conjByL : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut disjByArg : Std.HashMap Nat (Array Nat) := {}
  let mut existByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut existByRoleFiller : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut chainExistTriples : Array (Nat × Nat × Nat) := #[]
  let mut dataAnte : Array Nat := #[]
  for k in posSet do
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjByL := mapPush conjByL l (r, k)
      | .disj l r => disjByArg := mapPush (mapPush disjByArg l k) r k
      | .some r f | .min 1 r f =>
        existByRole := mapPush existByRole r (f, k)
        existByRoleFiller := mapPush existByRoleFiller (r, f) k
        if affSet.contains r then chainExistTriples := chainExistTriples.push (k, r, f)
      | _ => pure ()
    if k < t.concepts.size && isDataConcept (c.concept k) then
      dataAnte := dataAnte.push k
  let mut dualOf : Array (Option Nat) := Array.mkEmpty t.concepts.size
  for k in [0:t.concepts.size] do
    dualOf := dualOf.push (t.lookup (c.concept k).dual)
  let mut selfByRole : Std.HashMap Nat (Array Nat) := {}
  for k in [0:t.nodes.size] do
    if let .atom (.self r true) := t.nodes.getD k .top then
      if let some ρ := t.lookupRole r then selfByRole := mapPush selfByRole ρ k
  let unsupTBox := c.tbox.filter fun e => isUnsupportedAntecedent t (t.nodes.size + 1) e.1
  let mut tightList : Array (Array (Nat × Nat)) := Array.replicate n #[]
  let mut stHasNom : Array Bool := Array.replicate n false
  let mut stIsolated : Array Bool := Array.replicate n false
  let mut stChainAlls : Array (Array (Nat × Nat)) := Array.replicate n #[]
  let mut rootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  let mut hasActiveChainAll := false
  let mut stNomUsers : Std.HashMap Nat (Array Nat) := {}
  let mut stNoActiveInn : Array Bool := Array.replicate n false
  let mut stPredSet : Std.HashSet Nat := {}
  for v in [0:n] do
    if !isActiveB st crit v then continue
    let ll := st.labelList.getD v #[]
    if hasPosNomList c ll then stHasNom := stHasNom.set! v true
    let iso := (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty
    if iso then stIsolated := stIsolated.set! v true
    if (st.inn.getD v #[]).all (fun p => p.2 == v || !isActiveB st crit p.2) then
      stNoActiveInn := stNoActiveInn.set! v true
    if !rootOkB c ix st crit v then stPredSet := stPredSet.insert v
    let mut ts : Array (Nat × Nat) := #[]
    let mut cas : Array (Nat × Nat) := #[]
    for j in ll do
      match t.nodes.getD j .top with
      | .max m s d =>
        if mergeCandidates c ix st v s d == m then ts := ts.push (s, d)
      | .all ρ' g =>
        if affSet.contains ρ' then
          hasActiveChainAll := true
          cas := cas.push (ρ', g)
          if !iso then
            rootsByPair := rootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push v)
      | .atom (.nom _ true) =>
        if let some r := st.nodeOf[j]? then
          if r != v then
            stNomUsers := stNomUsers.alter r fun o =>
              let arr := o.getD #[]
              some (if arr.contains v then arr else arr.push v)
      | _ => pure ()
    if !ts.isEmpty then tightList := tightList.set! v ts
    if !cas.isEmpty then stChainAlls := stChainAlls.set! v cas
  let mut stNomCanOverride : Array Bool := Array.replicate n false
  for v in [0:n] do
    if isActiveB st crit v && stHasNom.getD v false then
      -- Check via bounded backward BFS along `stNomUsers` and active `st.inn` that the
      -- override closure of `v` is small (non-nominals are deactivated, nominals are cloned).
      let mut vis : Std.HashSet Nat := ({} : Std.HashSet Nat).insert v
      let mut q : Array Nat := #[v]
      let mut h : Nat := 0
      let mut ok := true
      while h < q.size && ok do
        let cur := q[h]!
        h := h + 1
        if vis.size > 512 then
          ok := false
          break
        for u in stNomUsers.getD cur #[] do
          if !vis.contains u then
            if !isActiveB st crit u then
              ok := false; break
            vis := vis.insert u
            q := q.push u
        if !ok then break
        for (_, p) in st.inn.getD cur #[] do
          if p != cur && isActiveB st crit p && !vis.contains p then
            vis := vis.insert p
            q := q.push p
      if ok then
        stNomCanOverride := stNomCanOverride.set! v true
  -- Also collect chain-affected `.all ρ' g'` from critical non-clashed nodes so graft edges
  -- from local nodes to active `.satNode`s find safe `(v, q')` in `ctx.visByPair`.
  let mut critRootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  if auto?.isSome then
    for v in [0:n] do
      if isActiveB st crit v || st.clashed.getD v false then continue
      for j in st.labelList.getD v #[] do
        if let .all ρ' g := t.nodes.getD j .top then
          if affSet.contains ρ' then
            hasActiveChainAll := true
            critRootsByPair := critRootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push v)
  -- Nominal-collapse table for active saturation nodes (only needed when `auto?.isSome`).
  let (stCanonArr, stNomMembers) : Array Nat × Array (Array Nat) := Id.run do
    if auto?.isNone then return (#[], #[])
    let mut cArr : Array Nat := Array.range n
    let mut mems : Array (Array Nat) := Array.replicate n #[]
    for v in [0:n] do
      if !isActiveB st crit v then continue
      let r := canonNom c st crit v
      cArr := cArr.set! v r
      mems := mems.modify r (·.push v)
    return (cArr, mems)
  let stCanonOf (u : Nat) : Nat := stCanonArr.getD u u
  -- Forward BFS for active chain universals on `st` (only when `hasActiveChainAll` and `auto? = some auto`).
  let mut visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  let mut visByNode : Array (Array (Nat × Nat × Nat)) := Array.replicate n #[]
  if hasActiveChainAll then
    if let some auto := auto? then
      let mut allPairs : Std.HashSet (Nat × Nat) := {}
      for (pg, _) in rootsByPair do allPairs := allPairs.insert pg
      for (pg, _) in critRootsByPair do allPairs := allPairs.insert pg
      -- Active canonical nominal nodes referenced by a TBox concept (`.some`/`.min`/`.all`/`.max`/`.conj`/`.disj`),
      -- i.e. nominals a local model can actually graft onto along a chain-affected role.
      let activeTBoxCanonNoms : Array Nat := Id.run do
        let mut nomIds : Std.HashSet Nat := {}
        let addIfNom (s : Std.HashSet Nat) (x : Nat) : Std.HashSet Nat :=
          match t.nodes.getD x .top with
          | .atom (.nom _ true) => s.insert x
          | _ => s
        for k in [0:t.nodes.size] do
          match t.nodes.getD k .top with
          | .some _ f | .min _ _ f | .all _ f | .max _ _ f => nomIds := addIfNom nomIds f
          | .conj l r | .disj l r => nomIds := addIfNom (addIfNom nomIds l) r
          | _ => pure ()
        if nomIds.isEmpty then return #[]
        let mut seen : Std.HashSet Nat := {}
        let mut out : Array Nat := #[]
        for j in nomIds do
          if let some v := st.nodeOf[j]? then
            if isActiveB st crit v then
              let cv := stCanonOf v
              if !seen.contains cv && isActiveB st crit cv then
                seen := seen.insert cv
                out := out.push cv
        return out
      for pg in allPairs do
        let (ρ', g) := pg
        let q0 := auto.init.getD ρ' 0
        let step0 := auto.step.getD q0 {}
        if step0.isEmpty then continue
        let mut bfsVis : Std.HashSet (Nat × Nat) := {}
        let mut queue : Array (Nat × Nat) := #[]
        let seedActive := fun (roots : Array Nat) (bv : Std.HashSet (Nat × Nat)) (q : Array (Nat × Nat)) =>
          Id.run do
            let mut bv := bv
            let mut q := q
            for v in roots do
              let cv := stCanonOf v
              for e in st.out.getD cv #[] do
                if !st.clashed.getD e.target false then
                  let cu' := if isActiveB st crit e.target then stCanonOf e.target else e.target
                  if let some q' := step0[e.role]? then
                    if !bv.contains (cu', q') then
                      bv := bv.insert (cu', q'); q := q.push (cu', q')
              for w in stNomMembers.getD cv #[] do
                for (ρ_in, u') in st.inn.getD w #[] do
                  if !st.clashed.getD u' false then
                    let cu' := if isActiveB st crit u' then stCanonOf u' else u'
                    let a := ix.inverse.getD ρ_in ρ_in
                    if let some q' := step0[a]? then
                      if !bv.contains (cu', q') then
                        bv := bv.insert (cu', q'); q := q.push (cu', q')
              for a in st.loops.getD cv {} do
                if let some q' := step0[a]? then
                  if !bv.contains (cv, q') then
                    bv := bv.insert (cv, q'); q := q.push (cv, q')
            return (bv, q)
        let seedCrit := fun (roots : Array Nat) (bv : Std.HashSet (Nat × Nat)) (q : Array (Nat × Nat)) =>
          Id.run do
            let mut bv := bv
            let mut q := q
            for v in roots do
              for e in st.out.getD v #[] do
                if !st.clashed.getD e.target false then
                  let cu' := if isActiveB st crit e.target then stCanonOf e.target else e.target
                  if let some q' := step0[e.role]? then
                    if !bv.contains (cu', q') then
                      bv := bv.insert (cu', q'); q := q.push (cu', q')
              for (ρ_in, u') in st.inn.getD v #[] do
                if !st.clashed.getD u' false then
                  let cu' := if isActiveB st crit u' then stCanonOf u' else u'
                  let a := ix.inverse.getD ρ_in ρ_in
                  if let some q' := step0[a]? then
                    if !bv.contains (cu', q') then
                      bv := bv.insert (cu', q'); q := q.push (cu', q')
              for a in st.loops.getD v {} do
                if let some q' := step0[a]? then
                  if !bv.contains (v, q') then
                    bv := bv.insert (v, q'); q := q.push (v, q')
            return (bv, q)
        (bfsVis, queue) := seedActive (rootsByPair.getD pg #[]) bfsVis queue
        (bfsVis, queue) := seedCrit (critRootsByPair.getD pg #[]) bfsVis queue
        -- Also seed active canonical TBox nominal nodes for every state `q'` reachable from `q0` (1+ steps),
        -- so local models reaching an unvisited nominal via a chain-affected role find `(cv, q')` in
        -- `visByPair`. Unsafe states are pruned by the backward-pruning pass below.
        if !activeTBoxCanonNoms.isEmpty then
          let mut stepTargets : Array Nat := #[]
          let mut qSeen : Std.HashSet Nat := {}
          let mut qTodo : Array Nat := #[]
          for (_, q') in auto.stepList.getD q0 #[] do
            if !qSeen.contains q' then
              qSeen := qSeen.insert q'; qTodo := qTodo.push q'; stepTargets := stepTargets.push q'
          let mut qH := 0
          while qH < qTodo.size do
            let qc := qTodo[qH]!; qH := qH + 1
            for (_, q') in auto.stepList.getD qc #[] do
              if !qSeen.contains q' then
                qSeen := qSeen.insert q'; qTodo := qTodo.push q'; stepTargets := stepTargets.push q'
          for v in activeTBoxCanonNoms do
            for q' in stepTargets do
              if (!auto.nullable.getD q' false || (st.labels.getD v {}).contains g) && !bfsVis.contains (v, q') then
                bfsVis := bfsVis.insert (v, q'); queue := queue.push (v, q')
        let mut head := 0
        while head < queue.size do
          let (u, q) := queue[head]!
          head := head + 1
          let stepQ := auto.step.getD q {}
          if stepQ.isEmpty then continue
          for e in st.out.getD u #[] do
            if !st.clashed.getD e.target false then
              let cu' := if isActiveB st crit e.target then stCanonOf e.target else e.target
              if let some q' := stepQ[e.role]? then
                if !bfsVis.contains (cu', q') then
                  bfsVis := bfsVis.insert (cu', q'); queue := queue.push (cu', q')
          if isActiveB st crit u && stCanonOf u == u then
            for w in stNomMembers.getD u #[] do
              for (ρ_in, u') in st.inn.getD w #[] do
                if !st.clashed.getD u' false then
                  let cu' := if isActiveB st crit u' then stCanonOf u' else u'
                  let a := ix.inverse.getD ρ_in ρ_in
                  if let some q' := stepQ[a]? then
                    if !bfsVis.contains (cu', q') then
                      bfsVis := bfsVis.insert (cu', q'); queue := queue.push (cu', q')
          else
            for (ρ_in, u') in st.inn.getD u #[] do
              if !st.clashed.getD u' false then
                let cu' := if isActiveB st crit u' then stCanonOf u' else u'
                let a := ix.inverse.getD ρ_in ρ_in
                if let some q' := stepQ[a]? then
                  if !bfsVis.contains (cu', q') then
                    bfsVis := bfsVis.insert (cu', q'); queue := queue.push (cu', q')
          for a in st.loops.getD u {} do
            if let some q' := stepQ[a]? then
              if !bfsVis.contains (u, q') then
                bfsVis := bfsVis.insert (u, q'); queue := queue.push (u, q')
        -- Restrict to active canonical saturation nodes and backward-prune any state violating `visOk`.
        let mut cand : Std.HashSet (Nat × Nat) := {}
        for (u, q) in bfsVis do
          if isActiveB st crit u && stCanonOf u == u then cand := cand.insert (u, q)
        if cand.isEmpty then continue
        let mut revEdges : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
        let mut bad : Std.HashSet (Nat × Nat) := {}
        let mut badQ : Array (Nat × Nat) := #[]
        for (u, q) in cand do
          let mut ok := !auto.nullable.getD q false || (st.labels.getD u {}).contains g
          let stepQ := auto.step.getD q {}
          if ok && !stepQ.isEmpty then
            for e in st.out.getD u #[] do
              if isActiveB st crit e.target then
                let cu' := stCanonOf e.target
                if let some q' := stepQ[e.role]? then
                  if cand.contains (cu', q') then
                    revEdges := revEdges.alter (cu', q') fun o => some ((o.getD #[]).push (u, q))
                  else ok := false
            for w in stNomMembers.getD u #[] do
              for (ρ_in, u') in st.inn.getD w #[] do
                if isActiveB st crit u' && stCanonOf u' == u' then
                  let a := ix.inverse.getD ρ_in ρ_in
                  if let some q' := stepQ[a]? then
                    if cand.contains (u', q') then
                      revEdges := revEdges.alter (u', q') fun o => some ((o.getD #[]).push (u, q))
                    else ok := false
            for a in st.loops.getD u {} do
              if let some q' := stepQ[a]? then
                if cand.contains (u, q') then
                  revEdges := revEdges.alter (u, q') fun o => some ((o.getD #[]).push (u, q))
                else ok := false
          if !ok && !bad.contains (u, q) then
            bad := bad.insert (u, q); badQ := badQ.push (u, q)
        let mut bh := 0
        while bh < badQ.size do
          let uq := badQ[bh]!
          bh := bh + 1
          for prev in revEdges.getD uq #[] do
            if !bad.contains prev then
              bad := bad.insert prev; badQ := badQ.push prev
        let vis : Std.HashSet (Nat × Nat) :=
          if bad.isEmpty then cand
          else cand.fold (init := {}) fun s uq => if bad.contains uq then s else s.insert uq
        if !vis.isEmpty then
          visByPair := visByPair.insert pg vis
          for (u, q) in vis do
            if u < n then
              visByNode := visByNode.modify u (·.push (ρ', g, q))
  -- Backward BFS for chain-affected antecedent existentials on `st` over exact nominal-collapsed steps.
  let mut reachByRole : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut relStates : Std.HashSet Nat := {}
  let mut accStatesForFiller : Std.HashMap Nat (Array Nat) := {}
  let mut revStepMap : Array (Std.HashMap Nat (Array Nat)) := #[]
  let mut witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat) := {}
  if !chainExistTriples.isEmpty then
    if let some auto := auto? then
      for (k, r, f) in chainExistTriples do
        let q0 := auto.init.getD r 0
        initToChainAntesF := initToChainAntesF.alter (q0, f) fun o => some ((o.getD #[]).push k)
        let rset ← match reachByRole[r]? with
          | some s => pure s
          | none =>
            let reach := autoReachableStates auto q0
            let mut s : Std.HashSet Nat := {}
            for q in reach do
              s := s.insert q; relStates := relStates.insert q
            reachByRole := reachByRole.insert r s
            pure s
        for q in rset do
          if auto.nullable.getD q false then
            accStatesForFiller := accStatesForFiller.alter f fun o =>
              let arr := o.getD #[]
              some (if arr.contains q then arr else arr.push q)
      revStepMap := buildAutoRevStepMap auto
      let mut witQ : Array (Nat × Nat × Nat) := #[]
      for u in [0:n] do
        if !isActiveB st crit u || stCanonOf u != u then continue
        for f in st.labelList.getD u #[] do
          for q in accStatesForFiller.getD f #[] do
            if !(witnessedAt.getD (u, q) {}).contains f then
              witnessedAt := witnessedAt.alter (u, q) fun o => some ((o.getD {}).insert f)
              witQ := witQ.push (u, q, f)
      let mut wh := 0
      while wh < witQ.size do
        let (u', q', f) := witQ[wh]!
        wh := wh + 1
        let rmap := revStepMap.getD q' {}
        if rmap.isEmpty then continue
        for w in stNomMembers.getD u' #[] do
          for (a, u) in st.inn.getD w #[] do
            if isActiveB st crit u && stCanonOf u == u then
              for q in rmap.getD a #[] do
                if !(witnessedAt.getD (u, q) {}).contains f then
                  witnessedAt := witnessedAt.alter (u, q) fun o => some ((o.getD {}).insert f)
                  witQ := witQ.push (u, q, f)
        for e in st.out.getD u' #[] do
          if isActiveB st crit e.target then
            let cu := stCanonOf e.target
            let a := ix.inverse.getD e.role e.role
            for q in rmap.getD a #[] do
              if !(witnessedAt.getD (cu, q) {}).contains f then
                witnessedAt := witnessedAt.alter (cu, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (cu, q, f)
        for a in st.loops.getD u' {} do
          for q in rmap.getD a #[] do
            if !(witnessedAt.getD (u', q) {}).contains f then
              witnessedAt := witnessedAt.alter (u', q) fun o => some ((o.getD {}).insert f)
              witQ := witQ.push (u', q, f)
  let asymIds := (p.chars.asymmetric.filterMap fun r => t.lookupRole (r, false)).toArray
  let disjIds := (p.chars.disjoint.filterMap fun (r, s) => do
    return (← t.lookupRole r, ← t.lookupRole s)).toArray
  let irrefIds := (p.chars.irreflexive.filterMap fun r => t.lookupRole (r, false)).toArray
  let refIds := (p.chars.reflexive.filterMap fun r => t.lookupRole (r, false)).toArray
  let mut selfRoleIds : Array Nat := #[]
  for k in [0:t.concepts.size] do
    if let .self r _ := c.concept k then
      if let some ρ := t.lookupRole r then
        if !selfRoleIds.contains ρ then selfRoleIds := selfRoleIds.push ρ
  let diffIndIds := (p.diffInds.filterMap fun (a, b) => do
    return (← t.lookup (.nom a true), ← t.lookup (.nom b true))).toArray
  let negObjIds := (p.negObjAssertions.filterMap fun (r, a, b) => do
    return (← t.lookupRole (r, false), ← t.lookup (.nom a true), ← t.lookup (.nom b true))).toArray
  return {
    posSet, affSet, auto?, topOpt, hasNonSimpleChar, hasActiveChainAll,
    toldMap, conjByL, disjByArg, existByRole, existByRoleFiller, dualOf, chainExistTriples, selfByRole,
    unsupTBox, dataAnte, tightList, stHasNom, stIsolated,
    stChainAlls, visByPair, visByNode,
    reachByRole, relStates, accStatesForFiller, revStepMap,
    witnessedAt, initToChainAntesF, stCanonArr, stNomMembers,
    asymIds, disjIds, irrefIds, refIds, selfRoleIds,
    stNomUsers, stNoActiveInn, stNomCanOverride, stPredSet, diffIndIds, negObjIds
  }

/-- Helper: check predicate over all `CanonGraphStep`s in `st` from canonical node `u`. -/
private def allStCanonGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u {}) (fun a => f a u) &&
  (st.out.getD u #[]).all (fun e => !isActiveB st crit e.target || f e.role (ctx.stCanonArr.getD e.target e.target)) &&
  (ctx.stNomMembers.getD u #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) p.2))

private theorem allStCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {u : Nat} {f : Nat → Nat → Bool}
    (hcan : ∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v)
    (hmem : ∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList)
    (h : allStCanonGraphSteps c.index st crit ctx u f = true)
    {a u' : Nat} (hstep : CanonGraphStep c st crit u a u') :
    f a u' = true := by
  unfold allStCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have h1 := array_all_sound hout e he
    rw [isActiveB_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1
  · have hwMem : w ∈ (ctx.stNomMembers.getD u #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (ρ_in, u') hin

/-- Helper: check predicate over all `CanonRevGraphStep`s in `st` from canonical node `u'`. -/
private def allStCanonRevGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u' {}) (fun a => f a u') &&
  (ctx.stNomMembers.getD u' #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f p.1 p.2)) &&
  (st.out.getD u' #[]).all (fun e =>
    !isActiveB st crit e.target || f (ix.inverse.getD e.role e.role) (ctx.stCanonArr.getD e.target e.target))

private theorem allStCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {u' : Nat} {f : Nat → Nat → Bool}
    (hcan : ∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v)
    (hmem : ∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList)
    (h : allStCanonRevGraphSteps c.index st crit ctx u' f = true)
    {a u : Nat} (hstep : CanonRevGraphStep c st crit u' a u) :
    f a u = true := by
  unfold allStCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, rfl, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have hwMem : w ∈ (ctx.stNomMembers.getD u' #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (a, u) hin
  · have h1 := array_all_sound hout e he
    rw [isActiveB_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1

/-- One-time executable certificate verifying that `ctx` accurately reflects `(c, st, crit)`
    and that `certifySatClosed c st crit = true`. -/
def certLocalCertCtx (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) : Bool :=
  let t := c.table
  let n := st.rep.size
  let satOk := certifySatClosed c st crit
  let posOk := checkPosSetClosed c ctx.posSet
  let affOk := checkAffSetClosed c ix ctx.affSet
  let autoOk := match ctx.auto? with
    | none => true
    | some auto => certifyRoleAuto c auto
  let topOk :=
    ctx.topOpt == t.lookup .top &&
    parAllRange4 t.concepts.size fun k => ctx.dualOf.getD k none == t.lookup (c.concept k).dual
  let nonSimpleOk := ctx.hasNonSimpleChar ||
    (p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => !ctx.affSet.contains ρ | none => false) &&
     p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => !ctx.affSet.contains ρ | none => false) &&
     p.chars.disjoint.all (fun rs =>
       (match t.lookupRole rs.1 with | some ρ => !ctx.affSet.contains ρ | none => false) &&
       (match t.lookupRole rs.2 with | some ρ => !ctx.affSet.contains ρ | none => false)) &&
     !selfCharAffected c ctx.affSet.contains)
  let toldOk := c.tbox.all fun e => (ctx.toldMap.getD e.1 #[]).contains e.2
  let posMapsOk := allHashSet ctx.posSet fun k =>
    (if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => (ctx.conjByL.getD l #[]).contains (r, k)
      | .disj l r => (ctx.disjByArg.getD l #[]).contains k && (ctx.disjByArg.getD r #[]).contains k
      | .some r f | .min 1 r f =>
        (ctx.existByRole.getD r #[]).contains (f, k) &&
        (ctx.existByRoleFiller.getD (r, f) #[]).contains k &&
        (!ctx.affSet.contains r || ctx.chainExistTriples.contains (k, r, f))
      | _ => true
    else true) &&
    (!(decide (k < t.concepts.size) && isDataConcept (c.concept k)) || ctx.dataAnte.contains k)
  let selfMapOk := allRange t.nodes.size fun k =>
    match t.nodes.getD k .top with
    | .atom (.self r true) =>
      match t.lookupRole r with | some ρ => (ctx.selfByRole.getD ρ #[]).contains k | none => true
    | _ => true
  let unsupOk := c.tbox.all fun e =>
    !isUnsupportedAntecedent t (t.nodes.size + 1) e.1 || ctx.unsupTBox.contains e
  let charsOk :=
    p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => ctx.asymIds.contains ρ | none => true) &&
    p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
      | some a, some b => ctx.disjIds.contains (a, b) | _, _ => true) &&
    p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => ctx.irrefIds.contains ρ | none => true) &&
    p.chars.reflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => ctx.refIds.contains ρ | none => true) &&
    allRange t.concepts.size (fun k => match c.concept k with
      | .self r _ => match t.lookupRole r with | some ρ => ctx.selfRoleIds.contains ρ | none => true
      | _ => true) &&
    p.diffInds.all (fun ab => match t.lookup (.nom ab.1 true), t.lookup (.nom ab.2 true) with
      | some ja, some jb => ctx.diffIndIds.contains (ja, jb) | _, _ => true) &&
    p.negObjAssertions.all (fun rab =>
      match t.lookupRole (rab.1, false), t.lookup (.nom rab.2.1 true), t.lookup (.nom rab.2.2 true) with
      | some ρ, some ja, some jb => ctx.negObjIds.contains (ρ, ja, jb) | _, _, _ => true)
  -- Nominal-collapse table verification (when `ctx.auto?.isSome`).
  let stNomCanonOk := match ctx.auto? with
    | none => true
    | some _ =>
      parAllRange4 n fun v =>
        if !isActiveB st crit v then true
        else
          let r := canonNom c st crit v
          ctx.stCanonArr.getD v v == r &&
          (ctx.stNomMembers.getD r #[]).contains v
  -- Per-node `st` invariants needed for graft checks (O(|active st|), run once).
  let stNodesOk := parAllRange4 n fun v =>
    if !isActiveB st crit v then true
    else
      let ll := st.labelList.getD v #[]
      let nomSync := ctx.stHasNom.getD v false == hasPosNomList c ll
      let isoSync := !ctx.stIsolated.getD v false ||
        ((st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty)
      let innSync := (st.inn.getD v #[]).all fun p =>
        decide (p.2 < n) &&
        let lu := st.labels.getD p.2 {}
        (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
          ctx.affSet.contains r ||
          (ctx.existByRole.getD r #[]).all fun fk => !lu.contains fk.1 || (st.labels.getD v {}).contains fk.2
      let ovSync :=
        (ll.all fun j => match t.nodes.getD j .top with
          | .atom (.nom _ true) =>
            match st.nodeOf[j]? with
            | some r => r == v || (ctx.stNomUsers.getD r #[]).contains v
            | none => true
          | _ => true) &&
        (!ctx.stNoActiveInn.getD v false ||
          (st.inn.getD v #[]).all fun p => p.2 == v || !isActiveB st crit p.2)
      let labelsSync := ll.all fun j =>
        match t.nodes.getD j .top with
        | .max m s d =>
          mergeCandidates c ix st v s d != m || (ctx.tightList.getD v #[]).contains (s, d)
        | .all ρ' g =>
          if !ctx.affSet.contains ρ' then true
          else
            ctx.hasActiveChainAll &&
            match ctx.auto? with
            | none => false
            | some auto =>
              let cv := ctx.stCanonArr.getD v v
              let q0 := auto.init.getD ρ' 0
              let vis := ctx.visByPair.getD (ρ', g) {}
              (ctx.stChainAlls.getD cv #[]).contains (ρ', g) &&
              (!auto.nullable.getD q0 false || (st.labels.getD cv {}).contains g) &&
              ((ctx.stIsolated.getD v false && !ctx.stHasNom.getD v false) ||
               allStCanonGraphSteps ix st crit ctx cv fun a u' =>
                 !(isActiveB st crit u' && ctx.stCanonArr.getD u' u' == u') ||
                 match (auto.step.getD q0 {})[a]? with
                 | some q' => vis.contains (u', q')
                 | none => true)
        | _ => true
      let predSync := rootOkB c ix st crit v || ctx.stPredSet.contains v
      predSync && nomSync && isoSync && innSync && ovSync && labelsSync
  -- Forward-closure verification of `ctx.visByPair` (when `hasActiveChainAll = true`).
  let visOk :=
    if !ctx.hasActiveChainAll then allHashMap ctx.visByPair fun _ _ => false
    else match ctx.auto? with
    | none => false
    | some auto =>
      allHashMap ctx.visByPair fun pg vis =>
        let g := pg.2
        allHashSet vis fun uq =>
          let (u, q) := uq
          isActiveB st crit u &&
          ctx.stCanonArr.getD u u == u &&
          (ctx.visByNode.getD u #[]).contains (pg.1, pg.2, q) &&
          (!auto.nullable.getD q false || (st.labels.getD u {}).contains g) &&
          allStCanonGraphSteps ix st crit ctx u fun a u' =>
            !(isActiveB st crit u' && ctx.stCanonArr.getD u' u' == u') ||
            match (auto.step.getD q {})[a]? with
            | some q' => vis.contains (u', q')
            | none => true
  -- Backward-closure verification of `ctx.witnessedAt` (when `!chainExistTriples.isEmpty`).
  let ceOk :=
    if ctx.chainExistTriples.isEmpty then true
    else match ctx.auto? with
    | none => false
    | some auto =>
      let reachOk := ctx.chainExistTriples.all fun krf =>
        let r := krf.2.1
        let q0 := auto.init.getD r 0
        let rset := ctx.reachByRole.getD r {}
        rset.contains q0 &&
        allHashSet rset fun q =>
          ctx.relStates.contains q &&
          (auto.stepList.getD q #[]).all fun aq => rset.contains aq.2
      let accMapOk := ctx.chainExistTriples.all fun krf =>
        allHashSet (ctx.reachByRole.getD krf.2.1 {}) fun q =>
          !auto.nullable.getD q false || (ctx.accStatesForFiller.getD krf.2.2 #[]).contains q
      let initMapOk := ctx.chainExistTriples.all fun krf =>
        let q0 := auto.init.getD krf.2.1 0
        (ctx.initToChainAntesF.getD (q0, krf.2.2) #[]).contains krf.1
      let revStepOk := allRange auto.numStates fun q =>
        (auto.stepList.getD q #[]).all fun aq =>
          ((ctx.revStepMap.getD aq.2 {}).getD aq.1 #[]).contains q
      let witBaseOk := allRange n fun u =>
        if !isActiveB st crit u || ctx.stCanonArr.getD u u != u then true
        else
          (st.labelList.getD u #[]).all fun f =>
            (ctx.accStatesForFiller.getD f #[]).all fun q =>
              (ctx.witnessedAt.getD (u, q) {}).contains f
      let witStepOk := allHashMap ctx.witnessedAt fun uq fs =>
        allStCanonRevGraphSteps ix st crit ctx uq.1 fun a u =>
          !(isActiveB st crit u && ctx.stCanonArr.getD u u == u) ||
          ((ctx.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
            let dst := ctx.witnessedAt.getD (u, q) {}
            allHashSet fs fun f => dst.contains f
      let witInitOk := allHashMap ctx.witnessedAt fun vq fs =>
        !isActiveB st crit vq.1 ||
        allHashSet fs fun f =>
          (ctx.initToChainAntesF.getD (vq.2, f) #[]).all (st.labels.getD vq.1 {}).contains
      reachOk && accMapOk && initMapOk && revStepOk && witBaseOk && witStepOk && witInitOk
  satOk && posOk && affOk && autoOk && topOk && nonSimpleOk && toldOk && posMapsOk &&
  selfMapOk && unsupOk && charsOk && stNomCanonOk && stNodesOk && visOk && ceOk

/-! ### 4. O(|g|) Local Model Checker (`checkLocalModel`) -/

/-- Collect one qualifying `LocalEdge` per distinct edge group (used for `.min cnt ρ f` with
    multiple non-nominal witness groups). -/
def collectMinWitnesses (seen : List Nat) (okEdge : LocalEdge → Bool) :
    List LocalEdge → List LocalEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains e.group then
      e :: collectMinWitnesses (e.group :: seen) okEdge es
    else
      collectMinWitnesses seen okEdge es

private theorem collectMinWitnesses_spec (okEdge : LocalEdge → Bool) :
    ∀ (l : List LocalEdge) (seen : List Nat),
      let r := collectMinWitnesses seen okEdge l
      (r.map (·.group)).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ e.group ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectMinWitnesses] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectMinWitnesses]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : e.group ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (e.group :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨e', he', hgeq⟩ := List.mem_map.mp hm
        exact (hmem e' he').2.2 (hgeq.symm ▸ List.mem_cons_self ..)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | htl
        · exact ⟨List.mem_cons_self .., hok, hnotS⟩
        · obtain ⟨heEs, hok', hnotIn⟩ := hmem e' htl
          exact ⟨List.mem_cons_of_mem _ heEs, hok', fun hm => hnotIn (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hnd, hmem⟩ := ih seen
      exact ⟨hnd, fun e' he' => let h := hmem e' he'; ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩⟩

/-- Collect one qualifying `LocalEdge` per distinct key (used for `.min cnt ρ f` with
    multiple nominal witnesses distinguished by canonical nominal target). -/
def collectMinNomWitnesses (seen : List Nat) (keyOf : LocalEdge → Nat) (okEdge : LocalEdge → Bool) :
    List LocalEdge → List LocalEdge
  | [] => []
  | e :: es =>
    let k := keyOf e
    if okEdge e && !seen.contains k then
      e :: collectMinNomWitnesses (k :: seen) keyOf okEdge es
    else
      collectMinNomWitnesses seen keyOf okEdge es

private theorem collectMinNomWitnesses_spec (keyOf : LocalEdge → Nat) (okEdge : LocalEdge → Bool) :
    ∀ (l : List LocalEdge) (seen : List Nat),
      let r := collectMinNomWitnesses seen keyOf okEdge l
      (r.map keyOf).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ keyOf e ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectMinNomWitnesses] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectMinNomWitnesses]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : keyOf e ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (keyOf e :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨e', he', hkeq⟩ := List.mem_map.mp hm
        exact (hmem e' he').2.2 (hkeq.symm ▸ List.mem_cons_self ..)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | htl
        · exact ⟨List.mem_cons_self .., hok, hnotS⟩
        · obtain ⟨heEs, hok', hnotIn⟩ := hmem e' htl
          exact ⟨List.mem_cons_of_mem _ heEs, hok', fun hm => hnotIn (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hnd, hmem⟩ := ih seen
      exact ⟨hnd, fun e' he' => let h := hmem e' he'; ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩⟩

/-- Local version of `mergeCandidates` on local node `u < g.rep.size`. -/
def localMergeCandidates (ix : CoreTBox.Index) (st : State) (g : LocalGraph) (u s d : Nat) :
    Nat := Id.run do
  let mut groups : Std.HashMap Nat Nat := {}
  for edge in g.out.getD u #[] do
    let tLab := match edge.target with
      | .localNode u' => g.labels.getD u' {}
      | .satNode v => st.labels.getD v {}
    if (ix.superRoles.getD edge.role #[]).contains s && tLab.contains d then
      groups := groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
  let self := if (g.loops.getD u {}).contains s && (g.labels.getD u {}).contains d then 1 else 0
  return groups.toArray.foldl (fun acc entry => acc + entry.2) self

/-- Local data concepts at node `u < g.rep.size`. -/
def localNodeData (t : Table) (g : LocalGraph) (u : Nat) : List Concept :=
  (g.labelList.getD u #[]).toList.filterMap fun j =>
    (t.concepts[j]?).filter isDataConcept

/-- Single fold step computing the canonical nominal representative of a local node `u`
    in `graftState st g`, represented as a `LocalTarget`. -/
private def localCanonStep (c : CoreTBox p) (st : State) (crit : Array Bool) (g : LocalGraph)
    (acc : Option LocalTarget) (j : Nat) : Option LocalTarget :=
  if decide (j < c.table.concepts.size) then
    match c.concept j with
    | .nom _ true =>
      match st.nodeOf[j]? with
      | some r =>
        let cand? : Option LocalTarget :=
          match overrideLookup g.nomOverrides r with
          | some u_r => if u_r < g.rep.size then some (.localNode u_r) else none
          | none => if isActiveB st crit r && !isDeactivated g r then some (.satNode r) else none
        match cand? with
        | some t =>
          some (match acc with
            | none => t
            | some cur =>
              match cur, t with
              | .satNode r1, .satNode r2 => .satNode (min r1 r2)
              | .satNode r1, .localNode _ => .satNode r1
              | .localNode _, .satNode r2 => .satNode r2
              | .localNode u1, .localNode u2 => .localNode (min u1 u2))
        | none => acc
      | none => acc
    | _ => acc
  else acc

/-- Computable canonical nominal representative of local node `u < g.rep.size` in `graftState st g`. -/
private def localCanon (c : CoreTBox p) (st : State) (crit : Array Bool) (g : LocalGraph) (u : Nat) :
    LocalTarget :=
  ((g.labelList.getD u #[]).foldl (localCanonStep c st crit g) none).getD (.localNode u)

private structure LocalCanonTable where
  canonArr : Array LocalTarget
  members : Array (Array Nat)

private def buildLocalCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool) (g : LocalGraph) :
    LocalCanonTable := Id.run do
  let m := g.rep.size
  let mut cArr : Array LocalTarget := Array.ofFn (n := m) fun i => .localNode i.val
  let mut mems : Array (Array Nat) := Array.replicate m #[]
  for u in [0:m] do
    let cu := localCanon c st crit g u
    cArr := cArr.set! u cu
    if let .localNode u' := cu then
      if u' < m then mems := mems.modify u' (·.push u)
  return { canonArr := cArr, members := mems }

private def targetCanon (ctx : LocalCertCtx) (locTbl : LocalCanonTable) : LocalTarget → LocalTarget
  | .satNode v => .satNode (ctx.stCanonArr.getD v v)
  | .localNode u => locTbl.canonArr.getD u (.localNode u)

/-- Local-side `CanonGraphStep` iterator on canonical local node `u < g.rep.size`. -/
private def allLocalCanonGraphSteps (ix : CoreTBox.Index) (ctx : LocalCertCtx) (g : LocalGraph)
    (locInn : Array (Array (Nat × Nat))) (locTbl : LocalCanonTable) (u : Nat)
    (f : Nat → LocalTarget → Bool) : Bool :=
  allHashSet (g.loops.getD u {}) (fun a => f a (.localNode u)) &&
  (g.out.getD u #[]).all (fun e => f e.role (targetCanon ctx locTbl e.target)) &&
  (locTbl.members.getD u #[]).all (fun w =>
    (locInn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) (.localNode p.2)))

/-- Local-side `CanonRevGraphStep` iterator on canonical local node `u' < g.rep.size`. -/
private def allLocalCanonRevGraphSteps (ix : CoreTBox.Index) (ctx : LocalCertCtx) (g : LocalGraph)
    (locInn : Array (Array (Nat × Nat))) (locTbl : LocalCanonTable) (u' : Nat)
    (f : Nat → LocalTarget → Bool) : Bool :=
  allHashSet (g.loops.getD u' {}) (fun a => f a (.localNode u')) &&
  (locTbl.members.getD u' #[]).all (fun w =>
    (locInn.getD w #[]).all (fun p => f p.1 (.localNode p.2))) &&
  (g.out.getD u' #[]).all (fun e => f (ix.inverse.getD e.role e.role) (targetCanon ctx locTbl e.target))

/-- Untrusted O(|g|) builder for `localAllVis` (chain-universal forward closure on `g`
    over exact nominal-collapsed steps). -/
private def buildLocalAllVis (c : CoreTBox p) (ix : CoreTBox.Index)
    (ctx : LocalCertCtx) (g : LocalGraph) (locInn : Array (Array (Nat × Nat)))
    (locTbl : LocalCanonTable) (auto : RoleAuto) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := Id.run do
  let m := g.rep.size
  let mut queues : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
  let mut visMap : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  let mut touchedPairs : Array (Nat × Nat) := #[]
  let enqueuePair := fun (vm : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)))
      (qm : Std.HashMap (Nat × Nat) (Array (Nat × Nat)))
      (tp : Array (Nat × Nat)) (pg : Nat × Nat) (u' q' : Nat) =>
    if (vm.getD pg {}).contains (u', q') then (vm, qm, tp)
    else
      let tp' := if vm.contains pg then tp else tp.push pg
      (vm.alter pg (fun o => some ((o.getD {}).insert (u', q'))),
       qm.alter pg (fun o => some ((o.getD #[]).push (u', q'))),
       tp')
  let isCanonLoc (u : Nat) : Bool := locTbl.canonArr.getD u (.localNode u) == .localNode u
  for u in [0:m] do
    -- Seed 1: 1-step local canonical successors from local nodes carrying chain-affected `.all ρ' g'`.
    if let .localNode cu := locTbl.canonArr.getD u (.localNode u) then
      for j in g.labelList.getD u #[] do
        if let .all ρ' g' := c.table.nodes.getD j .top then
          if ctx.affSet.contains ρ' then
            let q0 := auto.init.getD ρ' 0
            let step0 := auto.step.getD q0 {}
            if !step0.isEmpty then
              for e in g.out.getD cu #[] do
                if let .localNode u' := targetCanon ctx locTbl e.target then
                  if let some q' := step0[e.role]? then
                    (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u' q'
              for w in locTbl.members.getD cu #[] do
                for (ρ_in, u') in locInn.getD w #[] do
                  if isCanonLoc u' then
                    if let some q' := step0[ix.inverse.getD ρ_in ρ_in]? then
                      (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u' q'
              for a in g.loops.getD cu {} do
                if let some q' := step0[a]? then
                  (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') cu q'
    -- Seed 2: transitions crossing a graft/nominal-collapsed edge into a canonical `.satNode cv`.
    if isCanonLoc u then
      for e in g.out.getD u #[] do
        if let .satNode cv := targetCanon ctx locTbl e.target then
          let a := ix.inverse.getD e.role e.role
          for (ρ', g') in ctx.stChainAlls.getD cv #[] do
            let q0 := auto.init.getD ρ' 0
            if let some q' := (auto.step.getD q0 {})[a]? then
              (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
          for (ρ', g', q) in ctx.visByNode.getD cv #[] do
            if let some q' := (auto.step.getD q {})[a]? then
              (visMap, queues, touchedPairs) := enqueuePair visMap queues touchedPairs (ρ', g') u q'
  if touchedPairs.isEmpty then return {}
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  for pg in touchedPairs do
    let mut vis := visMap.getD pg {}
    visMap := visMap.erase pg
    let mut queue := queues.getD pg #[]
    queues := queues.erase pg
    let mut head := 0
    while head < queue.size do
      let (u, q) := queue[head]!
      head := head + 1
      let stepQ := auto.step.getD q {}
      if stepQ.isEmpty then continue
      for e in g.out.getD u #[] do
        if let .localNode u' := targetCanon ctx locTbl e.target then
          if let some q' := stepQ[e.role]? then
            if !vis.contains (u', q') then
              vis := vis.insert (u', q'); queue := queue.push (u', q')
      for w in locTbl.members.getD u #[] do
        for (ρ_in, u') in locInn.getD w #[] do
          if isCanonLoc u' then
            if let some q' := stepQ[ix.inverse.getD ρ_in ρ_in]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in g.loops.getD u {} do
        if let some q' := stepQ[a]? then
          if !vis.contains (u, q') then
            vis := vis.insert (u, q'); queue := queue.push (u, q')
    if !vis.isEmpty then out := out.insert pg vis
  return out

/-- Untrusted O(|g|) builder for local chain-existential backward-closure map
    `locWit` extending `ctx.witnessedAt` on `g` over exact nominal-collapsed steps. -/
private def buildLocalChainExist (ix : CoreTBox.Index)
    (ctx : LocalCertCtx) (g : LocalGraph) (locInn : Array (Array (Nat × Nat)))
    (locTbl : LocalCanonTable) (auto : RoleAuto) :
    Std.HashMap (Nat × Nat) (Std.HashSet Nat) := Id.run do
  let m := g.rep.size
  let isCanonLoc (u : Nat) : Bool := locTbl.canonArr.getD u (.localNode u) == .localNode u
  let mut locWit : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut witQ : Array (Nat × Nat × Nat) := #[]
  -- Local filler seeds (at canonical local nodes only).
  for u in [0:m] do
    if !isCanonLoc u then continue
    for f in g.labelList.getD u #[] do
      for q in ctx.accStatesForFiller.getD f #[] do
        if !(locWit.getD (u, q) {}).contains f then
          locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
          witQ := witQ.push (u, q, f)
  -- Graft seeds: `CanonRevGraphStep cv role (n + u)` propagates `ctx.witnessedAt[(cv, q')]` to `(u, q)`.
  for u in [0:m] do
    if !isCanonLoc u then continue
    for e in g.out.getD u #[] do
      if let .satNode cv := targetCanon ctx locTbl e.target then
        for q in ctx.relStates do
          if let some q' := (auto.step.getD q {})[e.role]? then
            for f in ctx.witnessedAt.getD (cv, q') {} do
              if !(locWit.getD (u, q) {}).contains f then
                locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
                witQ := witQ.push (u, q, f)
  -- Local backward BFS for `locWit`.
  let mut wh := 0
  while wh < witQ.size do
    let (u', q', f) := witQ[wh]!
    wh := wh + 1
    let rmap := ctx.revStepMap.getD q' {}
    if rmap.isEmpty then continue
    for w in locTbl.members.getD u' #[] do
      for (a, u) in locInn.getD w #[] do
        if isCanonLoc u then
          for q in rmap.getD a #[] do
            if !(locWit.getD (u, q) {}).contains f then
              locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
              witQ := witQ.push (u, q, f)
    for e in g.out.getD u' #[] do
      if let .localNode u := targetCanon ctx locTbl e.target then
        let a := ix.inverse.getD e.role e.role
        for q in rmap.getD a #[] do
          if !(locWit.getD (u, q) {}).contains f then
            locWit := locWit.alter (u, q) fun o => some ((o.getD {}).insert f)
            witQ := witQ.push (u, q, f)
    for a in g.loops.getD u' {} do
      for q in rmap.getD a #[] do
        if !(locWit.getD (u', q) {}).contains f then
          locWit := locWit.alter (u', q) fun o => some ((o.getD {}).insert f)
          witQ := witQ.push (u', q, f)
  return locWit

private def buildLocalInn (g : LocalGraph) : Array (Array (Nat × Nat)) := Id.run do
  let m := g.rep.size
  let mut inn : Array (Array (Nat × Nat)) := Array.replicate m #[]
  for u in [0:m] do
    for e in g.out.getD u #[] do
      if let .localNode u' := e.target then
        if u' < m then inn := inn.modify u' (·.push (e.role, u))
  return inn

private def buildLocalTight (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (g : LocalGraph) :
    Array (Array (Nat × Nat)) := Id.run do
  let m := g.rep.size
  let mut out : Array (Array (Nat × Nat)) := Array.replicate m #[]
  for u in [0:m] do
    let mut ts : Array (Nat × Nat) := #[]
    for j in g.labelList.getD u #[] do
      if let .max cnt s d := c.table.nodes.getD j .top then
        if localMergeCandidates ix st g u s d == cnt then ts := ts.push (s, d)
    if !ts.isEmpty then out := out.set! u ts
  return out

private def checkExistFast (ctx : LocalCertCtx) (r : Nat)
    (srcLL : Array Nat) (srcLab : Std.HashSet Nat) (dstLab : Std.HashSet Nat) : Bool :=
  let exR := ctx.existByRole.getD r #[]
  if exR.isEmpty then true
  else if srcLL.size < exR.size then
    srcLL.all fun f => (ctx.existByRoleFiller.getD (r, f) #[]).all dstLab.contains
  else
    exR.all fun fk => !srcLab.contains fk.1 || dstLab.contains fk.2

private theorem checkExistFast_sound {ctx : LocalCertCtx} {r f k : Nat}
    {srcLL : Array Nat} {srcLab dstLab : Std.HashSet Nat}
    (hchk : checkExistFast ctx r srcLL srcLab dstLab = true)
    (hiff : ∀ j, j ∈ srcLL.toList ↔ j ∈ srcLab)
    (hfk : (f, k) ∈ (ctx.existByRole.getD r #[]).toList)
    (hfkF : k ∈ (ctx.existByRoleFiller.getD (r, f) #[]).toList)
    (hf : f ∈ srcLab) : k ∈ dstLab := by
  unfold checkExistFast at hchk
  dsimp only at hchk
  have hne : (ctx.existByRole.getD r #[]).isEmpty = false := by
    cases he : (ctx.existByRole.getD r #[]).isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp he] at hfk; simp at hfk
  rw [hne, ite_eq_right (by decide)] at hchk
  by_cases hlt : srcLL.size < (ctx.existByRole.getD r #[]).size
  · rw [ite_eq_left hlt] at hchk
    have hfLL : f ∈ srcLL.toList := (hiff f).mpr hf
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound (array_all_sound hchk f hfLL) k hfkF)
  · rw [ite_eq_right hlt] at hchk
    have h1 := array_all_sound hchk (f, k) hfk
    rw [Std.HashSet.contains_iff_mem.mpr hf, Bool.not_true, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1

private def checkLabSubLL (lab : Std.HashSet Nat) (ll : Array Nat) : Bool :=
  if ll.size ≤ 16 then
    allHashSet lab ll.contains
  else
    let llSet : Std.HashSet Nat := ll.foldl (fun s j => s.insert j) {}
    allHashSet lab llSet.contains

private theorem contains_foldl_insert_nat_lm (arr : Array Nat)
    (init : Std.HashSet Nat) (x : Nat) :
    (arr.foldl (fun s p => s.insert p) init).contains x = true →
    init.contains x = true ∨ x ∈ arr.toList := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing init with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (init.insert hd) h with h1 | h2
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hhd | hinit
      · have heq := beq_iff_eq.mp hhd
        subst heq
        exact Or.inr List.mem_cons_self
      · exact Or.inl hinit
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem checkLabSubLL_sound {lab : Std.HashSet Nat} {ll : Array Nat}
    (h : checkLabSubLL lab ll = true) (j : Nat) (hj : j ∈ lab) : j ∈ ll.toList := by
  unfold checkLabSubLL at h
  by_cases hsz : ll.size ≤ 16
  · rw [ite_eq_left hsz] at h
    exact mem_of_contains_array (allHashSet_sound h j hj)
  · rw [ite_eq_right hsz] at h
    rcases contains_foldl_insert_nat_lm ll {} j (allHashSet_sound h j hj) with hnil | hmem
    · simp at hnil
    · exact hmem

private def buildLocInnSets (locInn : Array (Array (Nat × Nat))) :
    Array (Option (Std.HashSet (Nat × Nat))) :=
  locInn.map fun arr =>
    if arr.size ≤ 16 then none
    else some (arr.foldl (fun s p => s.insert p) {})

private theorem contains_foldl_insert_pair_lm (arr : Array (Nat × Nat))
    (init : Std.HashSet (Nat × Nat)) (x : Nat × Nat) :
    (arr.foldl (fun s p => s.insert p) init).contains x = true →
    init.contains x = true ∨ x ∈ arr.toList := by
  rw [← Array.foldl_toList]
  induction arr.toList generalizing init with
  | nil => intro h; exact Or.inl h
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (init.insert hd) h with h1 | h2
    · rw [Std.HashSet.contains_insert] at h1
      rcases Bool.or_eq_true_iff.mp h1 with hhd | hinit
      · have heq := beq_iff_eq.mp hhd
        subst heq
        exact Or.inr List.mem_cons_self
      · exact Or.inl hinit
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem checkLocInnMem_sound {locInn : Array (Array (Nat × Nat))} {u' : Nat} {x : Nat × Nat}
    (h : (match (buildLocInnSets locInn).getD u' none with
      | some s => s.contains x
      | none => (locInn.getD u' #[]).contains x) = true) :
    x ∈ (locInn.getD u' #[]).toList := by
  by_cases hlt : u' < locInn.size
  · have hltM : u' < (buildLocInnSets locInn).size := by
      simp [buildLocInnSets, hlt]
    have hgetM : (buildLocInnSets locInn).getD u' none =
        if (locInn[u']).size ≤ 16 then none else some ((locInn[u']).foldl (fun s p => s.insert p) {}) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltM]
      simp [buildLocInnSets]
    have hgetI : locInn.getD u' #[] = locInn[u'] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]; rfl
    rw [hgetM, hgetI] at h
    rw [hgetI]
    by_cases hsz : (locInn[u']).size ≤ 16
    · rw [ite_eq_left hsz] at h
      exact mem_of_contains_array h
    · rw [ite_eq_right hsz] at h
      rcases contains_foldl_insert_pair_lm (locInn[u']) {} x h with hnil | hmem
      · simp at hnil
      · exact hmem
  · have hgeM : ¬ (u' < (buildLocInnSets locInn).size) := by
      simp [buildLocInnSets, hlt]
    have hgetM : (buildLocInnSets locInn).getD u' none = none := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [hgetM] at h
    exact mem_of_contains_array h

/-- Local node `u` can serve as the root of the unravelling: always when predecessor witnessing is
    disabled (`allowPred = false`, e.g. shared multi-root models); otherwise the query root `0` (where
    `checkLocalModel` never uses it) or a node without incoming local edges. -/
def localRootOk (allowPred : Bool) (st : State) (g : LocalGraph) (u : Nat) : Bool :=
  !allowPred || u == 0 || g.out.all fun es => es.all fun e => resolveTarget st.rep.size e.target != st.rep.size + u

/-- Executable O(|g|) verifier certifying that `g` grafted onto `(st, crit)` yields a
    `SatClosed` completion graph and therefore a model of `p` realizing `g.labels[0]`. -/
def checkLocalModel (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (ctx : LocalCertCtx) (g : LocalGraph) (allowPred : Bool := true) : Bool :=
  let t := c.table
  let m := g.rep.size
  if m == 0 then false
  else
    -- Saturation nodes that may rely on predecessor witnessing keep it in the grafted graph:
    -- no local edge enters them and some active saturation predecessor stays active.
    let predOk := allHashSet ctx.stPredSet fun v =>
      isDeactivated g v ||
      ((g.out.all fun es => es.all fun e => resolveTarget st.rep.size e.target != v) &&
       (st.inn.getD v #[]).any fun q => isActiveB st crit q.2 && !isDeactivated g q.2)
    let sizesOk :=
      g.labels.size == m && g.labelList.size == m && g.out.size == m && g.loops.size == m && predOk
    -- Build local incoming edges (`locInn[u']` = all `(e.role, u)` with `e.target = .localNode u'`).
    let locInn := buildLocalInn g
    let locInnSets := buildLocInnSets locInn
    -- Verify `locInn` contains every local-to-local edge (and only valid local edges).
    let locInnOk :=
      parAllRange4 m (fun u =>
        (g.out.getD u #[]).all fun e => match e.target with
          | .localNode u' => decide (u' < m) &&
            match locInnSets.getD u' none with
            | some s => s.contains (e.role, u)
            | none => (locInn.getD u' #[]).contains (e.role, u)
          | .satNode v => isActiveB st crit v && !isDeactivated g v) &&
      parAllRange4 m (fun u' =>
        (locInn.getD u' #[]).all fun rp =>
          decide (rp.2 < m) &&
          (g.out.getD rp.2 #[]).any fun e => e.role == rp.1 && e.target == .localNode u')
    let targetLabels (tgt : LocalTarget) : Std.HashSet Nat := match tgt with
      | .localNode u' => g.labels.getD u' {}
      | .satNode v => st.labels.getD v {}
    let targetLabelList (tgt : LocalTarget) : Array Nat := match tgt with
      | .localNode u' => g.labelList.getD u' #[]
      | .satNode v => st.labelList.getD v #[]
    let nomOvOk :=
      (g.nomDeact.all fun v =>
        isActiveB st crit v &&
        ((st.inn.getD v #[]).all fun p => p.2 == v || !isActiveB st crit p.2 || isDeactivated g p.2) &&
        !isPosNomConcept c (st.rep.getD v 0)) &&
      (g.nomOverrides.all fun ru =>
        let (r, u) := ru
        isActiveB st crit r &&
        ((st.inn.getD r #[]).all fun p => p.2 == r || !isActiveB st crit p.2 || isDeactivated g p.2) &&
        (ctx.stNomUsers.getD r #[]).all (isDeactivated g) &&
        decide (u < m) &&
        g.rep.getD u 0 == st.rep.getD r 0 &&
        (st.labelList.getD r #[]).all (g.labels.getD u {}).contains &&
        (ctx.diffIndIds.all fun ab =>
          !((g.labels.getD u {}).contains ab.1 && (g.labels.getD u {}).contains ab.2)) &&
        (ctx.negObjIds.all fun rja =>
          let (ρ, ja, jb) := rja
          (!(g.labels.getD u {}).contains ja || (
            !((g.loops.getD u {}).contains ρ && (g.labels.getD u {}).contains jb) &&
            (g.out.getD u #[]).all fun e =>
              !((ix.superRoles.getD e.role #[]).contains ρ && (targetLabels e.target).contains jb))) &&
          (!(g.labels.getD u {}).contains jb ||
            (g.out.getD u #[]).all fun e =>
              !((ix.superRoles.getD e.role #[]).contains (ix.inverse.getD ρ ρ) && (targetLabels e.target).contains ja))))
    let targetHasNom (tgt : LocalTarget) : Bool := match tgt with
      | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
      | .satNode v => ctx.stHasNom.getD v false
    let decidedAt (lab : Std.HashSet Nat) (d : Nat) : Bool :=
      lab.contains d || match ctx.dualOf.getD d none with
        | some nd => lab.contains nd
        | none => false
    -- Local nominal-collapse table (when `ctx.auto?.isSome`).
    let locTbl : LocalCanonTable := match ctx.auto? with
      | some _ => buildLocalCanonTable c st crit g
      | none => { canonArr := #[], members := #[] }
    let locCanonOk := match ctx.auto? with
      | none => true
      | some _ =>
        parAllRange4 m fun u =>
          let cu := localCanon c st crit g u
          locTbl.canonArr.getD u (.localNode u) == cu &&
          match cu with
          | .localNode u' => decide (u' < m) && (locTbl.members.getD u' #[]).contains u
          | .satNode r => isActiveB st crit r && !isDeactivated g r
    -- Local tight `.max` bounds for `maxTightParent` across local edges.
    let locTight := buildLocalTight c ix st g
    -- Chain-universal check (strictly O(|g|) via indexed `ctx.stChainAlls` and `ctx.visByNode`).
    let locAllVis : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) :=
      match ctx.auto? with
      | some auto => buildLocalAllVis c ix ctx g locInn locTbl auto
      | none => {}
    let chainAllOk :=
      match ctx.auto? with
      | none => true
      | some auto =>
        -- 1. Every `(u, q) ∈ locAllVis[(ρ', g')]` is locally closed and respects `ctx.visByPair` across graft edges.
        let locVisOk := allHashMap locAllVis fun pg lvis =>
          let stVis := ctx.visByPair.getD pg {}
          let g' := pg.2
          allHashSet lvis fun uq =>
            let (u, q) := uq
            decide (u < m) &&
            (!auto.nullable.getD q false || (g.labels.getD u {}).contains g') &&
            allLocalCanonGraphSteps ix ctx g locInn locTbl u fun a tgt =>
              match (auto.step.getD q {})[a]? with
              | none => true
              | some q' => match tgt with
                | .localNode u' =>
                  locTbl.canonArr.getD u' (.localNode u') != .localNode u' || lvis.contains (u', q')
                | .satNode cv => stVis.contains (cv, q')
        -- 2. Every graft/collapsed edge `(u, role, tgt)` with `targetCanon tgt = .satNode cv`
        --    checks `ctx.stChainAlls[cv]` and `ctx.visByNode[cv]`.
        let graftStepOk := parAllRange4 m fun u =>
          if locTbl.canonArr.getD u (.localNode u) != .localNode u then true
          else
            (g.out.getD u #[]).all fun e => match targetCanon ctx locTbl e.target with
              | .localNode _ => true
              | .satNode cv =>
                let a := ix.inverse.getD e.role e.role
                let vAllOk := (ctx.stChainAlls.getD cv #[]).all fun pg =>
                  let (ρ', _) := pg
                  let q0 := auto.init.getD ρ' 0
                  let lvis := locAllVis.getD pg {}
                  match (auto.step.getD q0 {})[a]? with
                  | none => true
                  | some q' => lvis.contains (u, q')
                let visStepOk := (ctx.visByNode.getD cv #[]).all fun pgq =>
                  let (ρ', g', q) := pgq
                  match (auto.step.getD q {})[a]? with
                  | none => true
                  | some q' => (locAllVis.getD (ρ', g') {}).contains (u, q')
                vAllOk && visStepOk
        locVisOk && graftStepOk
    -- Chain-existential check (only runs when `!ctx.chainExistTriples.isEmpty`).
    let chainExistOk :=
      if ctx.chainExistTriples.isEmpty then true
      else match ctx.auto? with
      | none => false
      | some auto =>
        let locWit := buildLocalChainExist ix ctx g locInn locTbl auto
        let baseOk := allRange m fun u =>
          if locTbl.canonArr.getD u (.localNode u) != .localNode u then true
          else
            (g.labelList.getD u #[]).all fun f =>
              (ctx.accStatesForFiller.getD f #[]).all fun q =>
                (locWit.getD (u, q) {}).contains f
        let graftInOk := allRange m fun u =>
          if locTbl.canonArr.getD u (.localNode u) != .localNode u then true
          else
            (g.out.getD u #[]).all fun e => match targetCanon ctx locTbl e.target with
              | .localNode _ => true
              | .satNode cv =>
                allHashSet ctx.relStates fun q =>
                  match (auto.step.getD q {})[e.role]? with
                  | none => true
                  | some q' =>
                    allHashSet (ctx.witnessedAt.getD (cv, q') {}) fun f =>
                      (locWit.getD (u, q) {}).contains f
        let locWitStepOk := allHashMap locWit fun uq fs =>
          allLocalCanonRevGraphSteps ix ctx g locInn locTbl uq.1 fun a tgt =>
            match tgt with
            | .localNode u =>
              locTbl.canonArr.getD u (.localNode u) != .localNode u ||
              ((ctx.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
                let dst := locWit.getD (u, q) {}
                allHashSet fs fun f => dst.contains f
            | .satNode cv =>
              ((ctx.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
                let dst := ctx.witnessedAt.getD (cv, q) {}
                allHashSet fs fun f => dst.contains f
        let locWitInitOk := allHashMap locWit fun uq fs =>
          !decide (uq.1 < m) ||
          allHashSet fs fun f =>
            (ctx.initToChainAntesF.getD (uq.2, f) #[]).all (g.labels.getD uq.1 {}).contains
        baseOk && graftInOk && locWitStepOk && locWitInitOk
    -- Per-node local closure checks on `0 .. m-1` (4-way parallel for large shared models).
    let nodesOk := parAllRange4 m fun u =>
      let lab := g.labels.getD u {}
      let ll := g.labelList.getD u #[]
      let edges := g.out.getD u #[]
      let inc := locInn.getD u #[]
      let loops := g.loops.getD u {}
      let uHasNom := hasPosNomList c ll
      -- 1. Label sync, rep, top
      let syncOk :=
        ll.all (fun j => lab.contains j && decide (j < t.concepts.size)) &&
        checkLabSubLL lab ll &&
        lab.contains (g.rep.getD u 0) &&
        match ctx.topOpt with | some j => lab.contains j | none => true
      -- 2. Edges & groups & graft obligations on `.satNode v`
      let edgesOk :=
        edges.all (fun e =>
          decide (e.role < t.roles.size) && decide (e.count ≥ 1) &&
          (targetLabels e.target).contains e.filler &&
          (!targetHasNom e.target || decide (e.count ≤ 1)) &&
          -- Non-simple char: forbid edges if any char role is non-simple
          (!ctx.hasNonSimpleChar) &&
          -- Graft-specific checks on `.satNode v`
          match e.target with
          | .localNode _ => true
          | .satNode v =>
            let invR := ix.inverse.getD e.role e.role
            let invSups := ix.superRoles.getD invR #[]
            -- `allClosedInn` + `nomCoLe` on `v` for the new incoming edge `(e.role, n + u)`
            (st.labelList.getD v #[]).all (fun j => match t.nodes.getD j .top with
              | .all ρ' g' => !invSups.contains ρ' || lab.contains g'
              | .max _ s _ => !ctx.stHasNom.getD v false || !invSups.contains s
              | _ => true) &&
            -- `tboxExist` (non-affected `inn` disjunct) on `v`
            invSups.all (fun r =>
              ctx.affSet.contains r ||
              checkExistFast ctx r ll lab (st.labels.getD v {})) &&
            -- `maxTightParent` on `v`
            (ctx.tightList.getD v #[]).all (fun sd =>
              !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD sd.1 sd.1) ||
              (!lab.contains sd.2 && match ctx.dualOf.getD sd.2 none with
                | some nd => lab.contains nd | none => false))) &&
        -- `groupTargetEq`
        edges.all (fun e₁ => edges.all fun e₂ =>
          e₁.group != e₂.group || e₁.target == e₂.target) &&
        -- `maxTightParent` on local targets
        edges.all (fun e => match e.target with
          | .satNode _ => true
          | .localNode u' =>
            (locTight.getD u' #[]).all fun sd =>
              !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD sd.1 sd.1) ||
              (!lab.contains sd.2 && match ctx.dualOf.getD sd.2 none with
                | some nd => lab.contains nd | none => false))
      -- 3. Loops & role characteristics
      let loopsOk :=
        (!ctx.hasNonSimpleChar || (edges.isEmpty && inc.isEmpty && loops.isEmpty)) &&
        allHashSet loops (fun ρ =>
          decide (ρ < t.roles.size) &&
          (ix.superRoles.getD ρ #[]).all loops.contains &&
          loops.contains (ix.inverse.getD ρ ρ)) &&
        ctx.refIds.all loops.contains &&
        ctx.irrefIds.all (fun ρ => !loops.contains ρ) &&
        ctx.asymIds.all (fun ρ => !loops.contains ρ) &&
        ctx.disjIds.all (fun ab => !(loops.contains ab.1 && loops.contains ab.2)) &&
        edges.all (fun e =>
          let sup := ix.superRoles.getD e.role #[]
          let asymOk := ctx.asymIds.all fun ρ =>
            !(sup.contains ρ && sup.contains (ix.inverse.getD ρ ρ))
          let disjOk := ctx.disjIds.all fun ab =>
            !(sup.contains ab.1 && sup.contains ab.2) &&
            !(sup.contains (ix.inverse.getD ab.1 ab.1) && sup.contains (ix.inverse.getD ab.2 ab.2))
          let nomCharOk := !(targetHasNom e.target || (uHasNom && match e.target with | .satNode _ => true | .localNode _ => false)) || (
            ctx.asymIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)) &&
            ctx.disjIds.all (fun ab =>
              !sup.contains ab.1 && !sup.contains ab.2 &&
              !sup.contains (ix.inverse.getD ab.1 ab.1) && !sup.contains (ix.inverse.getD ab.2 ab.2)) &&
            ctx.irrefIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)) &&
            ctx.selfRoleIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)))
          asymOk && disjOk && nomCharOk) &&
        edges.all (fun e₁ => edges.all fun e₂ =>
          e₁.group != e₂.group || e₁ == e₂ || (
            let s1 := ix.superRoles.getD e₁.role #[]
            let s2 := ix.superRoles.getD e₂.role #[]
            ctx.asymIds.all (fun ρ => !(s1.contains ρ && s2.contains (ix.inverse.getD ρ ρ))) &&
            ctx.disjIds.all (fun ab =>
              !(s1.contains ab.1 && s2.contains ab.2) &&
              !(s1.contains (ix.inverse.getD ab.1 ab.1) && s2.contains (ix.inverse.getD ab.2 ab.2)))))
      -- 4. Label-expansion closure + nominals + max bounds + chain universals
      let labelsOk := ll.all fun j =>
        let notBot := match c.concept j with | .bottom => false | _ => true
        let noComp := match ctx.dualOf.getD j none with
          | some k => !lab.contains k | none => true
        let nodeOk := match t.nodes.getD j .top with
          | .conj l r => lab.contains l && lab.contains r
          | .disj l r =>
            labeledAlternative t lab t.nodes.size l || labeledAlternative t lab t.nodes.size r
          | .some ρ f =>
            (loops.contains ρ && lab.contains f) ||
            (edges.any fun e => (ix.superRoles.getD e.role #[]).contains ρ && (targetLabels e.target).contains f) ||
            -- Predecessor witnessing (`PredSome`): every local parent carries `f` via `ρ'⁻ ⊑ ρ`
            (allowPred && u != 0 && !uHasNom && !inc.isEmpty && inc.all fun p =>
              (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ && (g.labels.getD p.2 {}).contains f)
          | .min cnt ρ f =>
            if cnt == 0 then true
            else
              (cnt == 1 && loops.contains ρ && lab.contains f) ||
              (cnt == 1 && edges.any fun e =>
                (ix.superRoles.getD e.role #[]).contains ρ && (targetLabels e.target).contains f) ||
              edges.any (fun e => e.role == ρ && e.filler == f && decide (e.count ≥ cnt)) ||
              decide ((collectMinWitnesses [] (fun e =>
                !targetHasNom e.target &&
                (ix.superRoles.getD e.role #[]).contains ρ &&
                (targetLabels e.target).contains f) edges.toList).foldl (fun acc e => acc + e.count) 0 +
                (collectMinNomWitnesses [] (fun e => match e.target with
                  | .localNode u' => resolveTarget st.rep.size (localCanon c st crit g u')
                  | .satNode v' => canonNom c st crit v') (fun e =>
                targetHasNom e.target &&
                (ix.superRoles.getD e.role #[]).contains ρ &&
                (targetLabels e.target).contains f) edges.toList).length ≥ cnt) ||
              -- Predecessor witnessing (`PredMin`): the parent plus `cnt - 1` copies of one edge
              (allowPred && u != 0 && !uHasNom && !inc.isEmpty &&
                inc.all (fun p =>
                  (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ && (g.labels.getD p.2 {}).contains f) &&
                (decide (cnt ≤ 1) || edges.any fun e =>
                  !targetHasNom e.target && (ix.superRoles.getD e.role #[]).contains ρ &&
                  (targetLabels e.target).contains f && decide (cnt ≤ e.count + 1)))
          | .all ρ' g' =>
            (!loops.contains ρ' || lab.contains g') &&
            edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains ρ' ||
              labeledAlternative t (targetLabels e.target) t.nodes.size g') &&
            inc.all (fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ' || (g.labels.getD p.2 {}).contains g') &&
            (!ctx.affSet.contains ρ' ||
              (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
              match ctx.auto? with
              | none => false
              | some auto =>
                match locTbl.canonArr.getD u (.localNode u) with
                | .satNode _ => true
                | .localNode cu =>
                  let q0 := auto.init.getD ρ' 0
                  let lvis := locAllVis.getD (ρ', g') {}
                  let stVis := ctx.visByPair.getD (ρ', g') {}
                  (!auto.nullable.getD q0 false || (g.labels.getD cu {}).contains g') &&
                  allLocalCanonGraphSteps ix ctx g locInn locTbl cu fun a tgt =>
                    match (auto.step.getD q0 {})[a]? with
                    | none => true
                    | some q' => match tgt with
                      | .localNode u' =>
                        locTbl.canonArr.getD u' (.localNode u') != .localNode u' || lvis.contains (u', q')
                      | .satNode cv => stVis.contains (cv, q'))
          | .max cnt s d =>
            decide (s < t.roles.size) &&
            !ctx.affSet.contains s &&
            decide (localMergeCandidates ix st g u s d ≤ cnt) &&
            (!loops.contains s || decidedAt lab d) &&
            edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains s || decidedAt (targetLabels e.target) d) &&
            (localMergeCandidates ix st g u s d != cnt || (locTight.getD u #[]).contains (s, d)) &&
            (!uHasNom || (
              inc.all (fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s) &&
              allHashSet loops (fun ρ => !(ix.superRoles.getD ρ #[]).contains s) &&
              decide (edges.foldl (fun acc e => if (ix.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ cnt)))
          | .atom (.self r true) =>
            match t.lookupRole r with | some ρ => loops.contains ρ | none => true
          | .atom (.self r false) =>
            match t.lookupRole r with | some ρ => !ctx.affSet.contains ρ && !loops.contains ρ | none => false
          | .atom (.nom _ true) =>
            match st.nodeOf[j]? with
            | some r =>
              match overrideLookup g.nomOverrides r with
              | some u_r =>
                decide (u_r < m) &&
                (u == u_r || (ll.all (g.labels.getD u_r {}).contains &&
                              (g.labelList.getD u_r #[]).all lab.contains))
              | none =>
                isActiveB st crit r &&
                ll.all (st.labels.getD r {}).contains &&
                (st.labelList.getD r #[]).all lab.contains
            | none => false
          | .atom (.nom a false) =>
            match t.lookup (.nom a true) with
            | some jpos => match st.nodeOf[jpos]? with
              | some r => match overrideLookup g.nomOverrides r with
                | some u_r => decide (u_r < m)
                | none => isActiveB st crit r
              | none => false
            | none => false
          | .atom (.dataSome ..) | .atom (.dataAll ..) | .atom (.dataValue ..)
          | .atom (.dataMin ..) | .atom (.dataMax ..) => true
          | .atom _ => false
          | _ => true
        notBot && noComp && nodeOk
      -- 5. Data CSP & positive data antecedents
      let ds := localNodeData t g u
      let dataOk :=
        if ds.isEmpty then true
        else
          let csp := mkSubjectsDataCSP p [(0, ds)] []
          let solO := solveDataCSP csp
          let sol := solO.getD []
          csp.isSROIQD && solO.isSome &&
          ctx.dataAnte.all fun k =>
            lab.contains k || dataSolRefutes (c.concept k) sol ||
            ds.all fun d => match dataLower d with
              | none => true
              | some low => dataImplies p low (c.concept k) == some false
      -- 6. TBox antecedent closure on `u`
      let tboxOk :=
        ll.all (fun a =>
          (ctx.toldMap.getD a #[]).all lab.contains &&
          (ctx.conjByL.getD a #[]).all (fun rk => !lab.contains rk.1 || lab.contains rk.2) &&
          (ctx.disjByArg.getD a #[]).all lab.contains) &&
        allHashSet loops (fun ρ =>
          (ctx.selfByRole.getD ρ #[]).all lab.contains &&
          (ix.superRoles.getD ρ #[]).all fun r =>
            checkExistFast ctx r ll lab lab) &&
        edges.all (fun e =>
          let lw := targetLabels e.target
          let lwLL := targetLabelList e.target
          (ix.superRoles.getD e.role #[]).all fun r =>
            checkExistFast ctx r lwLL lw lab) &&
        inc.all (fun p =>
          let lu := g.labels.getD p.2 {}
          let luLL := g.labelList.getD p.2 #[]
          (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
            ctx.affSet.contains r ||
            checkExistFast ctx r luLL lu lab) &&
        ctx.unsupTBox.all (fun e => lab.contains e.2 || conjRefutedLocalD c ctx.dualOf lab (t.nodes.size + 1) e.1)
      syncOk && edgesOk && loopsOk && labelsOk && dataOk && tboxOk
    sizesOk && nomOvOk && locInnOk && locCanonOk && chainAllOk && chainExistOk && nodesOk

/-! ### 5. Soundness Proof (`checkLocalModel_satClosed` & `checkLocalModel_sound`) -/

private theorem forIn_list_yield_id {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun x acc => pure (ForInStep.yield (f x acc))) = l.foldl (fun acc x => f x acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons]
    exact ih (f a init)

private theorem mergeCandidates_eq_foldl (c : CoreTBox p) (st : State) (v s d : Nat) :
    mergeCandidates c c.index st v s d =
      ((st.out.getD v #[]).toList.foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups).toArray.foldl (fun n entry => n + entry.2)
        (if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0) := by
  unfold mergeCandidates
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [← Array.forIn_toList]
  have hite : (fun (edge : WitnessEdge) (__s : Std.HashMap Nat Nat) =>
      if ((c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d) = true then
        ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
      else ForInStep.yield __s) =
    (fun edge __s => pure (f := Id) (ForInStep.yield
      (if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
        __s.alter edge.group (fun old => some (max edge.count (old.getD 0)))
      else __s))) := by
    funext edge __s; split <;> rfl
  rw [hite, forIn_list_yield_id]

private theorem localMergeCandidates_eq_foldl (ix : CoreTBox.Index) (st : State) (g : LocalGraph) (u s d : Nat) :
    localMergeCandidates ix st g u s d =
      ((g.out.getD u #[]).toList.foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
        let tLab := match edge.target with
          | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}
        if (ix.superRoles.getD edge.role #[]).contains s && tLab.contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups).toArray.foldl (fun acc entry => acc + entry.2)
        (if (g.loops.getD u {}).contains s && (g.labels.getD u {}).contains d then 1 else 0) := by
  unfold localMergeCandidates
  simp only [Id.run, Pure.pure, Bind.bind]
  rw [← Array.forIn_toList]
  have hite : (fun (edge : LocalEdge) (__s : Std.HashMap Nat Nat) =>
      let tLab := match edge.target with
        | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}
      if ((ix.superRoles.getD edge.role #[]).contains s && tLab.contains d) = true then
        ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
      else ForInStep.yield __s) =
    (fun edge __s => pure (f := Id) (ForInStep.yield
      (let tLab := match edge.target with
         | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}
       if (ix.superRoles.getD edge.role #[]).contains s && tLab.contains d then
         __s.alter edge.group (fun old => some (max edge.count (old.getD 0)))
       else __s))) := by
    funext edge __s; dsimp only; split <;> (split <;> rfl)
  rw [hite, forIn_list_yield_id]

private theorem localMergeCandidates_eq (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) (hglabS : g.labels.size = g.rep.size)
    (hloS : st.loops.size = st.rep.size) (hgloS : g.loops.size = g.rep.size)
    (houtS : st.out.size = st.rep.size) (hgoutS : g.out.size = g.rep.size)
    {u s d : Nat} (hu : u < g.rep.size)
    (htgt : ∀ e ∈ (g.out.getD u #[]).toList, match e.target with
      | .localNode u' => u' < g.rep.size | .satNode v => v < st.rep.size) :
    localMergeCandidates c.index st g u s d =
      mergeCandidates c c.index (graftState st g) (st.rep.size + u) s d := by
  rw [localMergeCandidates_eq_foldl, mergeCandidates_eq_foldl]
  have houtEq : (graftState st g).out.getD (st.rep.size + u) #[] =
      (g.out.getD u #[]).map (toWitnessEdge st.rep.size) := by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by rw [houtS, Array.size_map, hgoutS]; omega)]
    rw [houtS, Nat.add_sub_cancel_left]
    have hu' : u < g.out.size := hgoutS.symm ▸ hu
    have huM : u < (g.out.map (·.map (toWitnessEdge st.rep.size))).size := by simp [hu']
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu']
    simp
  have hloEq : (graftState st g).loops.getD (st.rep.size + u) {} = g.loops.getD u {} := by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by rw [hloS, hgloS]; omega), hloS, Nat.add_sub_cancel_left]
  have hlabEq : (graftState st g).labels.getD (st.rep.size + u) {} = g.labels.getD u {} := by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
  have htLabEq : ∀ e ∈ (g.out.getD u #[]).toList,
      (graftState st g).labels.getD (resolveTarget st.rep.size e.target) {} =
      match e.target with | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {} := by
    intro e he
    have h1 := htgt e he
    cases ht : e.target with
    | localNode u' =>
      rw [ht] at h1
      simp only [resolveTarget, graftState]
      rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
    | satNode v =>
      rw [ht] at h1
      simp only [resolveTarget, graftState]
      rw [array_getD_append_left (hlabS.symm ▸ h1)]
  have hfold : ∀ (es : List LocalEdge) (acc : Std.HashMap Nat Nat),
      (∀ e ∈ es, (graftState st g).labels.getD (resolveTarget st.rep.size e.target) {} =
        match e.target with | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}) →
      es.foldl (fun groups edge =>
        let tLab := match edge.target with
          | .localNode u' => g.labels.getD u' {} | .satNode v => st.labels.getD v {}
        if (c.index.superRoles.getD edge.role #[]).contains s && tLab.contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc =
      (es.map (toWitnessEdge st.rep.size)).foldl (fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s &&
           ((graftState st g).labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc := by
    intro es
    induction es with
    | nil => intro acc _; rfl
    | cons e rest ih =>
      intro acc hEq
      simp only [List.map_cons, List.foldl_cons]
      have he0 := hEq e (List.mem_cons_self ..)
      simp only [toWitnessEdge, he0]
      exact ih _ (fun e' he' => hEq e' (List.mem_cons_of_mem _ he'))
  rw [houtEq, hloEq, hlabEq, Array.toList_map, hfold _ {} htLabEq]

private theorem mergeCandidates_graft_lt (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) (hloS : st.loops.size = st.rep.size)
    (houtS : st.out.size = st.rep.size)
    {v s d : Nat} (hv : v < st.rep.size)
    (houtLt : ∀ e ∈ (st.out.getD v #[]).toList, e.target < st.rep.size) :
    mergeCandidates c c.index (graftState st g) v s d = mergeCandidates c c.index st v s d := by
  rw [mergeCandidates_eq_foldl, mergeCandidates_eq_foldl]
  have houtEq : (graftState st g).out.getD v #[] = st.out.getD v #[] := by
    simp only [graftState]; exact array_getD_append_left (houtS.symm ▸ hv)
  have hloEq : (graftState st g).loops.getD v {} = st.loops.getD v {} := by
    simp only [graftState]; exact array_getD_append_left (hloS.symm ▸ hv)
  have hlabEq : (graftState st g).labels.getD v {} = st.labels.getD v {} := by
    simp only [graftState]; exact array_getD_append_left (hlabS.symm ▸ hv)
  have hfold : ∀ (es : List WitnessEdge) (acc : Std.HashMap Nat Nat),
      (∀ e ∈ es, e.target < st.rep.size) →
      es.foldl (fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s &&
           ((graftState st g).labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc =
      es.foldl (fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s &&
           (st.labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups) acc := by
    intro es
    induction es with
    | nil => intro acc _; rfl
    | cons e rest ih =>
      intro acc hlt
      have ht := hlt e (List.mem_cons_self ..)
      have hl : (graftState st g).labels.getD e.target {} = st.labels.getD e.target {} := by
        simp only [graftState]; exact array_getD_append_left (hlabS.symm ▸ ht)
      simp only [List.foldl_cons, hl]
      exact ih _ (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
  rw [houtEq, hloEq, hlabEq, hfold _ {} houtLt]

private theorem mem_foldl_insert_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (l : List α) (init : Std.HashSet α) (x : α) :
    x ∈ l.foldl (fun s y => s.insert y) init ↔ x ∈ init ∨ x ∈ l := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((heq | h0) | hr)
      · exact .inr (.inl heq.symm)
      · exact .inl h0
      · exact .inr (.inr hr)
    · rintro (h0 | (heq | hr))
      · exact .inl (.inr h0)
      · exact .inl (.inl heq.symm)
      · exact .inr hr

private theorem mem_array_foldl_insert_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (a : Array α) (x : α) :
    x ∈ a.foldl (fun s y => s.insert y) ({} : Std.HashSet α) ↔ x ∈ a.toList := by
  rw [← Array.foldl_toList, mem_foldl_insert_iff]
  simp

private theorem node_all_role_lt (c : CoreTBox p) {j ρ' g' : Nat}
    (hj : j < c.table.concepts.size) (hnd : c.table.nodes.getD j .top = .all ρ' g') :
    ρ' < c.table.roles.size := by
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hj
  have hok := c.wf.nodes j hjN
  have hget : c.table.nodes[j]? = some (.all ρ' g') := by
    have h1 := Array.getElem?_eq_getElem hjN
    have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
    exact h1.trans (congrArg some (h2.symm.trans hnd))
  unfold Table.NodeOK at hok
  rw [hget] at hok
  cases hcj : c.table.concepts[j]? with
  | none => rw [hcj] at hok; exact absurd hok id
  | some cpt =>
    rw [hcj] at hok
    obtain ⟨_, _, _, hrrGet, _, _⟩ := hok
    exact Table.lt_of_getElem? hrrGet

private theorem node_max_filler_lt (c : CoreTBox p) {j cnt s d : Nat}
    (hj : j < c.table.concepts.size) (hnd : c.table.nodes.getD j .top = .max cnt s d) :
    d < c.table.concepts.size := by
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hj
  have hok := c.wf.nodes j hjN
  have hget : c.table.nodes[j]? = some (.max cnt s d) := by
    have h1 := Array.getElem?_eq_getElem hjN
    have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
    exact h1.trans (congrArg some (h2.symm.trans hnd))
  unfold Table.NodeOK at hok
  rw [hget] at hok
  cases hcj : c.table.concepts[j]? with
  | none => rw [hcj] at hok; exact absurd hok id
  | some cpt =>
    rw [hcj] at hok
    obtain ⟨_, _, _, _, hdLt, _⟩ := hok
    exact Table.lt_of_getElem? hdLt

private theorem node_exist_role_lt (c : CoreTBox p) {k r f : Nat}
    (hk : k < c.table.nodes.size)
    (hnd : c.table.nodes.getD k .top = .some r f ∨ c.table.nodes.getD k .top = .min 1 r f) :
    r < c.table.roles.size := by
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  have h1 := Array.getElem?_eq_getElem hk
  have h2 : c.table.nodes.getD k .top = c.table.nodes[k] := by simp [Array.getD_eq_getD_getElem?, h1]
  rcases hnd with hnd | hnd
  · have hget : c.table.nodes[k]? = some (.some r f) := h1.trans (congrArg some (h2.symm.trans hnd))
    rw [hget] at hok
    cases hcj : c.table.concepts[k]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, _, _, hrrGet, _, _⟩ := hok
      exact Table.lt_of_getElem? hrrGet
  · have hget : c.table.nodes[k]? = some (.min 1 r f) := h1.trans (congrArg some (h2.symm.trans hnd))
    rw [hget] at hok
    cases hcj : c.table.concepts[k]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, _, _, hrrGet, _, _⟩ := hok
      exact Table.lt_of_getElem? hrrGet

private theorem node_atom_concept_eq (c : CoreTBox p) {j : Nat} {cpt : Concept}
    (hj : j < c.table.concepts.size) (hnd : c.table.nodes.getD j .top = .atom cpt) :
    c.concept j = cpt := by
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hj
  have hok := c.wf.nodes j hjN
  have h1 := Array.getElem?_eq_getElem hjN
  have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
  have hget : c.table.nodes[j]? = some (.atom cpt) := h1.trans (congrArg some (h2.symm.trans hnd))
  unfold Table.NodeOK at hok
  rw [hget] at hok
  cases hcj : c.table.concepts[j]? with
  | none => rw [hcj] at hok; exact absurd hok id
  | some c0 =>
    rw [hcj] at hok
    have hEq := c.concept_eq_of_getElem? hcj
    exact hEq.trans hok

private theorem resolveTarget_localCanonStep (c : CoreTBox p) {st : State} {crit : Array Bool}
    {g : LocalGraph}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (hnoWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k)
    (acc : Option LocalTarget) (hacc : ∀ r, acc = some (.satNode r) → r < st.rep.size) (j : Nat) :
    (localCanonStep c st crit g acc j).map (resolveTarget st.rep.size) =
      canonNomStep c (graftState st g) (graftCrit crit g) (acc.map (resolveTarget st.rep.size)) j ∧
    (∀ r, localCanonStep c st crit g acc j = some (.satNode r) → r < st.rep.size) := by
  have hactGraft : ∀ w,
      (decide (w < (graftState st g).rep.size) &&
        !(graftCrit crit g).getD w false &&
        !(graftState st g).clashed.getD w false) = true ↔
      ActiveNode (graftState st g) (graftCrit crit g) w := by
    intro w; unfold ActiveNode
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
  unfold localCanonStep canonNomStep
  by_cases hj : j < c.table.concepts.size
  · simp only [hj, decide_true, ↓reduceIte]
    cases hc : c.concept j with
    | nom a pos =>
      cases pos with
      | false => exact ⟨rfl, hacc⟩
      | true =>
        have hnoEq : (graftState st g).nodeOf[j]? =
            st.nodeOf[j]?.map fun r => match overrideLookup g.nomOverrides r with
              | some u_r => st.rep.size + u_r | none => r :=
          graftNodeOf_getElem? st g j
        rw [hnoEq]
        cases hno : st.nodeOf[j]? with
        | none => exact ⟨rfl, hacc⟩
        | some r =>
          have hrlt : r < st.rep.size := (hnoWf j r hno).1
          simp only [Option.map_some]
          cases hov : overrideLookup g.nomOverrides r with
          | some u_r =>
            dsimp only
            by_cases hu_r : u_r < g.rep.size
            · have hactT : (decide (st.rep.size + u_r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD (st.rep.size + u_r) false &&
                  !(graftState st g).clashed.getD (st.rep.size + u_r) false) = true :=
                (hactGraft (st.rep.size + u_r)).mpr
                  ((activeNode_graft_iff hclS hcrS).mpr (.inr ⟨by omega, by omega⟩))
              simp only [hu_r, ↓reduceIte, hactT]
              cases acc with
              | none => exact ⟨rfl, fun _ h => by cases h⟩
              | some cur =>
                cases cur with
                | satNode r1 =>
                  have hr1 : r1 < st.rep.size := hacc r1 rfl
                  simp only [Option.map_some, resolveTarget, Nat.min_eq_left (show r1 ≤ st.rep.size + u_r by omega)]
                  exact ⟨trivial, fun _ h => by cases h; exact hr1⟩
                | localNode u1 =>
                  simp only [Option.map_some, resolveTarget]
                  exact ⟨by congr 1; by_cases h : u1 ≤ u_r <;> simp [Nat.min_def, h], fun _ h => by cases h⟩
            · have hactF : (decide (st.rep.size + u_r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD (st.rep.size + u_r) false &&
                  !(graftState st g).clashed.getD (st.rep.size + u_r) false) = false := by
                cases h1 : (decide (st.rep.size + u_r < (graftState st g).rep.size) &&
                    !(graftCrit crit g).getD (st.rep.size + u_r) false &&
                    !(graftState st g).clashed.getD (st.rep.size + u_r) false) with
                | false => rfl
                | true =>
                  have h2 := (activeNode_graft_iff hclS hcrS).mp ((hactGraft _).mp h1)
                  rcases h2 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
              simp only [hu_r, ↓reduceIte, hactF, Bool.false_eq_true]
              exact ⟨trivial, hacc⟩
          | none =>
            dsimp only
            have hactEq : (decide (r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD r false &&
                  !(graftState st g).clashed.getD r false) =
                (isActiveB st crit r && !isDeactivated g r) := by
              apply Bool.eq_iff_iff.mpr
              rw [hactGraft r, activeNode_graft_iff hclS hcrS, Bool.and_eq_true, isActiveB_iff, Bool.not_eq_true']
              constructor
              · rintro (⟨_, ha, hnd⟩ | ⟨hge, _⟩)
                · exact ⟨ha, hnd⟩
                · omega
              · intro ⟨ha, hnd⟩; exact .inl ⟨ha.1, ha, hnd⟩
            cases hb : isActiveB st crit r && !isDeactivated g r with
            | false =>
              have hb' : (decide (r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD r false &&
                  !(graftState st g).clashed.getD r false) = false := hactEq.trans hb
              simp only [hb', Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, hacc⟩
            | true =>
              have hb' : (decide (r < (graftState st g).rep.size) &&
                  !(graftCrit crit g).getD r false &&
                  !(graftState st g).clashed.getD r false) = true := hactEq.trans hb
              simp only [hb', ↓reduceIte]
              cases acc with
              | none => exact ⟨rfl, fun _ h => by cases h; exact hrlt⟩
              | some cur =>
                cases cur with
                | satNode r1 =>
                  have hr1 : r1 < st.rep.size := hacc r1 rfl
                  simp only [Option.map_some, resolveTarget]
                  exact ⟨trivial, fun _ h => by cases h; omega⟩
                | localNode u1 =>
                  simp only [Option.map_some, resolveTarget, Nat.min_eq_right (show r ≤ st.rep.size + u1 by omega)]
                  exact ⟨trivial, fun _ h => by cases h; exact hrlt⟩
    | _ => exact ⟨rfl, hacc⟩
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hacc⟩

private theorem resolveTarget_localCanon (c : CoreTBox p) {st : State} {crit : Array Bool}
    {g : LocalGraph}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (hllS : st.labelList.size = st.rep.size) (hgllS : g.labelList.size = g.rep.size)
    (hnoWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k)
    {u : Nat} (hu : u < g.rep.size) :
    resolveTarget st.rep.size (localCanon c st crit g u) =
      canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u) := by
  have hllEq : (graftState st g).labelList.getD (st.rep.size + u) #[] = g.labelList.getD u #[] := by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hllS]; omega) (by rw [hllS, hgllS]; omega),
        hllS, Nat.add_sub_cancel_left]
  unfold localCanon canonNom
  rw [hllEq, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices h : ∀ (l : List Nat) (acc : Option LocalTarget),
      (∀ r, acc = some (.satNode r) → r < st.rep.size) →
      (l.foldl (localCanonStep c st crit g) acc).map (resolveTarget st.rep.size) =
        l.foldl (canonNomStep c (graftState st g) (graftCrit crit g)) (acc.map (resolveTarget st.rep.size)) by
    have h1 := h (g.labelList.getD u #[]).toList none (fun _ hc => by cases hc)
    simp only [Option.map_none] at h1
    rw [← h1]
    cases (g.labelList.getD u #[]).toList.foldl (localCanonStep c st crit g) none <;> rfl
  intro l
  induction l with
  | nil => intro acc _; rfl
  | cons j rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    obtain ⟨hstep, hacc'⟩ := resolveTarget_localCanonStep c hclS hcrS hnoWf acc hacc j
    rw [ih _ hacc', hstep]

private theorem canonNom_graft_lt (c : CoreTBox p) {st : State} {crit : Array Bool}
    {g : LocalGraph}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (hllS : st.labelList.size = st.rep.size)
    (hnoWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k)
    {v : Nat} (hv : v < st.rep.size)
    (hnoOv : ∀ j ∈ (st.labelList.getD v #[]).toList, j < c.table.concepts.size →
      ∀ a, c.concept j = .nom a true → ∀ r, st.nodeOf[j]? = some r →
        overrideLookup g.nomOverrides r = none ∧ isDeactivated g r = false) :
    canonNom c (graftState st g) (graftCrit crit g) v = canonNom c st crit v := by
  have hllEq : (graftState st g).labelList.getD v #[] = st.labelList.getD v #[] :=
    array_getD_append_left (hllS.symm ▸ hv)
  unfold canonNom
  rw [hllEq, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices h : ∀ (l : List Nat) (acc : Option Nat),
      (∀ j ∈ l, j < c.table.concepts.size → ∀ a, c.concept j = .nom a true →
        ∀ r, st.nodeOf[j]? = some r → overrideLookup g.nomOverrides r = none ∧ isDeactivated g r = false) →
      l.foldl (canonNomStep c (graftState st g) (graftCrit crit g)) acc =
        l.foldl (canonNomStep c st crit) acc by
    rw [h _ none hnoOv]
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons j rest ih =>
    intro acc hall
    simp only [List.foldl_cons]
    have hstep : canonNomStep c (graftState st g) (graftCrit crit g) acc j =
        canonNomStep c st crit acc j := by
      unfold canonNomStep
      by_cases hj : j < c.table.concepts.size
      · simp only [hj, decide_true, ↓reduceIte]
        cases hc : c.concept j with
        | nom a pos =>
          cases pos with
          | false => rfl
          | true =>
            have hnoEq : (graftState st g).nodeOf[j]? =
                st.nodeOf[j]?.map fun r => match overrideLookup g.nomOverrides r with
                  | some u_r => st.rep.size + u_r | none => r :=
              graftNodeOf_getElem? st g j
            rw [hnoEq]
            cases hno : st.nodeOf[j]? with
            | none => rfl
            | some r =>
              have hrlt : r < st.rep.size := (hnoWf j r hno).1
              obtain ⟨hov, hnd⟩ := hall j (List.mem_cons_self ..) hj a hc r hno
              simp only [Option.map_some, hov]
              have hactEq : (decide (r < (graftState st g).rep.size) &&
                    !(graftCrit crit g).getD r false &&
                    !(graftState st g).clashed.getD r false) =
                  (decide (r < st.rep.size) && !crit.getD r false && !st.clashed.getD r false) := by
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
                change ActiveNode (graftState st g) (graftCrit crit g) r ↔ ActiveNode st crit r
                rw [activeNode_graft_iff hclS hcrS]
                constructor
                · rintro (⟨_, ha, _⟩ | ⟨hge, _⟩)
                  · exact ha
                  · omega
                · intro ha; exact .inl ⟨ha.1, ha, hnd⟩
              rw [hactEq]
        | _ => rfl
      · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    exact ih _ (fun j' hj' => hall j' (List.mem_cons_of_mem _ hj'))

private theorem allLocalCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {g : LocalGraph}
    {locInn : Array (Array (Nat × Nat))} {locTbl : LocalCanonTable} {u : Nat}
    {f : Nat → LocalTarget → Bool}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (houtS : st.out.size = st.rep.size) (hgoutS : g.out.size = g.rep.size)
    (hloS : st.loops.size = st.rep.size) (hgloS : g.loops.size = g.rep.size)
    (hu : u < g.rep.size)
    (hlocInn : ∀ u₀, u₀ < g.rep.size → ∀ e ∈ (g.out.getD u₀ #[]).toList,
      match e.target with
      | .localNode u' => u' < g.rep.size ∧ (e.role, u₀) ∈ (locInn.getD u' #[]).toList
      | .satNode v => ActiveNode st crit v ∧ isDeactivated g v = false)
    (hstCan : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = ctx.stCanonArr.getD v v ∧
      ctx.stCanonArr.getD v v < st.rep.size)
    (hlocCan : ∀ u₀, u₀ < g.rep.size →
      canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u₀) =
        resolveTarget st.rep.size (locTbl.canonArr.getD u₀ (.localNode u₀)) ∧
      (∀ u', locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u' →
        u' < g.rep.size ∧ u₀ ∈ (locTbl.members.getD u' #[]).toList) ∧
      (∀ r, locTbl.canonArr.getD u₀ (.localNode u₀) = .satNode r → r < st.rep.size))
    (h : allLocalCanonGraphSteps c.index ctx g locInn locTbl u f = true)
    {a w' : Nat}
    (hstep : CanonGraphStep c (graftState st g) (graftCrit crit g) (st.rep.size + u) a w') :
    ∃ tgt : LocalTarget, resolveTarget st.rep.size tgt = w' ∧ f a tgt = true ∧
      (∀ v0, tgt = .satNode v0 → v0 < st.rep.size) := by
  unfold allLocalCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e', he', _, rfl, rfl⟩ | ⟨x, ρ_in, hxAct, hxCan, hin, rfl⟩
  · have hloEq : (graftState st g).loops.getD (st.rep.size + u) {} = g.loops.getD u {} := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [hloS, hgloS]; omega), hloS, Nat.add_sub_cancel_left]
    rw [hloEq] at hlo
    exact ⟨.localNode u, rfl, allHashSet_sound hloop a hlo, fun _ hc => by cases hc⟩
  · have houtEq : (graftState st g).out.getD (st.rep.size + u) #[] =
        (g.out.getD u #[]).map (toWitnessEdge st.rep.size) := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [houtS, Array.size_map, hgoutS]; omega),
          houtS, Nat.add_sub_cancel_left]
      have hu' : u < g.out.size := hgoutS.symm ▸ hu
      have huM : u < (g.out.map (·.map (toWitnessEdge st.rep.size))).size := by simp [hu']
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu']
      simp
    rw [houtEq, Array.toList_map, List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have h1 := array_all_sound hout e he
    have hb := hlocInn u hu e he
    cases ht : e.target with
    | satNode v =>
      rw [ht] at hb h1
      have hcv := hstCan v hb.1 hb.2
      refine ⟨targetCanon ctx locTbl (.satNode v), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcv.1.symm
      · simp only [targetCanon] at hv0; cases hv0; exact hcv.2
    | localNode u₀ =>
      rw [ht] at hb h1
      have hcu := hlocCan u₀ hb.1
      refine ⟨targetCanon ctx locTbl (.localNode u₀), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcu.1.symm
      · simp only [targetCanon] at hv0; exact hcu.2.2 v0 hv0
  · rcases (activeNode_graft_iff hclS hcrS).mp hxAct with ⟨_, hxSt, hxNd⟩ | ⟨hge, hlt⟩
    · exfalso
      have hcv := (hstCan x hxSt hxNd)
      rw [hcv.1] at hxCan; omega
    · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < g.rep.size, x = st.rep.size + u_x := ⟨x - st.rep.size, by omega, by omega⟩
      have hcu := hlocCan u_x hu_x
      rw [hcu.1] at hxCan
      have hlocEq : locTbl.canonArr.getD u_x (.localNode u_x) = .localNode u := by
        cases hte : locTbl.canonArr.getD u_x (.localNode u_x) with
        | satNode r =>
          have hrlt := hcu.2.2 r hte
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan; omega
        | localNode u' =>
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan
          have : u' = u := by omega
          rw [this]
      have huxMem := (hcu.2.1 u hlocEq).2
      simp only [graftState] at hin
      rw [mem_graftInn_ge hu_x] at hin
      obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
      have hb := hlocInn u₀ hu₀ e he
      cases ht : e.target with
      | satNode v =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres; have := hb.1.1; omega
      | localNode u' =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres
        have huEq : u' = u_x := by omega
        subst u'
        have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
        have hpair2 : w' = st.rep.size + u₀ := (Prod.mk.inj hpair).2
        subst hpair1; subst hpair2
        exact ⟨.localNode u₀, rfl, array_all_sound (array_all_sound hinn u_x huxMem) (e.role, u₀) hb.2,
          fun _ hc => by cases hc⟩

private theorem allLocalCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {ctx : LocalCertCtx} {g : LocalGraph}
    {locInn : Array (Array (Nat × Nat))} {locTbl : LocalCanonTable} {u' : Nat}
    {f : Nat → LocalTarget → Bool}
    (hclS : st.clashed.size = st.rep.size) (hcrS : crit.size = st.rep.size)
    (houtS : st.out.size = st.rep.size) (hgoutS : g.out.size = g.rep.size)
    (hloS : st.loops.size = st.rep.size) (hgloS : g.loops.size = g.rep.size)
    (hu' : u' < g.rep.size)
    (hlocInn : ∀ u₀, u₀ < g.rep.size → ∀ e ∈ (g.out.getD u₀ #[]).toList,
      match e.target with
      | .localNode u'' => u'' < g.rep.size ∧ (e.role, u₀) ∈ (locInn.getD u'' #[]).toList
      | .satNode v => ActiveNode st crit v ∧ isDeactivated g v = false)
    (hstCan : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = ctx.stCanonArr.getD v v ∧
      ctx.stCanonArr.getD v v < st.rep.size)
    (hlocCan : ∀ u₀, u₀ < g.rep.size →
      canonNom c (graftState st g) (graftCrit crit g) (st.rep.size + u₀) =
        resolveTarget st.rep.size (locTbl.canonArr.getD u₀ (.localNode u₀)) ∧
      (∀ u'', locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u'' →
        u'' < g.rep.size ∧ u₀ ∈ (locTbl.members.getD u'' #[]).toList) ∧
      (∀ r, locTbl.canonArr.getD u₀ (.localNode u₀) = .satNode r → r < st.rep.size))
    (h : allLocalCanonRevGraphSteps c.index ctx g locInn locTbl u' f = true)
    {a w : Nat}
    (hstep : CanonRevGraphStep c (graftState st g) (graftCrit crit g) (st.rep.size + u') a w) :
    ∃ tgt : LocalTarget, resolveTarget st.rep.size tgt = w ∧ f a tgt = true ∧
      (∀ v0, tgt = .satNode v0 → v0 < st.rep.size) := by
  unfold allLocalCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨x, hxAct, hxCan, hin⟩ | ⟨e', he', _, rfl, rfl⟩
  · have hloEq : (graftState st g).loops.getD (st.rep.size + u') {} = g.loops.getD u' {} := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [hloS, hgloS]; omega), hloS, Nat.add_sub_cancel_left]
    rw [hloEq] at hlo
    exact ⟨.localNode u', rfl, allHashSet_sound hloop a hlo, fun _ hc => by cases hc⟩
  · rcases (activeNode_graft_iff hclS hcrS).mp hxAct with ⟨_, hxSt, hxNd⟩ | ⟨hge, hlt⟩
    · exfalso
      have hcv := hstCan x hxSt hxNd
      rw [hcv.1] at hxCan; omega
    · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < g.rep.size, x = st.rep.size + u_x := ⟨x - st.rep.size, by omega, by omega⟩
      have hcu := hlocCan u_x hu_x
      rw [hcu.1] at hxCan
      have hlocEq : locTbl.canonArr.getD u_x (.localNode u_x) = .localNode u' := by
        cases hte : locTbl.canonArr.getD u_x (.localNode u_x) with
        | satNode r =>
          have hrlt := hcu.2.2 r hte
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan; omega
        | localNode u'' =>
          rw [hte] at hxCan; simp only [resolveTarget] at hxCan
          have : u'' = u' := by omega
          rw [this]
      have huxMem := (hcu.2.1 u' hlocEq).2
      simp only [graftState] at hin
      rw [mem_graftInn_ge hu_x] at hin
      obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
      have hb := hlocInn u₀ hu₀ e he
      cases ht : e.target with
      | satNode v =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres; have := hb.1.1; omega
      | localNode u'' =>
        rw [ht] at hb hres; simp only [resolveTarget] at hres
        have huEq : u'' = u_x := by omega
        subst u''
        have hpair1 : a = e.role := (Prod.mk.inj hpair).1
        have hpair2 : w = st.rep.size + u₀ := (Prod.mk.inj hpair).2
        subst hpair1; subst hpair2
        exact ⟨.localNode u₀, rfl, array_all_sound (array_all_sound hinn u_x huxMem) (e.role, u₀) hb.2,
          fun _ hc => by cases hc⟩
  · have houtEq : (graftState st g).out.getD (st.rep.size + u') #[] =
        (g.out.getD u' #[]).map (toWitnessEdge st.rep.size) := by
      simp only [graftState]
      rw [array_getD_append_right (by omega) (by rw [houtS, Array.size_map, hgoutS]; omega),
          houtS, Nat.add_sub_cancel_left]
      have hu1 : u' < g.out.size := hgoutS.symm ▸ hu'
      have huM : u' < (g.out.map (·.map (toWitnessEdge st.rep.size))).size := by simp [hu1]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu1]
      simp
    rw [houtEq, Array.toList_map, List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have h1 := array_all_sound hout e he
    have hb := hlocInn u' hu' e he
    cases ht : e.target with
    | satNode v =>
      rw [ht] at hb h1
      have hcv := hstCan v hb.1 hb.2
      refine ⟨targetCanon ctx locTbl (.satNode v), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcv.1.symm
      · simp only [targetCanon] at hv0; cases hv0; exact hcv.2
    | localNode u₀ =>
      rw [ht] at hb h1
      have hcu := hlocCan u₀ hb.1
      refine ⟨targetCanon ctx locTbl (.localNode u₀), ?_, h1, fun v0 hv0 => ?_⟩
      · simp only [toWitnessEdge, resolveTarget, targetCanon, ht]; exact hcu.1.symm
      · simp only [targetCanon] at hv0; exact hcu.2.2 v0 hv0

private theorem autoReach_reachByRole (c : CoreTBox p) {auto : RoleAuto}
    (hwf : AutoWf c auto) {rset relStates : Std.HashSet Nat} {r : Nat}
    (hr : r < c.table.roles.size)
    (hinit : auto.init.getD r 0 ∈ rset)
    (hstep : ∀ q ∈ rset, q ∈ relStates ∧ ∀ aq ∈ (auto.stepList.getD q #[]).toList, aq.2 ∈ rset)
    {q : Nat} (hreach : AutoReach auto (auto.init.getD r 0) q) :
    q ∈ rset ∧ q ∈ relStates ∧ q < auto.numStates := by
  induction hreach with
  | refl =>
    exact ⟨hinit, (hstep _ hinit).1, hwf.initLt r hr⟩
  | @step q1 a q2 _ hst ih =>
    obtain ⟨hq1R, _, hq1lt⟩ := ih
    obtain ⟨hmemL, hq2lt⟩ := hwf.stepMemList q1 hq1lt a q2 hst
    have hq2R : q2 ∈ rset := (hstep q1 hq1R).2 (a, q2) hmemL
    exact ⟨hq2R, (hstep q2 hq2R).1, hq2lt⟩

private theorem hasPosNom_graft_lt (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) :
    hasPosNom c (graftState st g) v ↔ hasPosNom c st v := by
  unfold hasPosNom graftState
  rw [array_getD_append_left (hlabS.symm ▸ hv)]

private theorem hasPosNom_graft_ge (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) (hglabS : g.labels.size = g.rep.size)
    {u : Nat} (hu : u < g.rep.size) :
    hasPosNom c (graftState st g) (st.rep.size + u) ↔
      ∃ j ∈ g.labels.getD u {}, j < c.table.concepts.size ∧ ∃ a, c.concept j = .nom a true := by
  unfold hasPosNom graftState
  rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]

private theorem nodeData_graft_lt (t : Table) {st : State} {g : LocalGraph}
    (hllS : st.labelList.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) :
    nodeData t (graftState st g) v = nodeData t st v := by
  unfold nodeData graftState
  rw [array_getD_append_left (hllS.symm ▸ hv)]

private theorem nodeData_graft_ge (t : Table) {st : State} {g : LocalGraph}
    (hllS : st.labelList.size = st.rep.size) (hgllS : g.labelList.size = g.rep.size)
    {u : Nat} (hu : u < g.rep.size) :
    nodeData t (graftState st g) (st.rep.size + u) = localNodeData t g u := by
  unfold nodeData localNodeData graftState
  rw [array_getD_append_right (by omega) (by rw [hllS, hgllS]; omega), hllS, Nat.add_sub_cancel_left]

private theorem conjRefuted_graft_lt (c : CoreTBox p) {st : State} {g : LocalGraph}
    (hlabS : st.labels.size = st.rep.size) {v : Nat} (hv : v < st.rep.size) {k : Nat}
    (h : ConjRefuted c st v k) : ConjRefuted c (graftState st g) v k := by
  induction h with
  | posAbsent h1 h2 h3 =>
    refine .posAbsent h1 h2 ?_
    simp only [graftState]
    rw [array_getD_append_left (hlabS.symm ▸ hv)]
    exact h3
  | dualPresent h1 h2 h3 =>
    refine .dualPresent h1 h2 ?_
    simp only [graftState]
    rw [array_getD_append_left (hlabS.symm ▸ hv)]
    exact h3
  | conjL h1 h2 _ ih => exact .conjL h1 h2 ih
  | conjR h1 h2 _ ih => exact .conjR h1 h2 ih

set_option maxHeartbeats 800000 in
/-- Soundness of `checkLocalModel`: a passing local model grafted onto a certified saturation
    context yields a `SatClosed` completion graph. -/
theorem checkLocalModel_satClosed_root (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    SatClosed c (graftState st g) (graftCrit crit g) ∧
    ∀ u, u < g.rep.size → (allowPred = false ∨ u = 0) →
      RootSomeOk c (graftState st g) (graftCrit crit g) (st.rep.size + u) := by
  -- 1. Unpack `certLocalCertCtx`
  unfold certLocalCertCtx at hctx
  dsimp only at hctx
  simp only [Bool.and_eq_true] at hctx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsatOk, hposOk⟩, haffOk⟩, hautoOk⟩, htopOk⟩, hnonSimpleOk⟩,
    htoldOk⟩, hposMapsOk⟩, hselfMapOk⟩, hunsupOk⟩, hcharsOk⟩, hstNomCanonOk⟩, hstNodesOk⟩, hvisOk⟩, hceOk⟩ := hctx
  have hcl : SatClosed c st crit := certifySatClosed_sound c hcore hsatOk
  obtain ⟨htopOk1, hdualOk⟩ := htopOk
  have htopEq : ctx.topOpt = c.table.lookup .top := beq_iff_eq.mp htopOk1
  have hdualEq : ∀ k, k < c.table.concepts.size → ctx.dualOf.getD k none = c.table.lookup (c.concept k).dual :=
    fun k hk => beq_iff_eq.mp (parAllRange4_sound hdualOk k hk)
  have hautoCert : ∀ auto, ctx.auto? = some auto → RoleAutoCert c auto := by
    intro auto ha; rw [ha] at hautoOk; exact certifyRoleAuto_sound c auto hautoOk
  -- 2. Unpack `checkLocalModel`
  unfold checkLocalModel at hg
  dsimp only at hg
  have hmPos : g.rep.size ≠ 0 := by
    intro hz; rw [hz] at hg; simp at hg
  rw [ite_eq_right (by simp [hmPos])] at hg
  -- Name the local `let`-bindings from `checkLocalModel`
  let locInn := buildLocalInn g
  let locTbl : LocalCanonTable := match ctx.auto? with
    | some _ => buildLocalCanonTable c st crit g
    | none => { canonArr := #[], members := #[] }
  let locTight := buildLocalTight c c.index st g
  let locAllVis : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) :=
    match ctx.auto? with
    | some auto => buildLocalAllVis c c.index ctx g locInn locTbl auto
    | none => {}
  have ⟨hg1, hnodesOk⟩ := Bool.and_eq_true_iff.mp hg
  have ⟨hg2, hchainExistOk⟩ := Bool.and_eq_true_iff.mp hg1
  have ⟨hg3, hchainAllOk⟩ := Bool.and_eq_true_iff.mp hg2
  have ⟨hg4, hlocCanonOk⟩ := Bool.and_eq_true_iff.mp hg3
  have ⟨hg5, hlocInnOk⟩ := Bool.and_eq_true_iff.mp hg4
  have ⟨hsizesOk, hnomOvOk⟩ := Bool.and_eq_true_iff.mp hg5
  have ⟨hsizesOk, hpredOk⟩ := Bool.and_eq_true_iff.mp hsizesOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hsizesOk
  obtain ⟨⟨⟨hglabS, hgllS⟩, hgoutS⟩, hgloS⟩ := hsizesOk
  obtain ⟨hlocInnFwd, hlocInnBwd⟩ := Bool.and_eq_true_iff.mp hlocInnOk
  -- Useful projection helpers for `graftState`
  let n := st.rep.size
  let m := g.rep.size
  have hrep_lt : ∀ v, v < n → (graftState st g).rep.getD v 0 = st.rep.getD v 0 := fun v hv =>
    array_getD_append_left hv
  have hrep_ge : ∀ u, u < m → (graftState st g).rep.getD (n + u) 0 = g.rep.getD u 0 := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by omega) (by omega), Nat.add_sub_cancel_left]
  have hlab_lt : ∀ v, v < n → (graftState st g).labels.getD v {} = st.labels.getD v {} := fun v hv =>
    array_getD_append_left (hcl.labelsSize.symm ▸ hv)
  have hlab_ge : ∀ u, u < m → (graftState st g).labels.getD (n + u) {} = g.labels.getD u {} := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.labelsSize]; omega) (by rw [hcl.labelsSize, hglabS]; omega),
        hcl.labelsSize, Nat.add_sub_cancel_left]
  have hll_lt : ∀ v, v < n → (graftState st g).labelList.getD v #[] = st.labelList.getD v #[] := fun v hv =>
    array_getD_append_left (hcl.labelListSize.symm ▸ hv)
  have hll_ge : ∀ u, u < m → (graftState st g).labelList.getD (n + u) #[] = g.labelList.getD u #[] := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.labelListSize]; omega) (by rw [hcl.labelListSize, hgllS]; omega),
        hcl.labelListSize, Nat.add_sub_cancel_left]
  have hout_lt : ∀ v, v < n → (graftState st g).out.getD v #[] = st.out.getD v #[] := fun v hv =>
    array_getD_append_left (hcl.outSize.symm ▸ hv)
  have hout_ge : ∀ u, u < m → (graftState st g).out.getD (n + u) #[] =
      (g.out.getD u #[]).map (toWitnessEdge n) := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.outSize]; omega) (by rw [hcl.outSize, Array.size_map, hgoutS]; omega),
        hcl.outSize, Nat.add_sub_cancel_left]
    have hu1 : u < g.out.size := hgoutS.symm ▸ hu
    have huM : u < (g.out.map (·.map (toWitnessEdge n))).size := by simp [hu1]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem huM, Array.getElem?_eq_getElem hu1]
    simp
  have hlo_lt : ∀ v, v < n → (graftState st g).loops.getD v {} = st.loops.getD v {} := fun v hv =>
    array_getD_append_left (hcl.loopsSize.symm ▸ hv)
  have hlo_ge : ∀ u, u < m → (graftState st g).loops.getD (n + u) {} = g.loops.getD u {} := fun u hu => by
    simp only [graftState]
    rw [array_getD_append_right (by rw [hcl.loopsSize]; omega) (by rw [hcl.loopsSize, hgloS]; omega),
        hcl.loopsSize, Nat.add_sub_cancel_left]
  have hact_iff : ∀ w, ActiveNode (graftState st g) (graftCrit crit g) w ↔
      (w < n ∧ ActiveNode st crit w ∧ isDeactivated g w = false) ∨
      (n ≤ w ∧ w < n + m) :=
    fun _ => activeNode_graft_iff hcl.clashedSize hcl.critSize
  -- Helper: split an active node `w` into `w < n` (active in `st`) or `w = n + u` (`u < m`)
  have hlocEdgeTgt : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      match e.target with
      | .localNode u' => u' < m ∧ (e.role, u) ∈ (locInn.getD u' #[]).toList
      | .satNode v => ActiveNode st crit v ∧ isDeactivated g v = false := by
    intro u hu e he
    have h1 := array_all_sound (parAllRange4_sound hlocInnFwd u hu) e he
    cases ht : e.target with
    | localNode u' =>
      rw [ht] at h1
      obtain ⟨hlt, hmem⟩ := Bool.and_eq_true_iff.mp h1
      exact ⟨decide_eq_true_eq.mp hlt, checkLocInnMem_sound hmem⟩
    | satNode v =>
      rw [ht] at h1
      obtain ⟨hact, hnotDeact⟩ := Bool.and_eq_true_iff.mp h1
      exact ⟨isActiveB_iff.mp hact, by simpa using hnotDeact⟩
  have hlocEdgeBounds : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      match e.target with
      | .localNode u' => u' < m ∧ (e.role, u) ∈ (locInn.getD u' #[]).toList
      | .satNode v => v < n := by
    intro u hu e he
    have h1 := hlocEdgeTgt u hu e he
    cases ht : e.target with
    | localNode u' => rw [ht] at h1; exact h1
    | satNode v => rw [ht] at h1; exact h1.1.1
  have htargetLab : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      (graftState st g).labels.getD (resolveTarget n e.target) {} =
      match e.target with
      | .localNode u' => g.labels.getD u' {}
      | .satNode v => st.labels.getD v {} := by
    intro u hu e he
    have hb := hlocEdgeBounds u hu e he
    cases ht : e.target with
    | localNode u' => rw [ht] at hb; simp only [resolveTarget]; exact hlab_ge u' hb.1
    | satNode v => rw [ht] at hb; simp only [resolveTarget]; exact hlab_lt v hb
  -- Extract per-node `nodesOk` for `u < m` (splitting only the top-level 5 `&&`s)
  have hnodeU : ∀ u, u < m → _ := fun u hu =>
    let h0 := parAllRange4_sound hnodesOk u hu
    let h1 := Bool.and_eq_true_iff.mp h0
    let h2 := Bool.and_eq_true_iff.mp h1.1
    let h3 := Bool.and_eq_true_iff.mp h2.1
    let h4 := Bool.and_eq_true_iff.mp h3.1
    let h5 := Bool.and_eq_true_iff.mp h4.1
    And.intro (And.intro (And.intro (And.intro (And.intro h5.1 h5.2) h4.2) h3.2) h2.2) h1.2
  -- Label sync on local node `u < m`
  have hlocSync : ∀ u, u < m →
      (∀ j, j ∈ (g.labelList.getD u #[]).toList ↔ j ∈ g.labels.getD u {}) ∧
      (∀ j ∈ g.labels.getD u {}, j < c.table.concepts.size) ∧
      g.rep.getD u 0 ∈ g.labels.getD u {} ∧
      (∀ j, c.table.lookup .top = some j → j ∈ g.labels.getD u {}) := by
    intro u hu
    have hsync := (hnodeU u hu).1.1.1.1.1
    simp only [Bool.and_eq_true] at hsync
    obtain ⟨⟨⟨hllAll, hlabAll⟩, hrepIn⟩, htopIn⟩ := hsync
    have hiff : ∀ j, j ∈ (g.labelList.getD u #[]).toList ↔ j ∈ g.labels.getD u {} := by
      intro j
      constructor
      · intro hj
        exact Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (array_all_sound hllAll j hj)).1
      · intro hj
        exact checkLabSubLL_sound hlabAll j hj
    refine ⟨hiff, ?_, Std.HashSet.contains_iff_mem.mp hrepIn, ?_⟩
    · intro j hj
      exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (array_all_sound hllAll j ((hiff j).mpr hj))).2
    · intro j hj
      rw [htopEq, hj] at htopIn
      exact Std.HashSet.contains_iff_mem.mp htopIn
  -- `stNodesOk` helper for active `v < n`
  have hstNodeV : ∀ v, ActiveNode st crit v →
      ctx.stHasNom.getD v false = hasPosNomList c (st.labelList.getD v #[]) ∧
      (ctx.stIsolated.getD v false = true →
        st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∧
      (∀ pair ∈ (st.inn.getD v #[]).toList,
        pair.2 < n ∧
        ∀ r ∈ (c.index.superRoles.getD (c.index.inverse.getD pair.1 pair.1) #[]).toList,
          ctx.affSet.contains r = true ∨
          ∀ fk ∈ (ctx.existByRole.getD r #[]).toList,
            fk.1 ∈ st.labels.getD pair.2 {} → fk.2 ∈ st.labels.getD v {}) ∧
      (st.labelList.getD v #[]).all (fun j =>
        match c.table.nodes.getD j .top with
        | .max cnt s d =>
          mergeCandidates c c.index st v s d != cnt || (ctx.tightList.getD v #[]).contains (s, d)
        | .all ρ' g' =>
          if !ctx.affSet.contains ρ' then true
          else
            ctx.hasActiveChainAll &&
            match ctx.auto? with
            | none => false
            | some auto =>
              let cv := ctx.stCanonArr.getD v v
              let q0 := auto.init.getD ρ' 0
              let vis := ctx.visByPair.getD (ρ', g') {}
              (ctx.stChainAlls.getD cv #[]).contains (ρ', g') &&
              (!auto.nullable.getD q0 false || (st.labels.getD cv {}).contains g') &&
              ((ctx.stIsolated.getD v false && !ctx.stHasNom.getD v false) ||
               allStCanonGraphSteps c.index st crit ctx cv fun a u' =>
                 !(isActiveB st crit u' && ctx.stCanonArr.getD u' u' == u') ||
                 match (auto.step.getD q0 {})[a]? with
                 | some q' => vis.contains (u', q')
                 | none => true)
        | _ => true) = true := by
    intro v hv
    have hv1 := parAllRange4_sound hstNodesOk v hv.1
    rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at hv1
    simp only [Bool.and_eq_true, beq_iff_eq] at hv1
    obtain ⟨⟨⟨⟨⟨_, hnom⟩, hiso⟩, hinn⟩, _hov⟩, hlab⟩ := hv1
    refine ⟨hnom, ?_, ?_, hlab⟩
    · intro hi
      rw [hi] at hiso; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hiso
      exact ⟨Array.isEmpty_iff.mp hiso.1.1, Array.isEmpty_iff.mp hiso.1.2,
        not_mem_of_hashSet_isEmpty hiso.2⟩
    · intro pair hp
      have hp1 := Bool.and_eq_true_iff.mp (array_all_sound hinn pair hp)
      refine ⟨decide_eq_true_eq.mp hp1.1, fun r hr => ?_⟩
      rcases Bool.or_eq_true_iff.mp (array_all_sound hp1.2 r hr) with haff | hall
      · exact .inl haff
      · exact .inr fun fk hfk hfk1 => by
          have h2 := array_all_sound hall fk hfk
          rw [Std.HashSet.contains_iff_mem.mpr hfk1, Bool.not_true, Bool.false_or] at h2
          exact Std.HashSet.contains_iff_mem.mp h2
  have hstOvInfo : ∀ v, ActiveNode st crit v →
      (∀ j ∈ (st.labelList.getD v #[]).toList, ∀ a r,
        c.table.nodes.getD j .top = .atom (.nom a true) →
        st.nodeOf[j]? = some r → r ≠ v → v ∈ (ctx.stNomUsers.getD r #[]).toList) ∧
      (ctx.stNoActiveInn.getD v false = true →
        ∀ pair ∈ (st.inn.getD v #[]).toList, pair.2 = v ∨ ¬ ActiveNode st crit pair.2) := by
    intro v hv
    have hv1 := parAllRange4_sound hstNodesOk v hv.1
    rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at hv1
    simp only [Bool.and_eq_true] at hv1
    obtain ⟨hnomRef, hnoInn⟩ := hv1.1.2
    refine ⟨?_, ?_⟩
    · intro j hj a r hnd hno hne
      have h1 := array_all_sound hnomRef j hj
      rw [hnd] at h1; dsimp only at h1; rw [hno] at h1; dsimp only at h1
      rw [beq_eq_false_iff_ne.mpr hne, Bool.false_or] at h1
      exact mem_of_contains_array h1
    · intro hni
      rw [hni, Bool.not_true, Bool.false_or] at hnoInn
      intro pair hp
      rcases Bool.or_eq_true_iff.mp (array_all_sound hnoInn pair hp) with heq | hnotA
      · exact .inl (beq_iff_eq.mp heq)
      · exact .inr fun ha => by rw [isActiveB_iff.mpr ha] at hnotA; cases hnotA
  obtain ⟨hnomDeactOk, hnomOvListOk⟩ := Bool.and_eq_true_iff.mp hnomOvOk
  have hdeactEntry : ∀ v, v ∈ g.nomDeact.toList →
      ActiveNode st crit v ∧
      (∀ pair ∈ (st.inn.getD v #[]).toList, pair.2 = v ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true) ∧
      isPosNomConcept c (st.rep.getD v 0) = false := by
    intro v hv
    have h1 := array_all_sound hnomDeactOk v hv
    simp only [Bool.and_eq_true] at h1
    refine ⟨isActiveB_iff.mp h1.1.1, fun pair hp => ?_, by simpa using h1.2⟩
    rcases Bool.or_eq_true_iff.mp (array_all_sound h1.1.2 pair hp) with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with heq | hnotA
      · exact .inl (beq_iff_eq.mp heq)
      · exact .inr (.inl fun ha => by rw [isActiveB_iff.mpr ha] at hnotA; cases hnotA)
    · exact .inr (.inr h3)
  have hovEntry : ∀ r u, overrideLookup g.nomOverrides r = some u →
      ActiveNode st crit r ∧
      (∀ pair ∈ (st.inn.getD r #[]).toList, pair.2 = r ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true) ∧
      (∀ w ∈ (ctx.stNomUsers.getD r #[]).toList, isDeactivated g w = true) ∧
      u < m ∧
      g.rep.getD u 0 = st.rep.getD r 0 ∧
      (∀ k ∈ st.labels.getD r {}, k ∈ g.labels.getD u {}) ∧
      (∀ ab ∈ ctx.diffIndIds.toList, ¬ (ab.1 ∈ g.labels.getD u {} ∧ ab.2 ∈ g.labels.getD u {})) ∧
      (∀ rja ∈ ctx.negObjIds.toList,
        (rja.2.1 ∈ g.labels.getD u {} →
          ¬ (rja.1 ∈ g.loops.getD u {} ∧ rja.2.2 ∈ g.labels.getD u {}) ∧
          ∀ e ∈ (g.out.getD u #[]).toList,
            ¬ (rja.1 ∈ (c.index.superRoles.getD e.role #[]).toList ∧
               rja.2.2 ∈ (graftState st g).labels.getD (resolveTarget n e.target) {})) ∧
        (rja.2.2 ∈ g.labels.getD u {} →
          ∀ e ∈ (g.out.getD u #[]).toList,
            ¬ (c.index.inverse.getD rja.1 rja.1 ∈ (c.index.superRoles.getD e.role #[]).toList ∧
               rja.2.1 ∈ (graftState st g).labels.getD (resolveTarget n e.target) {}))) := by
    intro r u hlk
    have hmem := overrideLookup_mem hlk
    have h1 := array_all_sound hnomOvListOk (r, u) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨hrActB, hnoInn⟩, husers⟩, hult⟩, hrepEq⟩, hsub⟩, hdiff⟩, hneg⟩ := h1
    have hrAct := isActiveB_iff.mp hrActB
    refine ⟨hrAct, ?_, (fun w hw => array_all_sound husers w hw), hult, hrepEq, ?_, ?_, ?_⟩
    · intro pair hp
      rcases Bool.or_eq_true_iff.mp (array_all_sound hnoInn pair hp) with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with heq | hnotA
        · exact .inl (beq_iff_eq.mp heq)
        · exact .inr (.inl fun ha => by rw [isActiveB_iff.mpr ha] at hnotA; cases hnotA)
      · exact .inr (.inr h3)
    · intro k hk
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hsub k ((hcl.labelListIff r hrAct k).mpr hk))
    · intro ab hab ⟨h1', h2'⟩
      have hd := array_all_sound hdiff ab hab
      rw [Std.HashSet.contains_iff_mem.mpr h1', Std.HashSet.contains_iff_mem.mpr h2'] at hd; cases hd
    · intro rja hrja
      have hn := Bool.and_eq_true_iff.mp (array_all_sound hneg rja hrja)
      refine ⟨fun hja => ?_, fun hjb => ?_⟩
      · have hna := hn.1
        rw [Std.HashSet.contains_iff_mem.mpr hja, Bool.not_true, Bool.false_or] at hna
        obtain ⟨hlo, hout⟩ := Bool.and_eq_true_iff.mp hna
        refine ⟨(fun ⟨h1', h2'⟩ => by
          rw [Std.HashSet.contains_iff_mem.mpr h1', Std.HashSet.contains_iff_mem.mpr h2'] at hlo; cases hlo),
          fun e he ⟨h1', h2'⟩ => ?_⟩
        have he1 := array_all_sound hout e he
        rw [htargetLab u hult e he] at h2'
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1'),
            Std.HashSet.contains_iff_mem.mpr h2'] at he1; cases he1
      · have hnb := hn.2
        rw [Std.HashSet.contains_iff_mem.mpr hjb, Bool.not_true, Bool.false_or] at hnb
        intro e he ⟨h1', h2'⟩
        have he1 := array_all_sound hnb e he
        rw [htargetLab u hult e he] at h2'
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1'),
            Std.HashSet.contains_iff_mem.mpr h2'] at he1; cases he1
  have hnotDeact_of_nomNode : ∀ {j r a},
      st.nodeOf[j]? = some r → c.table.nodes.getD j .top = .atom (.nom a true) →
      overrideLookup g.nomOverrides r = none → isDeactivated g r = false := by
    intro j r a hno hnd hov
    simp only [isDeactivated, isOverridden, hov, Option.isSome_none, Bool.false_or]
    cases hcont : g.nomDeact.contains r with
    | false => rfl
    | true =>
      exfalso
      have hpos := (hdeactEntry r (mem_of_contains_array hcont)).2.2
      have hrep := (hcl.nodeOfWf j r hno).2
      rw [hrep] at hpos
      simp [isPosNomConcept, hnd] at hpos
  have hnotDeact_of_nomLookup : ∀ {j r a},
      st.nodeOf[j]? = some r → c.table.lookup (.nom a true) = some j →
      overrideLookup g.nomOverrides r = none → isDeactivated g r = false := by
    intro j r a hno hlk hov
    simp only [isDeactivated, isOverridden, hov, Option.isSome_none, Bool.false_or]
    cases hcont : g.nomDeact.contains r with
    | false => rfl
    | true =>
      exfalso
      have hpos := (hdeactEntry r (mem_of_contains_array hcont)).2.2
      have hrep := (hcl.nodeOfWf j r hno).2
      have hcpt := Table.lookup_spec hlk
      rw [hrep] at hpos
      simp [isPosNomConcept, hcpt] at hpos
  have hstHasNom_iff : ∀ v, ActiveNode st crit v →
      (ctx.stHasNom.getD v false = true ↔ hasPosNom c st v) := by
    intro v hv
    rw [(hstNodeV v hv).1]
    exact hasPosNomList_iff c (hcl.labelListIff v hv)
  have htargetNom_iff : ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      ((match e.target with
        | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
        | .satNode v => ctx.stHasNom.getD v false) = true ↔
       hasPosNom c (graftState st g) (resolveTarget n e.target)) := by
    intro u hu e he
    have ht := hlocEdgeTgt u hu e he
    cases hte : e.target with
    | localNode u' =>
      rw [hte] at ht; simp only [resolveTarget]
      rw [hasPosNom_graft_ge c hcl.labelsSize hglabS ht.1]
      exact hasPosNomList_iff c (hlocSync u' ht.1).1
    | satNode v =>
      rw [hte] at ht; simp only [resolveTarget]
      rw [hasPosNom_graft_lt c hcl.labelsSize ht.1.1]
      exact hstHasNom_iff v ht.1
  -- Helper: `hasNonSimpleChar = true` whenever any non-simple characteristic holds
  have hnonSimple_true :
      ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
       (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
       (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
       (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
         (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
      ctx.hasNonSimpleChar = true := by
    intro hns
    cases hflag : ctx.hasNonSimpleChar with
    | true => rfl
    | false =>
      rw [hflag, Bool.false_or] at hnonSimpleOk
      simp only [Bool.and_eq_true] at hnonSimpleOk
      obtain ⟨⟨⟨hirr, hasy⟩, hdisj⟩, hself⟩ := hnonSimpleOk
      exfalso
      rcases hns with ⟨r, hr, haff⟩ | ⟨r, hr, haff⟩ | ⟨rs, hrs, haff | haff⟩ | ⟨r, pos, ⟨k, hk, hck, hpos⟩, haff⟩
      · have h1 := List.all_eq_true.mp hirr r hr
        cases hlk : c.table.lookupRole (r, false) with
        | none => rw [hlk] at h1; cases h1
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1) (heq.symm ▸ haff)
      · have h1 := List.all_eq_true.mp hasy r hr
        cases hlk : c.table.lookupRole (r, false) with
        | none => rw [hlk] at h1; cases h1
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1) (heq.symm ▸ haff)
      · have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hdisj rs hrs)
        cases hlk : c.table.lookupRole rs.1 with
        | none => rw [hlk] at h1; cases h1.1
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1.1) (heq.symm ▸ haff)
      · have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hdisj rs hrs)
        cases hlk : c.table.lookupRole rs.2 with
        | none => rw [hlk] at h1; cases h1.2
        | some ρ =>
          rw [hlk] at h1
          have hspec := Table.lookupRole_spec hlk
          have hlt := Table.lt_of_getElem? hspec
          have heq := c.role_eq_of_getElem? hspec
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simpa using h1.2) (heq.symm ▸ haff)
      · have hcc := hcore.conceptsCore k hk
        rw [hck] at hcc
        obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp hcc.2
        have hspec := Table.lookupRole_spec hlk
        have hlt := Table.lt_of_getElem? hspec
        have heq := c.role_eq_of_getElem? hspec
        cases hm : ctx.affSet.contains ρ with
        | false =>
          exact not_affected_of_not_mem_affSet c hcore haffOk hlt (by simp [hm]) (heq.symm ▸ haff)
        | true =>
          rw [selfCharAffected_of hk hck hpos hlk hm] at hself
          cases hself
  -- Helper: `charsOk` unpack
  obtain ⟨⟨⟨⟨⟨⟨hchAsy, hchDisj⟩, hchIrr⟩, hchRef⟩, hchSelf⟩, hchDiff⟩, hchNegObj⟩ := hcharsOk
  -- Helper: `decidedAt` soundness
  have hdecided_sound : ∀ {lab : Std.HashSet Nat} {d : Nat},
      d < c.table.concepts.size →
      (lab.contains d || match ctx.dualOf.getD d none with
        | some nd => lab.contains nd | none => false) = true →
      d ∈ lab ∨ ∃ nd ∈ lab, c.concept nd = (c.concept d).dual := by
    intro lab d hdlt h
    rw [hdualEq d hdlt] at h
    rcases Bool.or_eq_true_iff.mp h with hd | hnd
    · exact .inl (Std.HashSet.contains_iff_mem.mp hd)
    · cases hlk : c.table.lookup (c.concept d).dual with
      | none => rw [hlk] at hnd; cases hnd
      | some nd =>
        rw [hlk] at hnd
        exact .inr ⟨nd, Std.HashSet.contains_iff_mem.mp hnd,
          c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
  have hgraftLabelListIff : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v → ∀ j,
      j ∈ ((graftState st g).labelList.getD v #[]).toList ↔ j ∈ (graftState st g).labels.getD v {} := by
    intro v hv j
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
    · rw [hll_lt v hvlt, hlab_lt v hvlt]; exact hcl.labelListIff v hvSt j
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hll_ge u hu, hlab_ge u hu]; exact (hlocSync u hu).1 j
  have hgraftNomCoo : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ j ∈ (graftState st g).labels.getD v {}, ∀ a,
        c.table.nodes.getD j .top = .atom (.nom a true) →
        ∃ r, (graftState st g).nodeOf[j]? = some r ∧
          ActiveNode (graftState st g) (graftCrit crit g) r ∧
          (∀ k, k ∈ (graftState st g).labels.getD v {} ↔ k ∈ (graftState st g).labels.getD r {}) := by
    intro v hv j hj a hnd
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNotDeact⟩ | ⟨hge, hlt⟩
    · rw [hlab_lt v hvlt] at hj
      obtain ⟨r, hno, hrAct, hiff⟩ := hcl.nomCoo v hvSt j hj a hnd
      have hrNotOv : overrideLookup g.nomOverrides r = none := by
        cases hov : overrideLookup g.nomOverrides r with
        | none => rfl
        | some u =>
          exfalso
          obtain ⟨_, _, husers, _⟩ := hovEntry r u hov
          by_cases heq : r = v
          · subst heq
            have : isDeactivated g r = true := by simp [isDeactivated, isOverridden, hov]
            rw [this] at hvNotDeact; cases hvNotDeact
          · have href := (hstOvInfo v hvSt).1 j ((hcl.labelListIff v hvSt j).mpr hj) a r hnd hno heq
            have := husers v href
            rw [this] at hvNotDeact; cases hvNotDeact
      have hno' : (graftState st g).nodeOf[j]? = some r := by
        simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hrNotOv]
      refine ⟨r, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno hnd hrNotOv⟩), fun k => ?_⟩
      rw [hlab_lt v hvlt, hlab_lt r hrAct.1]; exact hiff k
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hlab_ge u hu] at hj
      have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
      simp only [Bool.and_eq_true] at h1
      have hn := h1.2; rw [hnd] at hn
      cases hno : st.nodeOf[j]? with
      | none => rw [hno] at hn; cases hn
      | some r =>
        rw [hno] at hn; dsimp only at hn
        cases hov : overrideLookup g.nomOverrides r with
        | some u_r =>
          rw [hov] at hn; dsimp only at hn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
          have hu_rLt := hn.1
          have hno' : (graftState st g).nodeOf[j]? = some (n + u_r) := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
          refine ⟨n + u_r, hno', (hact_iff (n + u_r)).mpr (.inr ⟨by omega, by omega⟩), fun k => ?_⟩
          rw [hlab_ge u hu, hlab_ge u_r hu_rLt]
          rcases Bool.or_eq_true_iff.mp hn.2 with heqU | hbi
          · have huEq := beq_iff_eq.mp heqU; subst huEq; exact Iff.rfl
          · obtain ⟨hsub1, hsub2⟩ := Bool.and_eq_true_iff.mp hbi
            constructor
            · intro hk
              exact Std.HashSet.contains_iff_mem.mp (array_all_sound hsub1 k ((hlocSync u hu).1 k |>.mpr hk))
            · intro hk
              exact Std.HashSet.contains_iff_mem.mp (array_all_sound hsub2 k ((hlocSync u_r hu_rLt).1 k |>.mpr hk))
        | none =>
          rw [hov] at hn; dsimp only at hn
          simp only [Bool.and_eq_true] at hn
          have hrAct := isActiveB_iff.mp hn.1.1
          have hno' : (graftState st g).nodeOf[j]? = some r := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
          refine ⟨r, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno hnd hov⟩), fun k => ?_⟩
          rw [hlab_ge u hu, hlab_lt r hrAct.1]
          constructor
          · intro hk
            exact Std.HashSet.contains_iff_mem.mp (array_all_sound hn.1.2 k ((hlocSync u hu).1 k |>.mpr hk))
          · intro hk
            exact Std.HashSet.contains_iff_mem.mp (array_all_sound hn.2 k ((hcl.labelListIff r hrAct k).mpr hk))
  -- Nominal-collapse lemmas for `graftState st g` (used whenever `ctx.auto? = some auto`).
  have hstNomCanon : ∀ auto, ctx.auto? = some auto →
      (∀ v, ActiveNode st crit v → ctx.stCanonArr.getD v v = canonNom c st crit v) ∧
      (∀ v, ActiveNode st crit v → v ∈ (ctx.stNomMembers.getD (canonNom c st crit v) #[]).toList) := by
    intro auto ha
    have h1 := hstNomCanonOk; rw [ha] at h1
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have h2 := parAllRange4_sound h1 v hv.1
      rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at h2
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).1
    · have h2 := parAllRange4_sound h1 v hv.1
      rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at h2
      exact mem_of_contains_array (Bool.and_eq_true_iff.mp h2).2
  have hcanonGraftLt : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = canonNom c st crit v := by
    intro v hvSt hvNd
    refine canonNom_graft_lt c hcl.clashedSize hcl.critSize hcl.labelListSize hcl.nodeOfWf hvSt.1 ?_
    intro j hj hjlt a hca r hno
    have hjLab : j ∈ st.labels.getD v {} := (hcl.labelListIff v hvSt j).mp hj
    have hnd : c.table.nodes.getD j .top = .atom (.nom a true) := by
      have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
      have hok := c.wf.nodes j hjN
      unfold Table.NodeOK at hok
      rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
      have hcj : c.table.concepts[j] = .nom a true := by
        simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
      rw [hcj] at hok
      cases hn : c.table.nodes[j] <;> simp [hn] at hok
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
      all_goals obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
    have hrNotOv : overrideLookup g.nomOverrides r = none := by
      cases hov : overrideLookup g.nomOverrides r with
      | none => rfl
      | some u =>
        exfalso
        obtain ⟨_, _, husers, _⟩ := hovEntry r u hov
        by_cases heq : r = v
        · subst heq
          have : isDeactivated g r = true := by simp [isDeactivated, isOverridden, hov]
          rw [this] at hvNd; cases hvNd
        · have href := (hstOvInfo v hvSt).1 j hj a r hnd hno heq
          have := husers v href
          rw [this] at hvNd; cases hvNd
    exact ⟨hrNotOv, hnotDeact_of_nomNode hno hnd hrNotOv⟩
  have hstCanGraft : ∀ auto, ctx.auto? = some auto →
      ∀ v, ActiveNode st crit v → isDeactivated g v = false →
      canonNom c (graftState st g) (graftCrit crit g) v = ctx.stCanonArr.getD v v ∧
      ctx.stCanonArr.getD v v < n := by
    intro auto ha v hvSt hvNd
    have hcan := (hstNomCanon auto ha).1 v hvSt
    have hspec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo hvSt
    exact ⟨(hcanonGraftLt v hvSt hvNd).trans hcan.symm, hcan ▸ hspec.1.1⟩
  have hlocCanGraft : ∀ auto, ctx.auto? = some auto →
      ∀ u, u < m →
      canonNom c (graftState st g) (graftCrit crit g) (n + u) =
        resolveTarget n (locTbl.canonArr.getD u (.localNode u)) ∧
      (∀ u', locTbl.canonArr.getD u (.localNode u) = .localNode u' →
        u' < m ∧ u ∈ (locTbl.members.getD u' #[]).toList) ∧
      (∀ r, locTbl.canonArr.getD u (.localNode u) = .satNode r → r < n) := by
    intro auto ha u hu
    have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, ha]
    have h1 := hlocCanonOk; rw [ha] at h1
    have h2 := parAllRange4_sound h1 u hu
    obtain ⟨heqB, hcase⟩ := Bool.and_eq_true_iff.mp h2
    have heq : locTbl.canonArr.getD u (.localNode u) = localCanon c st crit g u := by
      rw [hlocTblEq]; exact beq_iff_eq.mp heqB
    refine ⟨?_, ?_, ?_⟩
    · rw [heq]; exact (resolveTarget_localCanon c hcl.clashedSize hcl.critSize hcl.labelListSize hgllS hcl.nodeOfWf hu).symm
    · intro u' hu'
      rw [heq] at hu'; rw [hu'] at hcase
      obtain ⟨hlt, hmem⟩ := Bool.and_eq_true_iff.mp hcase
      exact ⟨decide_eq_true_eq.mp hlt, by rw [hlocTblEq]; exact mem_of_contains_array hmem⟩
    · intro r hr
      rw [heq] at hr; rw [hr] at hcase
      exact (isActiveB_iff.mp (Bool.and_eq_true_iff.mp hcase).1).1
  have htargetCanEq : ∀ auto, ctx.auto? = some auto →
      ∀ u, u < m → ∀ e ∈ (g.out.getD u #[]).toList,
      canonNom c (graftState st g) (graftCrit crit g) (resolveTarget n e.target) =
        resolveTarget n (targetCanon ctx locTbl e.target) := by
    intro auto ha u hu e he
    have hb := hlocEdgeTgt u hu e he
    cases ht : e.target with
    | satNode v =>
      rw [ht] at hb
      simp only [resolveTarget, targetCanon]
      exact (hstCanGraft auto ha v hb.1 hb.2).1
    | localNode u₀ =>
      rw [ht] at hb
      simp only [resolveTarget, targetCanon]
      exact (hlocCanGraft auto ha u₀ hb.1).1
  -- Helper: build `AutoAllClosed` on `graftState st g` when `ctx.auto? = some auto`
  have hAutoAllClosed : ∀ (auto : RoleAuto), ctx.auto? = some auto →
      ∀ (ρ' g' : Nat),
      ∀ v,
      (auto.nullable.getD (auto.init.getD ρ' 0) false = true →
        g' ∈ (graftState st g).labels.getD (canonNom c (graftState st g) (graftCrit crit g) v) {}) →
      (∀ a w', ActiveNode (graftState st g) (graftCrit crit g) w' →
        canonNom c (graftState st g) (graftCrit crit g) w' = w' →
        CanonGraphStep c (graftState st g) (graftCrit crit g)
          (canonNom c (graftState st g) (graftCrit crit g) v) a w' →
        ∀ q', (auto.step.getD (auto.init.getD ρ' 0) {})[a]? = some q' →
        (w' < n ∧ (w', q') ∈ ctx.visByPair.getD (ρ', g') {}) ∨
        (∃ u' < m, w' = n + u' ∧ (u', q') ∈ locAllVis.getD (ρ', g') {})) →
      AutoAllClosed c (graftState st g) (graftCrit crit g) auto v ρ' g' := by
    intro auto hautoEq ρ' g' v hvNull hvStep
    have hchAll := hchainAllOk
    have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
    have hlocVisEq : locAllVis = buildLocalAllVis c c.index ctx g locInn locTbl auto := by
      simp only [locAllVis, hautoEq]
    rw [hautoEq] at hchAll
    obtain ⟨hlocVisOk, hgraftStepOk⟩ := Bool.and_eq_true_iff.mp hchAll
    rw [← hlocTblEq] at hlocVisOk hgraftStepOk
    obtain ⟨hstCanEq, hstMem⟩ := hstNomCanon auto hautoEq
    have hstVisClosed : ∀ u q, (u, q) ∈ ctx.visByPair.getD (ρ', g') {} →
        ActiveNode st crit u ∧
        canonNom c st crit u = u ∧
        (ρ', g', q) ∈ (ctx.visByNode.getD u #[]).toList ∧
        (auto.nullable.getD q false = true → g' ∈ st.labels.getD u {}) ∧
        (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
          CanonGraphStep c st crit u a u' →
          ∀ q', (auto.step.getD q {})[a]? = some q' → (u', q') ∈ ctx.visByPair.getD (ρ', g') {}) := by
      intro u q huq
      obtain ⟨stVis, hget, hmem⟩ := mem_getD_hashMap_hashSet huq
      cases hha : ctx.hasActiveChainAll with
      | false =>
        rw [hha] at hvisOk; simp only [Bool.not_false, ↓reduceIte] at hvisOk
        have hfalse := allHashMap_sound hvisOk (ρ', g') stVis hget
        cases hfalse
      | true =>
        rw [hha] at hvisOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hautoEq] at hvisOk
        have h1 := allHashSet_sound (allHashMap_sound hvisOk (ρ', g') stVis hget) (u, q) hmem
        simp only [Bool.and_eq_true] at h1
        have huAct := isActiveB_iff.mp h1.1.1.1.1
        have huCan : canonNom c st crit u = u := (hstCanEq u huAct).symm.trans (beq_iff_eq.mp h1.1.1.1.2)
        refine ⟨huAct, huCan, mem_of_contains_array h1.1.1.2, ?_, ?_⟩
        · intro hnull
          rw [hnull] at h1; exact Std.HashSet.contains_iff_mem.mp (by simpa using h1.1.2)
        · intro a u' hu'Act hu'Can hstep q' hq'
          have hst1 := allStCanonGraphSteps_sound c hstCanEq hstMem h1.2 hstep
          rw [isActiveB_iff.mpr hu'Act, hstCanEq u' hu'Act, hu'Can, beq_self_eq_true,
            Bool.and_self, Bool.not_true, Bool.false_or, hq'] at hst1
          rw [Std.HashMap.getD_eq_getD_getElem?, hget]
          exact Std.HashSet.contains_iff_mem.mp hst1
    refine ⟨fun w q =>
      (w = canonNom c (graftState st g) (graftCrit crit g) v ∧ q = auto.init.getD ρ' 0) ∨
      (w < n ∧ (w, q) ∈ ctx.visByPair.getD (ρ', g') {}) ∨
      (∃ u < m, w = n + u ∧ (u, q) ∈ locAllVis.getD (ρ', g') {}),
      .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · -- nullable → g' ∈ labels
      intro w q hR hnull
      rcases hR with ⟨rfl, rfl⟩ | ⟨hwlt, hmem⟩ | ⟨u, hu, rfl, hmem⟩
      · exact hvNull hnull
      · have ⟨_, _, _, huNull, _⟩ := hstVisClosed w q hmem
        rw [hlab_lt w hwlt]; exact huNull hnull
      · rw [hlocVisEq] at hmem
        obtain ⟨lvis, hget, hmem'⟩ := mem_getD_hashMap_hashSet hmem
        have h1 := allHashSet_sound (allHashMap_sound hlocVisOk (ρ', g') lvis hget) (u, q) hmem'
        simp only [Bool.and_eq_true] at h1
        rw [hnull] at h1
        rw [hlab_ge u hu]
        exact Std.HashSet.contains_iff_mem.mp (by simpa using h1.1.2)
    · -- CanonGraphStep closure
      intro w q hR a w' hw'Act hw'Can hstep q' hq'
      rcases hR with ⟨rfl, rfl⟩ | ⟨hwlt, hmem⟩ | ⟨u, hu, rfl, hmem⟩
      · exact .inr (hvStep a w' hw'Act hw'Can hstep q' hq')
      · -- `w < n` and `(w, q) ∈ stVis`
        have ⟨hwAct, hwCan, hvisNode, _, hwStStep⟩ := hstVisClosed w q hmem
        rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨x, ρ_in, hxAct, hxCan, hin, rfl⟩
        · rw [hlo_lt w' hwlt] at hlo
          exact .inr (.inl ⟨hwlt, hwStStep a w' hwAct hwCan (.inl ⟨rfl, hlo⟩) q' hq'⟩)
        · rw [hout_lt w hwlt] at he
          rcases (hact_iff e.target).mp htAct with ⟨_, htSt, htNd⟩ | ⟨hge, _⟩
          · have hcanEq := hcanonGraftLt e.target htSt htNd
            have hspec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo htSt
            rw [hcanEq]
            exact .inr (.inl ⟨hspec.1.1, hwStStep e.role (canonNom c st crit e.target) hspec.1 hspec.2.2.2
              (.inr (.inl ⟨e, he, htSt, rfl, rfl⟩)) q' hq'⟩)
          · have := (hcl.activeOut w hwAct e he).1; omega
        · rcases (hact_iff x).mp hxAct with ⟨hxlt, hxSt, hxNd⟩ | ⟨hge, hlt⟩
          · have hxCanSt : canonNom c st crit x = w := (hcanonGraftLt x hxSt hxNd).symm.trans hxCan
            simp only [graftState] at hin
            rw [mem_graftInn_lt hxlt] at hin
            rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
            · have hw'lt : w' < n := ((hstNodeV x hxSt).2.2.1 (ρ_in, w') hinSt).1
              rcases (hact_iff w').mp hw'Act with ⟨_, hw'St, hw'Nd⟩ | ⟨hge', _⟩
              · have hw'CanSt : canonNom c st crit w' = w' := (hcanonGraftLt w' hw'St hw'Nd).symm.trans hw'Can
                exact .inr (.inl ⟨hw'lt, hwStStep (c.index.inverse.getD ρ_in ρ_in) w' hw'St hw'CanSt
                  (.inr (.inr ⟨x, ρ_in, hxSt, hxCanSt, hinSt, rfl⟩)) q' hq'⟩)
              · omega
            · have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
              have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
              subst hpair1; subst hpair2
              have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                rw [hcu.1] at hw'Can
                cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                | satNode r =>
                  have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                | localNode u1 =>
                  rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                  have : u1 = u₀ := by omega
                  rw [this]
              have htgCan : targetCanon ctx locTbl e.target = .satNode w := by
                have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                rw [hres, hxCan] at h1
                cases hte : targetCanon ctx locTbl e.target with
                | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
              have hg0 := parAllRange4_sound hgraftStepOk u₀ hu₀
              simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
              have hg1 := array_all_sound hg0 e he
              rw [htgCan] at hg1
              have hg2 := (Bool.and_eq_true_iff.mp hg1).2
              have hg3 := array_all_sound hg2 (ρ', g', q) hvisNode
              dsimp only at hg3
              rw [hq'] at hg3
              exact .inr (.inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg3⟩)
          · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < m, x = n + u_x := ⟨x - n, by omega, by omega⟩
            simp only [graftState] at hin
            rw [mem_graftInn_ge hu_x] at hin
            obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
            have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
            have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
            subst hpair1; subst hpair2
            have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
              have hcu := hlocCanGraft auto hautoEq u₀ hu₀
              rw [hcu.1] at hw'Can
              cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
              | satNode r =>
                have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
              | localNode u1 =>
                rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                have : u1 = u₀ := by omega
                rw [this]
            have htgCan : targetCanon ctx locTbl e.target = .satNode w := by
              have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
              rw [hres, hxCan] at h1
              cases hte : targetCanon ctx locTbl e.target with
              | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
              | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
            have hg0 := parAllRange4_sound hgraftStepOk u₀ hu₀
            simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
            have hg1 := array_all_sound hg0 e he
            rw [htgCan] at hg1
            have hg2 := (Bool.and_eq_true_iff.mp hg1).2
            have hg3 := array_all_sound hg2 (ρ', g', q) hvisNode
            dsimp only at hg3
            rw [hq'] at hg3
            exact .inr (.inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg3⟩)
      · -- `w = n + u` and `(u, q) ∈ lvis`
        rw [hlocVisEq] at hmem
        obtain ⟨lvis, hget, hmem'⟩ := mem_getD_hashMap_hashSet hmem
        have h1 := allHashSet_sound (allHashMap_sound hlocVisOk (ρ', g') lvis hget) (u, q) hmem'
        simp only [Bool.and_eq_true] at h1
        obtain ⟨tgt, hres, hstepOk, hsatLt⟩ := allLocalCanonGraphSteps_sound c hcl.clashedSize hcl.critSize
          hcl.outSize hgoutS hcl.loopsSize hgloS hu hlocEdgeTgt
          (hstCanGraft auto hautoEq) (hlocCanGraft auto hautoEq) h1.2 hstep
        rw [hq'] at hstepOk
        cases hte : tgt with
        | localNode u' =>
          rw [hte] at hres hstepOk; simp only [resolveTarget] at hres
          subst hres
          have hu'lt : u' < m := by
            rcases (hact_iff (n + u')).mp hw'Act with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
          have hu'Can : locTbl.canonArr.getD u' (.localNode u') = .localNode u' := by
            have hcu := hlocCanGraft auto hautoEq u' hu'lt
            rw [hcu.1] at hw'Can
            cases hte2 : locTbl.canonArr.getD u' (.localNode u') with
            | satNode r =>
              have := hcu.2.2 r hte2; rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can; omega
            | localNode u1 =>
              rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can
              have : u1 = u' := by omega
              rw [this]
          dsimp only at hstepOk
          rw [hu'Can, bne_self_eq_false, Bool.false_or] at hstepOk
          have hmemU' : (u', q') ∈ locAllVis.getD (ρ', g') {} := by
            rw [hlocVisEq, Std.HashMap.getD_eq_getD_getElem?, hget]
            exact Std.HashSet.contains_iff_mem.mp hstepOk
          exact .inr (.inr ⟨u', hu'lt, rfl, hmemU'⟩)
        | satNode v' =>
          rw [hte] at hres hstepOk; simp only [resolveTarget] at hres
          subst hres
          exact .inr (.inl ⟨hsatLt v' hte, Std.HashSet.contains_iff_mem.mp hstepOk⟩)
  -- Helper: build `AutoExistClosed` on `graftState st g` when `(k, r, f) ∈ ctx.chainExistTriples` and `k ∉ labels[v]`
  have hAutoExistClosed : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ k r f, (k, r, f) ∈ ctx.chainExistTriples.toList →
      r < c.table.roles.size →
      k ∉ (graftState st g).labels.getD v {} →
      ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c (graftState st g) (graftCrit crit g) auto v r f := by
    intro v hv k r f htrMem hrlt hkNotMem
    have hceNonEmpty : ctx.chainExistTriples.isEmpty = false := by
      cases hemp : ctx.chainExistTriples.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at htrMem; simp at htrMem
    rw [hceNonEmpty, ite_eq_right (by decide)] at hceOk hchainExistOk
    cases hautoEq : ctx.auto? with
    | none => rw [hautoEq] at hceOk; cases hceOk
    | some auto =>
      rw [hautoEq] at hceOk hchainExistOk
      have hcert := hautoCert auto hautoEq
      obtain ⟨hstCanEq, hstMem⟩ := hstNomCanon auto hautoEq
      simp only [Bool.and_eq_true] at hceOk
      obtain ⟨⟨⟨⟨⟨⟨hreachOk, haccMapOk⟩, hinitMapOk⟩, hrevStepOk⟩, hwitBaseOk⟩,
        hwitStepOk⟩, hwitInitOk⟩ := hceOk
      let locWit := buildLocalChainExist c.index ctx g locInn locTbl auto
      have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
      simp only [Bool.and_eq_true] at hchainExistOk
      obtain ⟨⟨⟨hlocBaseOk, hgraftInOk⟩, hlocWitStepOk⟩, hlocWitInitOk⟩ := hchainExistOk
      rw [← hlocTblEq] at hlocBaseOk hgraftInOk hlocWitStepOk hlocWitInitOk
      have hrReach := Bool.and_eq_true_iff.mp (array_all_sound hreachOk (k, r, f) htrMem)
      have hinitInR : auto.init.getD r 0 ∈ ctx.reachByRole.getD r {} :=
        Std.HashSet.contains_iff_mem.mp hrReach.1
      have hrStepClosed : ∀ q ∈ ctx.reachByRole.getD r {},
          q ∈ ctx.relStates ∧ ∀ aq ∈ (auto.stepList.getD q #[]).toList, aq.2 ∈ ctx.reachByRole.getD r {} := by
        intro q hq
        have h1 := Bool.and_eq_true_iff.mp (allHashSet_sound hrReach.2 q hq)
        exact ⟨Std.HashSet.contains_iff_mem.mp h1.1,
          fun aq haq => Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 aq haq)⟩
      have hreachInfo : ∀ q, AutoReach auto (auto.init.getD r 0) q →
          q ∈ ctx.reachByRole.getD r {} ∧ q ∈ ctx.relStates ∧ q < auto.numStates :=
        fun _ h => autoReach_reachByRole c hcert.wf hrlt hinitInR hrStepClosed h
      have hkInitAF : k ∈ (ctx.initToChainAntesF.getD (auto.init.getD r 0, f) #[]).toList :=
        mem_of_contains_array (array_all_sound hinitMapOk (k, r, f) htrMem)
      refine ⟨auto, hcert,
        fun w q =>
          (w < n ∧ f ∈ ctx.witnessedAt.getD (w, q) {}) ∨
          (∃ u < m, w = n + u ∧ f ∈ locWit.getD (u, q) {}),
        ?_, ?_, ?_⟩
      · -- `¬ B (canonNom v) (auto.init.getD r 0)`
        have hcvSpec := canonNom_spec_of_nomCoo c hgraftLabelListIff hgraftNomCoo hv
        have hkNotCv : k ∉ (graftState st g).labels.getD (canonNom c (graftState st g) (graftCrit crit g) v) {} :=
          fun hk => hkNotMem ((hcvSpec.2.2.1 k).mpr hk)
        rintro (⟨hcvlt, hwit⟩ | ⟨u, hu, hcvEq, hwit⟩)
        · have hcvSt : ActiveNode st crit (canonNom c (graftState st g) (graftCrit crit g) v) := by
            rcases (hact_iff _).mp hcvSpec.1 with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          have h1 := allHashMap_sound hwitInitOk (canonNom c (graftState st g) (graftCrit crit g) v, auto.init.getD r 0) fs hget
          rw [isActiveB_iff.mpr hcvSt, Bool.not_true, Bool.false_or] at h1
          have h2 := allHashSet_sound h1 f hfMem
          have hkMem := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hkInitAF)
          rw [hlab_lt _ hcvlt] at hkNotCv
          exact hkNotCv hkMem
        · obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          have h1 := allHashMap_sound hlocWitInitOk (u, auto.init.getD r 0) fs hget
          rw [decide_eq_true hu, Bool.not_true, Bool.false_or] at h1
          have h2 := allHashSet_sound h1 f hfMem
          have hkMem := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hkInitAF)
          rw [hcvEq, hlab_ge u hu] at hkNotCv
          exact hkNotCv hkMem
      · -- Accepting state with filler `f`
        intro w q hwAct hwCan hreach hnull hfMem
        have ⟨hqR, _, _⟩ := hreachInfo q hreach
        have hacc := allHashSet_sound (array_all_sound haccMapOk (k, r, f) htrMem) q hqR
        rw [hnull, Bool.not_true, Bool.false_or] at hacc
        have hqAcc : q ∈ (ctx.accStatesForFiller.getD f #[]).toList := mem_of_contains_array hacc
        rcases (hact_iff w).mp hwAct with ⟨hwlt, hwSt, hwNd⟩ | ⟨hge, hlt⟩
        · rw [hlab_lt w hwlt] at hfMem
          have hwCanSt : ctx.stCanonArr.getD w w = w :=
            (hstCanEq w hwSt).trans ((hcanonGraftLt w hwSt hwNd).symm.trans hwCan)
          have h1 := allRange_sound hwitBaseOk w hwlt
          rw [isActiveB_iff.mpr hwSt, hwCanSt] at h1
          simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
          have h2 := array_all_sound h1 f ((hcl.labelListIff w hwSt f).mpr hfMem)
          have h3 := array_all_sound h2 q hqAcc
          exact .inl ⟨hwlt, Std.HashSet.contains_iff_mem.mp h3⟩
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, w = n + u := ⟨w - n, by omega, by omega⟩
          rw [hlab_ge u hu] at hfMem
          have huCan : locTbl.canonArr.getD u (.localNode u) = .localNode u := by
            have hcu := hlocCanGraft auto hautoEq u hu
            rw [hcu.1] at hwCan
            cases hte : locTbl.canonArr.getD u (.localNode u) with
            | satNode r0 =>
              have := hcu.2.2 r0 hte; rw [hte] at hwCan; simp only [resolveTarget] at hwCan; omega
            | localNode u1 =>
              rw [hte] at hwCan; simp only [resolveTarget] at hwCan
              have : u1 = u := by omega
              rw [this]
          have h1 := allRange_sound hlocBaseOk u hu
          simp only [huCan, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1
          have h2 := array_all_sound h1 f ((hlocSync u hu).1 f |>.mpr hfMem)
          have h3 := array_all_sound h2 q hqAcc
          exact .inr ⟨u, hu, rfl, Std.HashSet.contains_iff_mem.mp h3⟩
      · -- Backward step closure
        intro w w' a q q' hwAct hwCan hw'Act hw'Can hreach hstep hautoStep hBw'
        have ⟨_, hqRel, hqlt⟩ := hreachInfo q hreach
        have hqInRev : q ∈ ((ctx.revStepMap.getD q' {}).getD a #[]).toList := by
          have ⟨hmemL, _⟩ := hcert.wf.stepMemList q hqlt a q' hautoStep
          exact mem_of_contains_array (array_all_sound (allRange_sound hrevStepOk q hqlt) (a, q') hmemL)
        rcases hBw' with ⟨hw'lt, hwit⟩ | ⟨u', hu', rfl, hwit⟩
        · -- `w' < n` and `f ∈ ctx.witnessedAt[(w', q')]`
          have ⟨hw'St, hw'Nd⟩ : ActiveNode st crit w' ∧ isDeactivated g w' = false := by
            rcases (hact_iff w').mp hw'Act with ⟨_, h1, h2⟩ | ⟨hge, _⟩
            · exact ⟨h1, h2⟩
            · omega
          have hw'CanSt : canonNom c st crit w' = w' := (hcanonGraftLt w' hw'St hw'Nd).symm.trans hw'Can
          obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          rcases hstep with ⟨rfl, hlo⟩ | ⟨x, hxAct, hxCan, hin⟩ | ⟨e, he, htAct, htCan, rfl⟩
          · rw [hlo_lt w hw'lt] at hlo
            have h1 := allStCanonRevGraphSteps_sound c hstCanEq hstMem
              (allHashMap_sound hwitStepOk (w, q') fs hget) (.inl ⟨rfl, hlo⟩)
            rw [isActiveB_iff.mpr hw'St, hstCanEq w hw'St, hw'CanSt, beq_self_eq_true,
              Bool.and_self, Bool.not_true, Bool.false_or] at h1
            have h2 := allHashSet_sound (array_all_sound h1 q hqInRev) f hfMem
            exact .inl ⟨hw'lt, Std.HashSet.contains_iff_mem.mp h2⟩
          · rcases (hact_iff x).mp hxAct with ⟨hxlt, hxSt, hxNd⟩ | ⟨hge, hlt⟩
            · have hxCanSt : canonNom c st crit x = w' := (hcanonGraftLt x hxSt hxNd).symm.trans hxCan
              simp only [graftState] at hin
              rw [mem_graftInn_lt hxlt] at hin
              rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
              · have hwlt : w < n := ((hstNodeV x hxSt).2.2.1 (a, w) hinSt).1
                rcases (hact_iff w).mp hwAct with ⟨_, hwSt, hwNd⟩ | ⟨hge', _⟩
                · have hwCanSt : canonNom c st crit w = w := (hcanonGraftLt w hwSt hwNd).symm.trans hwCan
                  have h1 := allStCanonRevGraphSteps_sound c hstCanEq hstMem
                    (allHashMap_sound hwitStepOk (w', q') fs hget) (.inr (.inl ⟨x, hxSt, hxCanSt, hinSt⟩))
                  rw [isActiveB_iff.mpr hwSt, hstCanEq w hwSt, hwCanSt, beq_self_eq_true,
                    Bool.and_self, Bool.not_true, Bool.false_or] at h1
                  have h2 := allHashSet_sound (array_all_sound h1 q hqInRev) f hfMem
                  exact .inl ⟨hwlt, Std.HashSet.contains_iff_mem.mp h2⟩
                · omega
              · have hpair1 : a = e.role := (Prod.mk.inj hpair).1
                have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
                subst hpair1; subst hpair2
                have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                  have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                  rw [hcu.1] at hwCan
                  cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                  | satNode r0 =>
                    have := hcu.2.2 r0 hte; rw [hte] at hwCan; simp only [resolveTarget] at hwCan; omega
                  | localNode u1 =>
                    rw [hte] at hwCan; simp only [resolveTarget] at hwCan
                    have : u1 = u₀ := by omega
                    rw [this]
                have htgCan : targetCanon ctx locTbl e.target = .satNode w' := by
                  have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                  rw [hres, hxCan] at h1
                  cases hte : targetCanon ctx locTbl e.target with
                  | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                  | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
                have h0 := allRange_sound hgraftInOk u₀ hu₀
                simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h0
                have h1 := array_all_sound h0 e he
                rw [htgCan] at h1
                have h2 := allHashSet_sound h1 q hqRel
                rw [hautoStep] at h2
                have h3 := allHashSet_sound h2 f hwit
                exact .inr ⟨u₀, hu₀, rfl, Std.HashSet.contains_iff_mem.mp h3⟩
            · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < m, x = n + u_x := ⟨x - n, by omega, by omega⟩
              simp only [graftState] at hin
              rw [mem_graftInn_ge hu_x] at hin
              obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
              have hpair1 : a = e.role := (Prod.mk.inj hpair).1
              have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
              subst hpair1; subst hpair2
              have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                rw [hcu.1] at hwCan
                cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                | satNode r0 =>
                  have := hcu.2.2 r0 hte; rw [hte] at hwCan; simp only [resolveTarget] at hwCan; omega
                | localNode u1 =>
                  rw [hte] at hwCan; simp only [resolveTarget] at hwCan
                  have : u1 = u₀ := by omega
                  rw [this]
              have htgCan : targetCanon ctx locTbl e.target = .satNode w' := by
                have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                rw [hres, hxCan] at h1
                cases hte : targetCanon ctx locTbl e.target with
                | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
              have h0 := allRange_sound hgraftInOk u₀ hu₀
              simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h0
              have h1 := array_all_sound h0 e he
              rw [htgCan] at h1
              have h2 := allHashSet_sound h1 q hqRel
              rw [hautoStep] at h2
              have h3 := allHashSet_sound h2 f hwit
              exact .inr ⟨u₀, hu₀, rfl, Std.HashSet.contains_iff_mem.mp h3⟩
          · rw [hout_lt w' hw'lt] at he
            rcases (hact_iff e.target).mp htAct with ⟨_, htSt, htNd⟩ | ⟨hge, _⟩
            · have htCanSt : canonNom c st crit e.target = w := (hcanonGraftLt e.target htSt htNd).symm.trans htCan
              have hspec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo htSt
              have hwSt : ActiveNode st crit w := htCanSt ▸ hspec.1
              have hwCanSt : canonNom c st crit w = w := htCanSt ▸ hspec.2.2.2
              have h1 := allStCanonRevGraphSteps_sound c hstCanEq hstMem
                (allHashMap_sound hwitStepOk (w', q') fs hget) (.inr (.inr ⟨e, he, htSt, htCanSt, rfl⟩))
              rw [isActiveB_iff.mpr hwSt, hstCanEq w hwSt, hwCanSt, beq_self_eq_true,
                Bool.and_self, Bool.not_true, Bool.false_or] at h1
              have h2 := allHashSet_sound (array_all_sound h1 q hqInRev) f hfMem
              exact .inl ⟨hwSt.1, Std.HashSet.contains_iff_mem.mp h2⟩
            · have := (hcl.activeOut w' hw'St e he).1; omega
        · -- `w' = n + u'` and `f ∈ locWit[(u', q')]`
          obtain ⟨fs, hget, hfMem⟩ := mem_getD_hashMap_hashSet hwit
          obtain ⟨tgt, hres, hstepOk, hsatLt⟩ := allLocalCanonRevGraphSteps_sound c hcl.clashedSize hcl.critSize
            hcl.outSize hgoutS hcl.loopsSize hgloS hu' hlocEdgeTgt
            (hstCanGraft auto hautoEq) (hlocCanGraft auto hautoEq)
            (allHashMap_sound hlocWitStepOk (u', q') fs hget) hstep
          cases hte : tgt with
          | localNode u =>
            rw [hte] at hres hstepOk; simp only [resolveTarget] at hres; subst hres
            have hu : u < m := by
              rcases (hact_iff (n + u)).mp hwAct with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
            have huCan : locTbl.canonArr.getD u (.localNode u) = .localNode u := by
              have hcu := hlocCanGraft auto hautoEq u hu
              rw [hcu.1] at hwCan
              cases hte2 : locTbl.canonArr.getD u (.localNode u) with
              | satNode r0 =>
                have := hcu.2.2 r0 hte2; rw [hte2] at hwCan; simp only [resolveTarget] at hwCan; omega
              | localNode u1 =>
                rw [hte2] at hwCan; simp only [resolveTarget] at hwCan
                have : u1 = u := by omega
                rw [this]
            dsimp only at hstepOk
            rw [huCan, bne_self_eq_false, Bool.false_or] at hstepOk
            have h1 := allHashSet_sound (array_all_sound hstepOk q hqInRev) f hfMem
            exact .inr ⟨u, hu, rfl, Std.HashSet.contains_iff_mem.mp h1⟩
          | satNode v0 =>
            rw [hte] at hres hstepOk; simp only [resolveTarget] at hres; subst hres
            have h1 := allHashSet_sound (array_all_sound hstepOk q hqInRev) f hfMem
            exact .inl ⟨hsatLt v0 hte, Std.HashSet.contains_iff_mem.mp h1⟩
  -- An active local parent exists whenever `locInn[u]` is non-empty
  have hlocParent : ∀ u, u < m → (!(locInn.getD u #[]).isEmpty) = true →
      ∃ ρ' w, (ρ', w) ∈ ((graftState st g).inn.getD (n + u) #[]).toList ∧
        ActiveNode (graftState st g) (graftCrit crit g) w := by
    intro u hu hne
    have hne' : (locInn.getD u #[]).toList ≠ [] := by
      intro hnil
      have : (locInn.getD u #[]) = #[] := array_eq_empty_of_toList_nil hnil
      rw [this] at hne; simp at hne
    obtain ⟨rp, hrp⟩ := List.exists_mem_of_ne_nil _ hne'
    have hb := array_all_sound (parAllRange4_sound hlocInnBwd u hu) rp hrp
    obtain ⟨hlt, hany⟩ := Bool.and_eq_true_iff.mp hb
    have hlt' : rp.2 < m := decide_eq_true_eq.mp hlt
    obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hany
    obtain ⟨hrole, htgt⟩ := Bool.and_eq_true_iff.mp hec
    have he₀ : (g.out.getD rp.2 #[])[idx] ∈ (g.out.getD rp.2 #[]).toList :=
      Array.mem_def.mp (Array.getElem_mem hidx)
    refine ⟨rp.1, n + rp.2, ?_, (hact_iff _).mpr (.inr ⟨by omega, by omega⟩)⟩
    simp only [graftState]
    rw [mem_graftInn_ge hu]
    refine ⟨rp.2, hlt', _, he₀, ?_, ?_⟩
    · rw [beq_iff_eq.mp htgt]; rfl
    · rw [beq_iff_eq.mp hrole]
  -- Saturation nodes failing `rootOkB` are listed in `ctx.stPredSet` ...
  have hpredMem : ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = false → v ∈ ctx.stPredSet := by
    intro v hv hr
    have hv1 := parAllRange4_sound hstNodesOk v hv.1
    rw [isActiveB_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at hv1
    simp only [Bool.and_eq_true] at hv1
    have h1 := hv1.1.1.1.1.1
    rw [hr, Bool.false_or] at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  -- ... and keep predecessor witnessing in the grafted graph (`predOk`).
  have hpredXfer : ∀ v, v < n → ActiveNode st crit v → isDeactivated g v = false →
      rootOkB c c.index st crit v = false → ∀ ρ f, PredSome c st crit v ρ f →
      PredSome c (graftState st g) (graftCrit crit g) v ρ f := by
    intro v hvlt hvSt hvNd hr ρ f hps
    obtain ⟨hnn, _, hall⟩ := hps
    have h1 := allHashSet_sound hpredOk v (hpredMem v hvSt hr)
    rw [hvNd, Bool.false_or] at h1
    obtain ⟨hno, hex⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex
    obtain ⟨hqa, hqnd⟩ := Bool.and_eq_true_iff.mp hcond
    have hq : (st.inn.getD v #[])[idx] ∈ (st.inn.getD v #[]).toList :=
      Array.mem_def.mp (Array.getElem_mem hidx)
    have hqAct := isActiveB_iff.mp hqa
    refine ⟨fun h => hnn ((hasPosNom_graft_lt c hcl.labelsSize hvlt).mp h),
      ⟨(st.inn.getD v #[])[idx].1, (st.inn.getD v #[])[idx].2, ?_,
        (hact_iff _).mpr (.inl ⟨hqAct.1, hqAct, by simpa using hqnd⟩)⟩, ?_⟩
    · simp only [graftState]; rw [mem_graftInn_lt hvlt]; exact .inl hq
    · intro ρ' w hin hwAct
      simp only [graftState] at hin
      rw [mem_graftInn_lt hvlt] at hin
      rcases hin with hin | ⟨u, hu, e, he, hres, _⟩
      · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ', w) hin).1
        rcases (hact_iff w).mp hwAct with ⟨_, hwSt, _⟩ | ⟨hge, _⟩
        · obtain ⟨hsup, hf⟩ := hall ρ' w hin hwSt
          exact ⟨hsup, by rw [hlab_lt w hwlt]; exact hf⟩
        · omega
      · exfalso
        have hu' : u < g.out.size := hgoutS ▸ hu
        have hgo : g.out.getD u #[] ∈ g.out.toList := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu', Option.getD_some]
          exact Array.mem_def.mp (Array.getElem_mem hu')
        have h2 := array_all_sound (array_all_sound hno _ hgo) e he
        rw [hres] at h2; simp at h2
  have hpredMinXfer : ∀ v, v < n → ActiveNode st crit v → isDeactivated g v = false →
      rootOkB c c.index st crit v = false → ∀ cnt ρ f, PredMin c st crit v cnt ρ f →
      PredMin c (graftState st g) (graftCrit crit g) v cnt ρ f := by
    intro v hvlt hvSt hvNd hr cnt ρ f ⟨hps, hrest⟩
    refine ⟨hpredXfer v hvlt hvSt hvNd hr ρ f hps, ?_⟩
    rcases hrest with hle | ⟨e, he, hsup, hf, hnn, hcnt⟩
    · exact .inl hle
    · have htlt := (hcl.outWf v hvSt e he).1
      exact .inr ⟨e, by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf,
        fun h => hnn ((hasPosNom_graft_lt c hcl.labelsSize htlt).mp h), hcnt⟩
  -- Generalized `someClosed` / `minClosed` (predecessor witnessing never at local node `0`)
  have hsomeGen : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ j ∈ (graftState st g).labels.getD v {}, ∀ ρ f, c.table.nodes.getD j .top = .some ρ f →
      (((ρ ∈ (graftState st g).loops.getD v {} ∧ f ∈ (graftState st g).labels.getD v {}) ∨
        ∃ e ∈ ((graftState st g).out.getD v #[]).toList,
          ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ (graftState st g).labels.getD e.target {}) ∨
       ((v < n ∨ allowPred = true ∧ v ≠ n) ∧ PredSome c (graftState st g) (graftCrit crit g) v ρ f)) := by
    intro v hv j hj ρ f hnd
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
    · rw [hlab_lt v hvlt] at hj
      have hsrc : ((ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
          ∃ e ∈ (st.out.getD v #[]).toList,
            ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
          (rootOkB c c.index st crit v = false ∧ PredSome c st crit v ρ f) := by
        cases hr : rootOkB c c.index st crit v with
        | true => exact .inl ((certifySatClosed_rootSomeOk c hcore hsatOk v hvSt hr).1 j hj ρ f hnd)
        | false =>
          rcases hcl.someClosed v hvSt j hj ρ f hnd with h | h | h
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr ⟨rfl, h⟩
      rcases hsrc with hsrc | ⟨hr, hps⟩
      rotate_left
      · exact .inr ⟨.inl hvlt, hpredXfer v hvlt hvSt hvNd hr ρ f hps⟩
      rcases hsrc with ⟨hlo, hf⟩ | ⟨e, he, hsup, hf⟩
      · exact .inl (.inl ⟨by rw [hlo_lt v hvlt]; exact hlo, by rw [hlab_lt v hvlt]; exact hf⟩)
      · have htlt := (hcl.outWf v hvSt e he).1
        exact .inl (.inr ⟨e, by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf⟩)
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hlab_ge u hu] at hj
      have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
      simp only [Bool.and_eq_true] at h1
      have hn := h1.2; rw [hnd] at hn
      rcases Bool.or_eq_true_iff.mp hn with hrest | hpred
      rotate_left
      · obtain ⟨⟨⟨⟨hap, hu0⟩, hnoNomB⟩, hincNe⟩, hincAll⟩ := by
          simpa only [Bool.and_eq_true] using hpred
        refine .inr ⟨.inr ⟨hap, by simp only [bne_iff_ne, ne_eq] at hu0; omega⟩, fun hnomU => ?_,
          hlocParent u hu hincNe, ?_⟩
        · have h1 := (hasPosNomList_iff c (hlocSync u hu).1).mpr
            ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
          rw [h1] at hnoNomB; cases hnoNomB
        · intro ρ' w hin _
          simp only [graftState] at hin
          rw [mem_graftInn_ge hu] at hin
          obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
          have hpair1 : ρ' = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htb := hlocEdgeBounds u₀ hu₀ e he
          have hinc : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
            cases hte : e.target with
            | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
            | localNode u' =>
              rw [hte] at htb hres; simp only [resolveTarget] at hres
              have : u' = u := by omega
              subst this; exact htb.2
          have hi := array_all_sound hincAll (e.role, u₀) hinc
          obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hi
          refine ⟨mem_of_contains_array hsup, ?_⟩
          rw [hlab_ge u₀ hu₀]
          exact Std.HashSet.contains_iff_mem.mp hf
      rcases Bool.or_eq_true_iff.mp hrest with hlo | hex
      · obtain ⟨hl, hf⟩ := Bool.and_eq_true_iff.mp hlo
        exact .inl (.inl ⟨by rw [hlo_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hl,
                    by rw [hlab_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hf⟩)
      · obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hex
        have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
          Array.mem_def.mp (Array.getElem_mem hidx)
        obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hec
        refine .inl (.inr ⟨toWitnessEdge n (g.out.getD u #[])[idx], ?_, mem_of_contains_array hsup, ?_⟩)
        · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
        · simp only [toWitnessEdge]; rw [htargetLab u hu _ he₀]; exact Std.HashSet.contains_iff_mem.mp hf
  have hminGen : ∀ v, ActiveNode (graftState st g) (graftCrit crit g) v →
      ∀ j ∈ (graftState st g).labels.getD v {}, ∀ cnt ρ f, c.table.nodes.getD j .top = .min cnt ρ f → cnt ≥ 1 →
      (MinOld c (graftState st g) (graftCrit crit g) v cnt ρ f ∨
        ((v < n ∨ allowPred = true ∧ v ≠ n) ∧ PredMin c (graftState st g) (graftCrit crit g) v cnt ρ f)) := by
    intro v hv j hj cnt ρ f hnd hge1
    rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
    · rw [hlab_lt v hvlt] at hj
      have hsrc : MinOld c st crit v cnt ρ f ∨ (rootOkB c c.index st crit v = false ∧ PredMin c st crit v cnt ρ f) := by
        cases hr : rootOkB c c.index st crit v with
        | true => exact .inl ((certifySatClosed_rootSomeOk c hcore hsatOk v hvSt hr).2 j hj cnt ρ f hnd hge1)
        | false => exact (hcl.minClosed v hvSt j hj cnt ρ f hnd hge1).imp id (fun h => ⟨rfl, h⟩)
      rcases hsrc with hsrc | ⟨hr, hpm⟩
      rotate_left
      · exact .inr ⟨.inl hvlt, hpredMinXfer v hvlt hvSt hvNd hr cnt ρ f hpm⟩
      refine .inl ?_
      rcases hsrc with
        ⟨rfl, hlo, hf⟩ | ⟨rfl, e, he, hsup, hf⟩ | ⟨e, he, hr, hf, hcnt⟩ |
        ⟨es, esNom, hndG, hesOk, hndN, hesNomOk, hsum⟩
      · exact .inl ⟨rfl, by rw [hlo_lt v hvlt]; exact hlo, by rw [hlab_lt v hvlt]; exact hf⟩
      · have htlt := (hcl.outWf v hvSt e he).1
        exact .inr (.inl ⟨rfl, e, by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf⟩)
      · exact .inr (.inr (.inl ⟨e, by rw [hout_lt v hvlt]; exact he, hr, hf, hcnt⟩))
      · refine .inr (.inr (.inr ⟨es, esNom, hndG, fun e heEs => ?_, ?_, fun e heEs => ?_, hsum⟩))
        · obtain ⟨he, hsup, hf, hnom⟩ := hesOk e heEs
          have htlt := (hcl.outWf v hvSt e he).1
          refine ⟨by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf, ?_⟩
          intro hnomG
          exact hnom ((hasPosNom_graft_lt c hcl.labelsSize htlt).mp hnomG)
        · have hmapEq : esNom.map (fun e => canonNom c (graftState st g) (graftCrit crit g) e.target) =
              esNom.map (fun e => canonNom c st crit e.target) := by
            refine List.map_congr_left fun e heEs => ?_
            obtain ⟨he, _, _, _⟩ := hesNomOk e heEs
            have hactT := hcl.activeOut v hvSt e he
            have hndT : isDeactivated g e.target = false := by
              cases hd : isDeactivated g e.target with
              | false => rfl
              | true =>
                exfalso
                have hni : ∀ pair ∈ (st.inn.getD e.target #[]).toList,
                    pair.2 = e.target ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true := by
                  unfold isDeactivated at hd
                  rcases Bool.or_eq_true_iff.mp hd with hovB | hcont
                  · unfold isOverridden at hovB
                    cases hov : overrideLookup g.nomOverrides e.target with
                    | none => rw [hov] at hovB; cases hovB
                    | some u => exact (hovEntry e.target u hov).2.1
                  · exact (hdeactEntry e.target (mem_of_contains_array hcont)).2.1
                have hinn := (hcl.outWf v hvSt e he).2.2.2.1
                rcases hni (e.role, v) hinn with hvEq | hnotAct | hvDeact
                · dsimp only at hvEq
                  rw [hvEq, hd] at hvNd; cases hvNd
                · exact hnotAct hvSt
                · dsimp only at hvDeact
                  rw [hvDeact] at hvNd; cases hvNd
            exact hcanonGraftLt e.target hactT hndT
          rw [hmapEq]; exact hndN
        · obtain ⟨he, hsup, hf, hnom⟩ := hesNomOk e heEs
          have htlt := (hcl.outWf v hvSt e he).1
          exact ⟨by rw [hout_lt v hvlt]; exact he, hsup, by rw [hlab_lt e.target htlt]; exact hf,
            (hasPosNom_graft_lt c hcl.labelsSize htlt).mpr hnom⟩
    · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
      rw [hlab_ge u hu] at hj
      have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
      simp only [Bool.and_eq_true] at h1
      have hn := h1.2; rw [hnd] at hn; dsimp only at hn
      rw [ite_eq_right (by simp; omega)] at hn
      rcases Bool.or_eq_true_iff.mp hn with hn | hpredM
      rotate_left
      · obtain ⟨⟨⟨⟨⟨hap, hu0⟩, hnoNomB⟩, hincNe⟩, hincAll⟩, hedgeB⟩ := by
          simpa only [Bool.and_eq_true] using hpredM
        refine .inr ⟨.inr ⟨hap, by simp only [bne_iff_ne, ne_eq] at hu0; omega⟩, ⟨fun hnomU => ?_,
          hlocParent u hu hincNe, ?_⟩, ?_⟩
        · have h1 := (hasPosNomList_iff c (hlocSync u hu).1).mpr
            ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
          rw [h1] at hnoNomB; cases hnoNomB
        · intro ρ' w hin _
          simp only [graftState] at hin
          rw [mem_graftInn_ge hu] at hin
          obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
          have hpair1 : ρ' = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htb := hlocEdgeBounds u₀ hu₀ e he
          have hinc : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
            cases hte : e.target with
            | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
            | localNode u' =>
              rw [hte] at htb hres; simp only [resolveTarget] at hres
              have : u' = u := by omega
              subst this; exact htb.2
          have hi := array_all_sound hincAll (e.role, u₀) hinc
          obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hi
          refine ⟨mem_of_contains_array hsup, ?_⟩
          rw [hlab_ge u₀ hu₀]
          exact Std.HashSet.contains_iff_mem.mp hf
        · rcases Bool.or_eq_true_iff.mp hedgeB with hle | hex
          · exact .inl (decide_eq_true_eq.mp hle)
          · obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hex
            have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
              Array.mem_def.mp (Array.getElem_mem hidx)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hec
            obtain ⟨⟨⟨hnomT, hsup⟩, hf⟩, hcnt⟩ := hec
            refine .inr ⟨toWitnessEdge n (g.out.getD u #[])[idx], ?_, mem_of_contains_array hsup, ?_, ?_, hcnt⟩
            · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
            · simp only [toWitnessEdge]; rw [htargetLab u hu _ he₀]; exact Std.HashSet.contains_iff_mem.mp hf
            · intro hnomG
              have htrue := (htargetNom_iff u hu _ he₀).mpr hnomG
              rw [htrue] at hnomT; cases hnomT
      refine .inl ?_
      rcases Bool.or_eq_true_iff.mp hn with h123 | h4
      · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
        · rcases Bool.or_eq_true_iff.mp h12 with hlo | hex
          · simp only [Bool.and_eq_true, beq_iff_eq] at hlo
            exact .inl ⟨hlo.1.1, by rw [hlo_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hlo.1.2,
                        by rw [hlab_ge u hu]; exact Std.HashSet.contains_iff_mem.mp hlo.2⟩
          · obtain ⟨hc1, hex⟩ := Bool.and_eq_true_iff.mp hex
            obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp hex
            have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
              Array.mem_def.mp (Array.getElem_mem hidx)
            obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hec
            refine .inr (.inl ⟨beq_iff_eq.mp hc1, toWitnessEdge n (g.out.getD u #[])[idx], ?_,
              mem_of_contains_array hsup, ?_⟩)
            · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
            · simp only [toWitnessEdge]; rw [htargetLab u hu _ he₀]; exact Std.HashSet.contains_iff_mem.mp hf
        · obtain ⟨idx, hidx, hec⟩ := Array.any_eq_true.mp h3
          have he₀ : (g.out.getD u #[])[idx] ∈ (g.out.getD u #[]).toList :=
            Array.mem_def.mp (Array.getElem_mem hidx)
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hec
          refine .inr (.inr (.inl ⟨toWitnessEdge n (g.out.getD u #[])[idx], ?_, hec.1.1, hec.1.2, hec.2⟩))
          rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
      · let okE : LocalEdge → Bool := fun e =>
          !(match e.target with
            | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
            | .satNode v' => ctx.stHasNom.getD v' false) &&
          (c.index.superRoles.getD e.role #[]).contains ρ &&
          (match e.target with
           | .localNode u' => g.labels.getD u' {}
           | .satNode v' => st.labels.getD v' {}).contains f
        let keyNom : LocalEdge → Nat := fun e => match e.target with
          | .localNode u' => resolveTarget n (localCanon c st crit g u')
          | .satNode v' => canonNom c st crit v'
        let okNom : LocalEdge → Bool := fun e =>
          (match e.target with
            | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
            | .satNode v' => ctx.stHasNom.getD v' false) &&
          (c.index.superRoles.getD e.role #[]).contains ρ &&
          (match e.target with
           | .localNode u' => g.labels.getD u' {}
           | .satNode v' => st.labels.getD v' {}).contains f
        let rawEs := collectMinWitnesses [] okE (g.out.getD u #[]).toList
        let rawNomEs := collectMinNomWitnesses [] keyNom okNom (g.out.getD u #[]).toList
        have hsumRaw : rawEs.foldl (fun acc e => acc + e.count) 0 + rawNomEs.length ≥ cnt :=
          decide_eq_true_eq.mp h4
        obtain ⟨hndRaw, hmemRaw⟩ := collectMinWitnesses_spec okE (g.out.getD u #[]).toList []
        obtain ⟨hndNomRaw, hmemNomRaw⟩ := collectMinNomWitnesses_spec keyNom okNom (g.out.getD u #[]).toList []
        refine .inr (.inr (.inr ⟨rawEs.map (toWitnessEdge n), rawNomEs.map (toWitnessEdge n),
          ?_, ?_, ?_, ?_, ?_⟩))
        · rw [List.map_map]; exact hndRaw
        · intro e he
          obtain ⟨e₀, he₀Raw, rfl⟩ := List.mem_map.mp he
          obtain ⟨he₀, hok₀, _⟩ := hmemRaw e₀ he₀Raw
          simp only [okE, Bool.and_eq_true] at hok₀
          refine ⟨?_, mem_of_contains_array hok₀.1.2, ?_, ?_⟩
          · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
          · simp only [toWitnessEdge]; rw [htargetLab u hu e₀ he₀]; exact Std.HashSet.contains_iff_mem.mp hok₀.2
          · intro hnomG
            have htrue := (htargetNom_iff u hu e₀ he₀).mpr hnomG
            rw [htrue] at hok₀; cases hok₀.1.1
        · rw [List.map_map]
          have hmapEq : rawNomEs.map ((fun e => canonNom c (graftState st g) (graftCrit crit g) e.target) ∘ toWitnessEdge n) =
              rawNomEs.map keyNom := by
            refine List.map_congr_left fun e₀ he₀Raw => ?_
            obtain ⟨he₀, _, _⟩ := hmemNomRaw e₀ he₀Raw
            simp only [Function.comp, toWitnessEdge, keyNom]
            cases htgt : e₀.target with
            | localNode u' =>
              have ht := hlocEdgeTgt u hu e₀ he₀
              rw [htgt] at ht
              exact (resolveTarget_localCanon c hcl.clashedSize hcl.critSize hcl.labelListSize hgllS hcl.nodeOfWf ht.1).symm
            | satNode v' =>
              have ht := hlocEdgeTgt u hu e₀ he₀
              rw [htgt] at ht
              exact hcanonGraftLt v' ht.1 ht.2
          rw [hmapEq]; exact hndNomRaw
        · intro e he
          obtain ⟨e₀, he₀Raw, rfl⟩ := List.mem_map.mp he
          obtain ⟨he₀, hok₀, _⟩ := hmemNomRaw e₀ he₀Raw
          simp only [okNom, Bool.and_eq_true] at hok₀
          refine ⟨?_, mem_of_contains_array hok₀.1.2, ?_, ?_⟩
          · rw [hout_ge u hu, Array.toList_map]; exact List.mem_map_of_mem he₀
          · simp only [toWitnessEdge]; rw [htargetLab u hu e₀ he₀]; exact Std.HashSet.contains_iff_mem.mp hok₀.2
          · exact (htargetNom_iff u hu e₀ he₀).mp hok₀.1.1
        · rw [List.foldl_map, List.length_map]; exact hsumRaw
  -- 3. Construct `SatClosed c (graftState st g) (graftCrit crit g)`
  refine ⟨{
    labelsSize := by simp [graftState, hcl.labelsSize, hglabS]
    labelListSize := by simp [graftState, hcl.labelListSize, hgllS]
    outSize := by simp [graftState, hcl.outSize, hgoutS]
    innSize := by simp [graftState, graftInn]
    loopsSize := by simp [graftState, hcl.loopsSize, hgloS]
    clashedSize := by simp [graftState, hcl.clashedSize]
    critSize := by simp [graftCrit, graftState, hcl.critSize]
    nodeOfWf := by
      intro k v hno
      simp only [graftState, graftNodeOf_getElem?, Option.map_eq_some_iff] at hno
      obtain ⟨v0, hno0, rfl⟩ := hno
      obtain ⟨hvlt, hrep⟩ := hcl.nodeOfWf k v0 hno0
      cases hov : overrideLookup g.nomOverrides v0 with
      | none =>
        exact ⟨by simp [graftState]; omega, (hrep_lt v0 hvlt).trans hrep⟩
      | some u =>
        obtain ⟨_, _, _, hult, hrepEq, _⟩ := hovEntry v0 u hov
        exact ⟨by simp [graftState]; omega, (hrep_ge u hult).trans (hrepEq.trans hrep)⟩
    labelInBounds := by
      intro v hv j hj
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.labelInBounds v hvSt j hj
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj; exact (hlocSync u hu).2.1 j hj
    repInLabels := by
      intro v hv
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hrep_lt v hvlt, hlab_lt v hvlt]; exact hcl.repInLabels v hvSt
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hrep_ge u hu, hlab_ge u hu]; exact (hlocSync u hu).2.2.1
    topInLabels := by
      intro v hv j hj
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt]; exact hcl.topInLabels v hvSt j hj
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu]; exact (hlocSync u hu).2.2.2 j hj
    labelListIff := hgraftLabelListIff
    outWf := by
      intro v hv e he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he
        obtain ⟨htlt, hrlt, hcnt, hinn, hfil⟩ := hcl.outWf v hvSt e he
        refine ⟨by simp [graftState]; omega, hrlt, hcnt, ?_, ?_⟩
        · simp only [graftState]; exact (mem_graftInn_lt htlt).mpr (.inl hinn)
        · rw [hlab_lt e.target htlt]; exact hfil
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hedges := (hnodeU u hu).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        have he1 := array_all_sound hedges.1.1 e₀ he₀
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he1
        have htb := hlocEdgeBounds u hu e₀ he₀
        have htlt : resolveTarget n e₀.target < (graftState st g).rep.size := by
          simp only [graftState, Array.size_append]
          cases hte : e₀.target with
          | localNode u' => rw [hte] at htb; simp only [resolveTarget]; omega
          | satNode v' => rw [hte] at htb; simp only [resolveTarget]; omega
        refine ⟨htlt, he1.1.1.1.1.1, he1.1.1.1.1.2, ?_, ?_⟩
        · simp only [graftState, toWitnessEdge]
          cases hte : e₀.target with
          | localNode u' =>
            rw [hte] at htb
            simp only [resolveTarget]
            exact (mem_graftInn_ge htb.1).mpr ⟨u, hu, e₀, he₀, by simp [hte, resolveTarget], rfl⟩
          | satNode v' =>
            rw [hte] at htb
            simp only [resolveTarget]
            exact (mem_graftInn_lt htb).mpr (.inr ⟨u, hu, e₀, he₀, by simp [hte, resolveTarget], rfl⟩)
        · simp only [toWitnessEdge]
          rw [htargetLab u hu e₀ he₀]
          exact Std.HashSet.contains_iff_mem.mp he1.1.1.1.2
    groupTargetEq := by
      intro v hv e₁ he₁ e₂ he₂ hgrp
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he₁ he₂
        exact hcl.groupTargetEq v hvSt e₁ he₁ e₂ he₂ hgrp
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he₁ he₂
        obtain ⟨a₁, ha₁, rfl⟩ := he₁
        obtain ⟨a₂, ha₂, rfl⟩ := he₂
        have hedges := (hnodeU u hu).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        have h1 := array_all_sound (array_all_sound hedges.1.2 a₁ ha₁) a₂ ha₂
        simp only [toWitnessEdge] at hgrp ⊢
        rw [hgrp, bne_self_eq_false, Bool.false_or] at h1
        rw [beq_iff_eq.mp h1]
    activeOut := by
      intro v hv e he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNotDeact⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he
        have ha := hcl.activeOut v hvSt e he
        have htNotDeact : isDeactivated g e.target = false := by
          cases hd : isDeactivated g e.target with
          | false => rfl
          | true =>
            exfalso
            have hni : ∀ pair ∈ (st.inn.getD e.target #[]).toList,
                pair.2 = e.target ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true := by
              unfold isDeactivated at hd
              rcases Bool.or_eq_true_iff.mp hd with hovB | hcont
              · unfold isOverridden at hovB
                cases hov : overrideLookup g.nomOverrides e.target with
                | none => rw [hov] at hovB; cases hovB
                | some u => exact (hovEntry e.target u hov).2.1
              · exact (hdeactEntry e.target (mem_of_contains_array hcont)).2.1
            have hinn := (hcl.outWf v hvSt e he).2.2.2.1
            rcases hni (e.role, v) hinn with hvEq | hnotAct | hvDeact
            · dsimp only at hvEq
              rw [hvEq, hd] at hvNotDeact; cases hvNotDeact
            · exact hnotAct hvSt
            · dsimp only at hvDeact
              rw [hvDeact] at hvNotDeact; cases hvNotDeact
        exact (hact_iff e.target).mpr (.inl ⟨ha.1, ha, htNotDeact⟩)
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have ht := hlocEdgeTgt u hu e₀ he₀
        simp only [toWitnessEdge]
        cases hte : e₀.target with
        | localNode u' =>
          rw [hte] at ht; simp only [resolveTarget]
          exact (hact_iff (n + u')).mpr (.inr ⟨by omega, by omega⟩)
        | satNode v' =>
          rw [hte] at ht; simp only [resolveTarget]
          exact (hact_iff v').mpr (.inl ⟨ht.1.1, ht.1, ht.2⟩)
    loopsWf := by
      intro v hv ρ hρ
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hρ; exact hcl.loopsWf v hvSt ρ hρ
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hρ
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := allHashSet_sound hlo.1.1.1.1.1.1.2 ρ hρ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1.1
    loopsUpClosed := by
      intro v hv ρ hρ s hs
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hρ ⊢; exact hcl.loopsUpClosed v hvSt ρ hρ s hs
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hρ ⊢
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := allHashSet_sound hlo.1.1.1.1.1.1.2 ρ hρ
        simp only [Bool.and_eq_true] at h1
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.2 s hs)
    loopsInvClosed := by
      intro v hv ρ hρ
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hρ ⊢; exact hcl.loopsInvClosed v hvSt ρ hρ
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hρ ⊢
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := allHashSet_sound hlo.1.1.1.1.1.1.2 ρ hρ
        simp only [Bool.and_eq_true] at h1
        exact Std.HashSet.contains_iff_mem.mp h1.2
    loopsReflexive := by
      intro v hv r hr ρ hlk
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt]; exact hcl.loopsReflexive v hvSt r hr ρ hlk
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu]
        have hch := List.all_eq_true.mp hchRef r hr
        rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound hlo.1.1.1.1.1.2 ρ (mem_of_contains_array hch))
    loopsIrref := by
      intro v hv r hr ρ hlk hmem
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hmem; exact hcl.loopsIrref v hvSt r hr ρ hlk hmem
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hmem
        have hch := List.all_eq_true.mp hchIrr r hr
        rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := array_all_sound hlo.1.1.1.1.2 ρ (mem_of_contains_array hch)
        rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
    loopsAsym := by
      intro v hv r hr ρ hlk hmem
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hmem; exact hcl.loopsAsym v hvSt r hr ρ hlk hmem
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hmem
        have hch := List.all_eq_true.mp hchAsy r hr
        rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := array_all_sound hlo.1.1.1.2 ρ (mem_of_contains_array hch)
        rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
    loopsDisj := by
      intro v hv rs hrs a b hlka hlkb ⟨ha, hb⟩
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at ha hb; exact hcl.loopsDisj v hvSt rs hrs a b hlka hlkb ⟨ha, hb⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at ha hb
        have hch := List.all_eq_true.mp hchDisj rs hrs
        rw [hlka, hlkb] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := array_all_sound hlo.1.1.2 (a, b) (mem_of_contains_array hch)
        rw [Std.HashSet.contains_iff_mem.mpr ha, Std.HashSet.contains_iff_mem.mpr hb] at h1; cases h1
    edgeAsym := by
      intro v hv e he r hr ρ hlk ⟨h1, h2⟩
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he; exact hcl.edgeAsym v hvSt e he r hr ρ hlk ⟨h1, h2⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hch := List.all_eq_true.mp hchAsy r hr; rw [hlk] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have he1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (array_all_sound hlo.1.2 e₀ he₀)).1
        have h3 := array_all_sound he1.1 ρ (mem_of_contains_array hch)
        simp only [toWitnessEdge] at h1 h2
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
            Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at h3
        cases h3
    edgeDisj := by
      intro v hv e he rs hrs a b hlka hlkb
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he; exact hcl.edgeDisj v hvSt e he rs hrs a b hlka hlkb
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hch := List.all_eq_true.mp hchDisj rs hrs; rw [hlka, hlkb] at hch
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have he1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (array_all_sound hlo.1.2 e₀ he₀)).1
        have h3 := Bool.and_eq_true_iff.mp (array_all_sound he1.2 (a, b) (mem_of_contains_array hch))
        simp only [toWitnessEdge]
        constructor
        · rintro ⟨h1, h2⟩
          have hc := h3.1
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
              Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc; cases hc
        · rintro ⟨h1, h2⟩
          have hc := h3.2
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
              Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc; cases hc
    groupCharNoConflict := by
      intro v hv e₁ he₁ e₂ he₂ hgrp hne
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he₁ he₂
        exact hcl.groupCharNoConflict v hvSt e₁ he₁ e₂ he₂ hgrp hne
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he₁ he₂
        obtain ⟨a₁, ha₁, rfl⟩ := he₁
        obtain ⟨a₂, ha₂, rfl⟩ := he₂
        have haNe : a₁ ≠ a₂ := fun heq => hne (congrArg (toWitnessEdge n) heq)
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have hg1 := array_all_sound (array_all_sound hlo.2 a₁ ha₁) a₂ ha₂
        simp only [toWitnessEdge] at hgrp ⊢
        rw [hgrp, bne_self_eq_false, beq_eq_false_iff_ne.mpr haNe, Bool.false_or, Bool.false_or] at hg1
        obtain ⟨hgAsy, hgDisj⟩ := Bool.and_eq_true_iff.mp hg1
        refine ⟨?_, ?_⟩
        · intro r hr ρ hlk ⟨h1, h2⟩
          have hch := List.all_eq_true.mp hchAsy r hr; rw [hlk] at hch
          have hc := array_all_sound hgAsy ρ (mem_of_contains_array hch)
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
              Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc; cases hc
        · intro rs hrs a b hlka hlkb
          have hch := List.all_eq_true.mp hchDisj rs hrs; rw [hlka, hlkb] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hgDisj (a, b) (mem_of_contains_array hch))
          constructor
          · rintro ⟨h1, h2⟩
            have hc1 := hc.1
            rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
                Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc1; cases hc1
          · rintro ⟨h1, h2⟩
            have hc2 := hc.2
            rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr h1),
                Array.contains_iff_mem.mpr (Array.mem_def.mpr h2)] at hc2; cases hc2
    nomEdgeNoChar := by
      have hnotDeactOut : ∀ v, ActiveNode st crit v → isDeactivated g v = false →
          ∀ e ∈ (st.out.getD v #[]).toList, isDeactivated g e.target = false := by
        intro v hvSt hvNotDeact e he
        have ha := hcl.activeOut v hvSt e he
        cases hd : isDeactivated g e.target with
        | false => rfl
        | true =>
          exfalso
          have hni : ∀ pair ∈ (st.inn.getD e.target #[]).toList,
              pair.2 = e.target ∨ ¬ ActiveNode st crit pair.2 ∨ isDeactivated g pair.2 = true := by
            unfold isDeactivated at hd
            rcases Bool.or_eq_true_iff.mp hd with hovB | hcont
            · unfold isOverridden at hovB
              cases hov : overrideLookup g.nomOverrides e.target with
              | none => rw [hov] at hovB; cases hovB
              | some u => exact (hovEntry e.target u hov).2.1
            · exact (hdeactEntry e.target (mem_of_contains_array hcont)).2.1
          have hinn := (hcl.outWf v hvSt e he).2.2.2.1
          rcases hni (e.role, v) hinn with hvEq | hnotAct | hvDeact
          · dsimp only at hvEq; rw [hvEq, hd] at hvNotDeact; cases hvNotDeact
          · exact hnotAct hvSt
          · dsimp only at hvDeact; rw [hvDeact] at hvNotDeact; cases hvNotDeact
      have hlocNoChar : ∀ u (hu : u < m) (e₀ : LocalEdge), e₀ ∈ (g.out.getD u #[]).toList →
          (hasPosNom c (graftState st g) (resolveTarget n e₀.target) ∨
            (hasPosNom c (graftState st g) (n + u) ∧ (match e₀.target with | .satNode _ => true | .localNode _ => false) = true)) →
          (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
            ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList) ∧
          (∀ rs ∈ p.chars.disjoint, ∀ a b,
            c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
            a ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            b ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD a a ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD b b ∉ (c.index.superRoles.getD e₀.role #[]).toList) ∧
          (∀ r ∈ p.chars.irreflexive, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
            ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList) ∧
          (∀ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos) →
            ∀ ρ, c.table.lookupRole r = some ρ →
            ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList ∧
            c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e₀.role #[]).toList) := by
        intro u hu e₀ he₀ hcond
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have hnc := (Bool.and_eq_true_iff.mp (array_all_sound hlo.1.2 e₀ he₀)).2
        have hflag : ((match e₀.target with
            | .localNode u' => hasPosNomList c (g.labelList.getD u' #[])
            | .satNode v' => ctx.stHasNom.getD v' false) ||
            (hasPosNomList c (g.labelList.getD u #[]) &&
              match e₀.target with | .satNode _ => true | .localNode _ => false)) = true := by
          rcases hcond with hnomT | ⟨hnomU, hsat⟩
          · rw [(htargetNom_iff u hu e₀ he₀).mpr hnomT]; rfl
          · have huB : hasPosNomList c (g.labelList.getD u #[]) = true :=
              (hasPosNomList_iff c (hlocSync u hu).1).mpr ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnomU)
            rw [huB, hsat]; simp
        rw [hflag, Bool.not_true, Bool.false_or] at hnc
        simp only [Bool.and_eq_true] at hnc
        obtain ⟨⟨⟨hncA, hncD⟩, hncI⟩, hncS⟩ := hnc
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r hr ρ hlk
          have hch := List.all_eq_true.mp hchAsy r hr; rw [hlk] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hncA ρ (mem_of_contains_array hch))
          exact ⟨not_mem_of_not_contains_array hc.1, not_mem_of_not_contains_array hc.2⟩
        · intro rs hrs a b hlka hlkb
          have hch := List.all_eq_true.mp hchDisj rs hrs; rw [hlka, hlkb] at hch
          have hc := array_all_sound hncD (a, b) (mem_of_contains_array hch)
          simp only [Bool.and_eq_true] at hc
          exact ⟨not_mem_of_not_contains_array hc.1.1.1, not_mem_of_not_contains_array hc.1.1.2,
                 not_mem_of_not_contains_array hc.1.2, not_mem_of_not_contains_array hc.2⟩
        · intro r hr ρ hlk
          have hch := List.all_eq_true.mp hchIrr r hr; rw [hlk] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hncI ρ (mem_of_contains_array hch))
          exact ⟨not_mem_of_not_contains_array hc.1, not_mem_of_not_contains_array hc.2⟩
        · intro r pos ⟨k, hklt, hck⟩ ρ hlk
          have hch := allRange_sound hchSelf k hklt; rw [hck] at hch; dsimp only at hch; rw [hlk] at hch
          have hc := Bool.and_eq_true_iff.mp (array_all_sound hncS ρ (mem_of_contains_array hch))
          exact ⟨not_mem_of_not_contains_array hc.1, not_mem_of_not_contains_array hc.2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv e he hnomV hnomT hcanEq
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
        · rw [hout_lt v hvlt] at he
          have htSt := hcl.activeOut v hvSt e he
          have htNd := hnotDeactOut v hvSt hvNd e he
          have hcanSt : canonNom c st crit v = canonNom c st crit e.target := by
            rw [← hcanonGraftLt v hvSt hvNd, ← hcanonGraftLt e.target htSt htNd]; exact hcanEq
          exact hcl.nomEdgeNoChar.1 v hvSt e he
            ((hasPosNom_graft_lt c hcl.labelsSize hvlt).mp hnomV)
            ((hasPosNom_graft_lt c hcl.labelsSize htSt.1).mp hnomT) hcanSt
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          exact hlocNoChar u hu e₀ he₀ (.inl hnomT)
      · intro v hv e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
        · rw [hout_lt v hvlt] at he₁ he₂
          have ht1St := hcl.activeOut v hvSt e₁ he₁
          have ht2St := hcl.activeOut v hvSt e₂ he₂
          have ht1Nd := hnotDeactOut v hvSt hvNd e₁ he₁
          have ht2Nd := hnotDeactOut v hvSt hvNd e₂ he₂
          have hcanSt : canonNom c st crit e₁.target = canonNom c st crit e₂.target := by
            rw [← hcanonGraftLt e₁.target ht1St ht1Nd, ← hcanonGraftLt e₂.target ht2St ht2Nd]; exact hcanEq
          exact hcl.nomEdgeNoChar.2.1 v hvSt e₁ he₁ e₂ he₂
            ((hasPosNom_graft_lt c hcl.labelsSize ht1St.1).mp hnom₁)
            ((hasPosNom_graft_lt c hcl.labelsSize ht2St.1).mp hnom₂) hcanSt
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hout_ge u hu, Array.toList_map, List.mem_map] at he₁
          obtain ⟨e₀, he₀, rfl⟩ := he₁
          have hnc := hlocNoChar u hu e₀ he₀ (.inl hnom₁)
          exact ⟨fun r hr ρ hlk ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).1 h1,
            fun rs hrs a b hlka hlkb =>
              ⟨fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h1,
               fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h1⟩⟩
      · intro v hv e he hnomE u hu hnomU hcanEq e_in he_in htgt
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
        · rcases (hact_iff u).mp hu with ⟨hult, huSt, huNd⟩ | ⟨huge, hult'⟩
          · rw [hout_lt v hvlt] at he
            rw [hout_lt u hult] at he_in
            have htSt := hcl.activeOut v hvSt e he
            have htNd := hnotDeactOut v hvSt hvNd e he
            have hcanSt : canonNom c st crit u = canonNom c st crit e.target := by
              rw [← hcanonGraftLt u huSt huNd, ← hcanonGraftLt e.target htSt htNd]; exact hcanEq
            exact hcl.nomEdgeNoChar.2.2.1 v hvSt e he
              ((hasPosNom_graft_lt c hcl.labelsSize htSt.1).mp hnomE)
              u huSt ((hasPosNom_graft_lt c hcl.labelsSize hult).mp hnomU) hcanSt e_in he_in htgt
          · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, u = n + u₀ := ⟨u - n, by omega, by omega⟩
            rw [hout_ge u₀ hu₀, Array.toList_map, List.mem_map] at he_in
            obtain ⟨e₀, he₀, rfl⟩ := he_in
            have hsat : (match e₀.target with | .satNode _ => true | .localNode _ => false) = true := by
              cases htg : e₀.target with
              | satNode _ => rfl
              | localNode u' =>
                simp only [toWitnessEdge, htg, resolveTarget] at htgt
                omega
            have hnc := hlocNoChar u₀ hu₀ e₀ he₀ (.inr ⟨hnomU, hsat⟩)
            exact ⟨fun r hr ρ hlk =>
                ⟨fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).1 h1,
                 fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).2 h1⟩,
              fun rs hrs a b hlka hlkb =>
                ⟨fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h1,
                 fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h1,
                 fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.1 h1,
                 fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.2 h1⟩⟩
        · obtain ⟨v₀, hv₀, rfl⟩ : ∃ v₀ < m, v = n + v₀ := ⟨v - n, by omega, by omega⟩
          rw [hout_ge v₀ hv₀, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          have hnc := hlocNoChar v₀ hv₀ e₀ he₀ (.inl hnomE)
          exact ⟨fun r hr ρ hlk =>
              ⟨fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).1 h2,
               fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).2 h2⟩,
            fun rs hrs a b hlka hlkb =>
              ⟨fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.2 h2,
               fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.1 h2,
               fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h2,
               fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h2⟩⟩
      · intro v₁ hv₁ hnomV₁ e₁ he₁ hnomT₁ v₂ hv₂ hnomV₂ e₂ he₂ hnomT₂ hcan1 hcan2
        rcases (hact_iff v₁).mp hv₁ with ⟨hv1lt, hv1St, hv1Nd⟩ | ⟨hge1, hlt1⟩
        · rcases (hact_iff v₂).mp hv₂ with ⟨hv2lt, hv2St, hv2Nd⟩ | ⟨hge2, hlt2⟩
          · rw [hout_lt v₁ hv1lt] at he₁
            rw [hout_lt v₂ hv2lt] at he₂
            have ht1St := hcl.activeOut v₁ hv1St e₁ he₁
            have ht2St := hcl.activeOut v₂ hv2St e₂ he₂
            have ht1Nd := hnotDeactOut v₁ hv1St hv1Nd e₁ he₁
            have ht2Nd := hnotDeactOut v₂ hv2St hv2Nd e₂ he₂
            have hcan1St : canonNom c st crit v₁ = canonNom c st crit e₂.target := by
              rw [← hcanonGraftLt v₁ hv1St hv1Nd, ← hcanonGraftLt e₂.target ht2St ht2Nd]; exact hcan1
            have hcan2St : canonNom c st crit e₁.target = canonNom c st crit v₂ := by
              rw [← hcanonGraftLt e₁.target ht1St ht1Nd, ← hcanonGraftLt v₂ hv2St hv2Nd]; exact hcan2
            exact hcl.nomEdgeNoChar.2.2.2
              v₁ hv1St ((hasPosNom_graft_lt c hcl.labelsSize hv1lt).mp hnomV₁)
              e₁ he₁ ((hasPosNom_graft_lt c hcl.labelsSize ht1St.1).mp hnomT₁)
              v₂ hv2St ((hasPosNom_graft_lt c hcl.labelsSize hv2lt).mp hnomV₂)
              e₂ he₂ ((hasPosNom_graft_lt c hcl.labelsSize ht2St.1).mp hnomT₂)
              hcan1St hcan2St
          · obtain ⟨u₂, hu₂, rfl⟩ : ∃ u₂ < m, v₂ = n + u₂ := ⟨v₂ - n, by omega, by omega⟩
            rw [hout_ge u₂ hu₂, Array.toList_map, List.mem_map] at he₂
            obtain ⟨e₀, he₀, rfl⟩ := he₂
            have hnc := hlocNoChar u₂ hu₂ e₀ he₀ (.inl hnomT₂)
            exact ⟨fun r hr ρ hlk =>
                ⟨fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).1 h2,
                 fun ⟨_, h2⟩ => (hnc.1 r hr ρ hlk).2 h2⟩,
              fun rs hrs a b hlka hlkb =>
                ⟨fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.2 h2,
                 fun ⟨_, h2⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.1 h2⟩⟩
        · obtain ⟨u₁, hu₁, rfl⟩ : ∃ u₁ < m, v₁ = n + u₁ := ⟨v₁ - n, by omega, by omega⟩
          rw [hout_ge u₁ hu₁, Array.toList_map, List.mem_map] at he₁
          obtain ⟨e₀, he₀, rfl⟩ := he₁
          have hnc := hlocNoChar u₁ hu₁ e₀ he₀ (.inl hnomT₁)
          exact ⟨fun r hr ρ hlk =>
              ⟨fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).1 h1,
               fun ⟨h1, _⟩ => (hnc.1 r hr ρ hlk).2 h1⟩,
            fun rs hrs a b hlka hlkb =>
              ⟨fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).1 h1,
               fun ⟨h1, _⟩ => (hnc.2.1 rs hrs a b hlka hlkb).2.2.1 h1⟩⟩
    nonSimpleChar := by
      intro v hv hns
      have hflag := hnonSimple_true hns
      have hnoLocalOut : ∀ u, u < m → g.out.getD u #[] = #[] := by
        intro u hu
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := hlo.1.1.1.1.1.1.1
        rw [hflag, Bool.not_true, Bool.false_or] at h1
        simp only [Bool.and_eq_true] at h1
        exact Array.isEmpty_iff.mp h1.1.1
      have hnoExtraInn : ∀ w, graftExtraInn st.rep.size g w = #[] := by
        intro w
        apply array_eq_empty_of_toList_nil
        cases hlst : (graftExtraInn st.rep.size g w).toList with
        | nil => rfl
        | cons pair _ =>
          have hmem : pair ∈ (graftExtraInn st.rep.size g w).toList := by rw [hlst]; exact List.mem_cons_self ..
          obtain ⟨u, hu, e, he, _, _⟩ := mem_graftExtraInn_iff.mp hmem
          rw [hnoLocalOut u hu] at he; simp at he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · obtain ⟨ho, hi, hlp⟩ := hcl.nonSimpleChar v hvSt hns
        refine ⟨(hout_lt v hvlt).trans ho, ?_, ?_⟩
        · simp only [graftState]
          have hltI : v < (graftInn st g).size := by simp [graftInn]; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltI]
          simp only [graftInn, Array.getElem_ofFn, show v < st.rep.size from hvlt, ↓reduceIte,
            hi, hnoExtraInn v, Array.empty_append, Option.getD_some]
        · rw [hlo_lt v hvlt]; exact hlp
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        have hlo := (hnodeU u hu).1.1.1.2
        simp only [Bool.and_eq_true] at hlo
        have h1 := hlo.1.1.1.1.1.1.1
        rw [hflag, Bool.not_true, Bool.false_or] at h1
        simp only [Bool.and_eq_true] at h1
        refine ⟨?_, ?_, ?_⟩
        · rw [hout_ge u hu, hnoLocalOut u hu]; simp
        · simp only [graftState]
          have hltI : n + u < (graftInn st g).size := by simp [graftInn]; omega
          have hgeI : ¬ n + u < st.rep.size := by omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltI]
          simp only [graftInn, Array.getElem_ofFn, hgeI, ↓reduceIte, hnoExtraInn (n + u), Option.getD_some]
        · rw [hlo_ge u hu]; exact not_mem_of_hashSet_isEmpty h1.2
    noBottom := by
      intro v hv j hj
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.noBottom v hvSt j hj
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        intro hbot; rw [hbot] at h1; cases h1.1.1
    noComplement := by
      intro v hv j hj k hk
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj hk; exact hcl.noComplement v hvSt j hj k hk
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj hk
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        intro hdual
        have hklt := (hlocSync u hu).2.1 k hk
        have hck : c.table.concepts[k]'hklt = (c.concept j).dual := by
          have : c.concept k = c.table.concepts[k]'hklt := by
            simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
          exact this.symm.trans hdual
        have hlk : c.table.lookup (c.concept j).dual = some k := by
          rw [← hck]; exact hcore.canon.lookupComplete k hklt
        have hjlt := (hlocSync u hu).2.1 j hj
        have hnc := h1.1.2
        rw [hdualEq j hjlt, hlk] at hnc; dsimp only at hnc
        rw [Std.HashSet.contains_iff_mem.mpr hk] at hnc; cases hnc
    conjClosed := by
      intro v hv j hj l r hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; exact hcl.conjClosed v hvSt j hj l r hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hn
        exact ⟨Std.HashSet.contains_iff_mem.mp hl, Std.HashSet.contains_iff_mem.mp hr⟩
    disjClosed := by
      intro v hv j hj l r hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; exact hcl.disjClosed v hvSt j hj l r hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        exact Bool.or_eq_true_iff.mp hn
    someClosed := fun v hv j hj ρ f hnd =>
      (hsomeGen v hv j hj ρ f hnd).elim (fun h => h.elim .inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h.2))
    minClosed := fun v hv j hj cnt ρ f hnd hge1 => (hminGen v hv j hj cnt ρ f hnd hge1).imp id (·.2)
    allClosedLoop := by
      intro v hv j hj ρ' g' hnd hlo
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; rw [hlo_lt v hvlt] at hlo
        exact hcl.allClosedLoop v hvSt j hj ρ' g' hnd hlo
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢; rw [hlo_ge u hu] at hlo
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hl := hn.1.1.1
        rw [Std.HashSet.contains_iff_mem.mpr hlo, Bool.not_true, Bool.false_or] at hl
        exact Std.HashSet.contains_iff_mem.mp hl
    allClosedOut := by
      intro v hv j hj ρ' g' hnd e he hsup
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hout_lt v hvlt] at he
        have htlt := (hcl.outWf v hvSt e he).1
        rw [hlab_lt e.target htlt]
        exact hcl.allClosedOut v hvSt j hj ρ' g' hnd e he hsup
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have ho := array_all_sound hn.1.1.2 e₀ he₀
        simp only [toWitnessEdge] at hsup ⊢
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at ho
        rw [htargetLab u hu e₀ he₀]
        exact ho
    allClosedInn := by
      intro v hv j hj ρ' g' hnd ρ w hin hsup
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        simp only [graftState] at hin
        rw [mem_graftInn_lt hvlt] at hin
        rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
        · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ, w) hinSt).1
          rw [hlab_lt w hwlt]
          exact hcl.allClosedInn v hvSt j hj ρ' g' hnd ρ w hinSt hsup
        · have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
          have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
          subst hpair1; subst hpair2
          have htg : e.target = .satNode v := by
            cases hte : e.target with
            | localNode u' => rw [hte] at hres; simp only [resolveTarget] at hres; omega
            | satNode v' => rw [hte] at hres; simp only [resolveTarget] at hres; rw [hres]
          have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
          simp only [Bool.and_eq_true] at hedges
          have he1 := array_all_sound hedges.1.1 e he
          simp only [Bool.and_eq_true] at he1
          have hgr := he1.2; rw [htg] at hgr
          simp only [Bool.and_eq_true] at hgr
          have hall := array_all_sound hgr.1.1 j ((hcl.labelListIff v hvSt j).mpr hj)
          rw [hnd] at hall; dsimp only at hall
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hall
          rw [hlab_ge u₀ hu₀]
          exact Std.HashSet.contains_iff_mem.mp hall
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        simp only [graftState] at hin
        rw [mem_graftInn_ge hu] at hin
        obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
        have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
        have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
        subst hpair1; subst hpair2
        have htb := hlocEdgeBounds u₀ hu₀ e he
        have hinc : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
          cases hte : e.target with
          | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
          | localNode u' =>
            rw [hte] at htb hres; simp only [resolveTarget] at hres
            have : u' = u := by omega
            subst this; exact htb.2
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hi := array_all_sound hn.1.2 (e.role, u₀) hinc
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hi
        rw [hlab_ge u₀ hu₀]
        exact Std.HashSet.contains_iff_mem.mp hi
    allChainClosed := by
      intro v hv j hj ρ' g' hnd haffR
      have hρ'lt : ρ' < c.table.roles.size := by
        have hjlt : j < c.table.concepts.size := by
          rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
          · rw [hlab_lt v hvlt] at hj; exact hcl.labelInBounds v hvSt j hj
          · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
            rw [hlab_ge u hu] at hj; exact (hlocSync u hu).2.1 j hj
        exact node_all_role_lt c hjlt hnd
      have hρ'Aff : ctx.affSet.contains ρ' = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haffOk hρ'lt haffR)
      -- Reusable helper for any active non-deactivated sat node `v0 < n` carrying `j ∈ st.labels[v0]`.
      have hSatAllClosed : ∀ (v0 : Nat), ActiveNode st crit v0 → isDeactivated g v0 = false →
          j ∈ st.labels.getD v0 {} →
          ∃ auto, RoleAutoCert c auto ∧
            AutoAllClosed c (graftState st g) (graftCrit crit g) auto v0 ρ' g' := by
        intro v0 hv0St hv0Nd hj0
        have hstAll := array_all_sound (hstNodeV v0 hv0St).2.2.2 j ((hcl.labelListIff v0 hv0St j).mpr hj0)
        rw [hnd] at hstAll; dsimp only at hstAll
        rw [hρ'Aff, Bool.not_true, ite_eq_right (by decide)] at hstAll
        obtain ⟨_, hautoBranch⟩ := Bool.and_eq_true_iff.mp hstAll
        cases hautoEq : ctx.auto? with
        | none => rw [hautoEq] at hautoBranch; cases hautoBranch
        | some auto =>
          rw [hautoEq] at hautoBranch
          have hcert := hautoCert auto hautoEq
          obtain ⟨hstCanEq, hstMem⟩ := hstNomCanon auto hautoEq
          have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
          have hgraftStepOk := (Bool.and_eq_true_iff.mp (by
            have h := hchainAllOk; rw [hautoEq] at h; exact h)).2
          rw [← hlocTblEq] at hgraftStepOk
          have hlocVisEq : locAllVis = buildLocalAllVis c c.index ctx g locInn locTbl auto := by
            simp only [locAllVis, hautoEq]
          simp only [Bool.and_eq_true] at hautoBranch
          obtain ⟨⟨hpairSt, hnullB⟩, hisoOrStep⟩ := hautoBranch
          have hcvEq : canonNom c (graftState st g) (graftCrit crit g) v0 = canonNom c st crit v0 :=
            hcanonGraftLt v0 hv0St hv0Nd
          have hcvArr : ctx.stCanonArr.getD v0 v0 = canonNom c st crit v0 := hstCanEq v0 hv0St
          have hcvSpec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo hv0St
          have hcvlt : canonNom c st crit v0 < n := hcvSpec.1.1
          rw [hcvArr] at hpairSt hnullB hisoOrStep
          have hstCA : (ρ', g') ∈ (ctx.stChainAlls.getD (canonNom c st crit v0) #[]).toList :=
            mem_of_contains_array hpairSt
          refine ⟨auto, hcert, hAutoAllClosed auto hautoEq ρ' g' v0 ?_ ?_⟩
          · intro hnull
            rw [hcvEq, hlab_lt _ hcvlt]
            rw [hnull, Bool.not_true, Bool.false_or] at hnullB
            exact Std.HashSet.contains_iff_mem.mp hnullB
          · intro a w' hw'Act hw'Can hstep q' hq'
            rw [hcvEq] at hstep
            have hstBranch : ∀ hstStep : CanonGraphStep c st crit (canonNom c st crit v0) a w',
                ActiveNode st crit w' → canonNom c st crit w' = w' →
                (w' < n ∧ (w', q') ∈ ctx.visByPair.getD (ρ', g') {}) := by
              intro hstStep hw'St hw'CanSt
              rcases Bool.or_eq_true_iff.mp hisoOrStep with hisoNoNom | hstepB
              · exfalso
                obtain ⟨hisoB, hnoNomB⟩ := Bool.and_eq_true_iff.mp hisoNoNom
                obtain ⟨ho, hi, hlp⟩ := (hstNodeV v0 hv0St).2.1 hisoB
                have hnoNomV : ¬ hasPosNom c st v0 := fun hnom => by
                  have hnb := (hstHasNom_iff v0 hv0St).mpr hnom
                  rw [hnb] at hnoNomB; cases hnoNomB
                have hcanSelf : canonNom c st crit v0 = v0 :=
                  canonNom_eq_self_of_noNom c (hcl.labelListIff v0 hv0St) hnoNomV
                rw [hcanSelf] at hstStep
                rcases hstStep with ⟨_, hlo⟩ | ⟨e, he, _, _, _⟩ | ⟨x, ρ_in, hxSt, hxCan, hin, _⟩
                · exact hlp a hlo
                · rw [ho] at he; simp at he
                · have hnoX : ¬ hasPosNom c st x := fun hnomX => by
                    have h1 := (canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo hxSt).2.1.mp hnomX
                    rw [hxCan] at h1; exact hnoNomV h1
                  have hxEq : x = v0 := (canonNom_eq_self_of_noNom c (hcl.labelListIff x hxSt) hnoX).symm.trans hxCan
                  rw [hxEq, hi] at hin; simp at hin
              · have h1 := allStCanonGraphSteps_sound c hstCanEq hstMem hstepB hstStep
                rw [isActiveB_iff.mpr hw'St, hstCanEq w' hw'St, hw'CanSt, beq_self_eq_true,
                  Bool.and_self, Bool.not_true, Bool.false_or, hq'] at h1
                exact ⟨hw'St.1, Std.HashSet.contains_iff_mem.mp h1⟩
            rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨x, ρ_in, hxAct, hxCan, hin, rfl⟩
            · rw [hlo_lt _ hcvlt] at hlo
              exact .inl (hstBranch (.inl ⟨rfl, hlo⟩) hcvSpec.1 hcvSpec.2.2.2)
            · rw [hout_lt _ hcvlt] at he
              rcases (hact_iff e.target).mp htAct with ⟨_, htSt, htNd⟩ | ⟨hge, _⟩
              · have hcanEq := hcanonGraftLt e.target htSt htNd
                have htSpec := canonNom_spec_of_nomCoo c hcl.labelListIff hcl.nomCoo htSt
                exact .inl (hstBranch (.inr (.inl ⟨e, he, htSt, rfl, hcanEq.symm⟩))
                  (hcanEq.symm ▸ htSpec.1) (hcanEq.symm ▸ htSpec.2.2.2))
              · have := (hcl.activeOut _ hcvSpec.1 e he).1; omega
            · rcases (hact_iff x).mp hxAct with ⟨hxlt, hxSt, hxNd⟩ | ⟨hge, hlt⟩
              · have hxCanSt : canonNom c st crit x = canonNom c st crit v0 :=
                  (hcanonGraftLt x hxSt hxNd).symm.trans hxCan
                simp only [graftState] at hin
                rw [mem_graftInn_lt hxlt] at hin
                rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
                · have hw'lt : w' < n := ((hstNodeV x hxSt).2.2.1 (ρ_in, w') hinSt).1
                  rcases (hact_iff w').mp hw'Act with ⟨_, hw'St, hw'Nd⟩ | ⟨hge', _⟩
                  · have hw'CanSt : canonNom c st crit w' = w' := (hcanonGraftLt w' hw'St hw'Nd).symm.trans hw'Can
                    exact .inl (hstBranch (.inr (.inr ⟨x, ρ_in, hxSt, hxCanSt, hinSt, rfl⟩)) hw'St hw'CanSt)
                  · omega
                · have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
                  have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
                  subst hpair1; subst hpair2
                  have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                    have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                    rw [hcu.1] at hw'Can
                    cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                    | satNode r =>
                      have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                    | localNode u1 =>
                      rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                      have : u1 = u₀ := by omega
                      rw [this]
                  have htgCan : targetCanon ctx locTbl e.target = .satNode (canonNom c st crit v0) := by
                    have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                    rw [hres, hxCan] at h1
                    cases hte : targetCanon ctx locTbl e.target with
                    | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                    | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
                  have hg0 := parAllRange4_sound hgraftStepOk u₀ hu₀
                  simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
                  have hg1 := array_all_sound hg0 e he
                  rw [htgCan] at hg1
                  have hg2 := array_all_sound (Bool.and_eq_true_iff.mp hg1).1 (ρ', g') hstCA
                  rw [hq'] at hg2; dsimp only at hg2
                  exact .inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg2⟩
              · obtain ⟨u_x, hu_x, rfl⟩ : ∃ u_x < m, x = n + u_x := ⟨x - n, by omega, by omega⟩
                simp only [graftState] at hin
                rw [mem_graftInn_ge hu_x] at hin
                obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
                have hpair1 : ρ_in = e.role := (Prod.mk.inj hpair).1
                have hpair2 : w' = n + u₀ := (Prod.mk.inj hpair).2
                subst hpair1; subst hpair2
                have hu₀Can : locTbl.canonArr.getD u₀ (.localNode u₀) = .localNode u₀ := by
                  have hcu := hlocCanGraft auto hautoEq u₀ hu₀
                  rw [hcu.1] at hw'Can
                  cases hte : locTbl.canonArr.getD u₀ (.localNode u₀) with
                  | satNode r =>
                    have := hcu.2.2 r hte; rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                  | localNode u1 =>
                    rw [hte] at hw'Can; simp only [resolveTarget] at hw'Can
                    have : u1 = u₀ := by omega
                    rw [this]
                have htgCan : targetCanon ctx locTbl e.target = .satNode (canonNom c st crit v0) := by
                  have h1 := htargetCanEq auto hautoEq u₀ hu₀ e he
                  rw [hres, hxCan] at h1
                  cases hte : targetCanon ctx locTbl e.target with
                  | localNode u1 => rw [hte] at h1; simp only [resolveTarget] at h1; omega
                  | satNode cv => rw [hte] at h1; simp only [resolveTarget] at h1; rw [h1]
                have hg0 := parAllRange4_sound hgraftStepOk u₀ hu₀
                simp only [hu₀Can, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hg0
                have hg1 := array_all_sound hg0 e he
                rw [htgCan] at hg1
                have hg2 := array_all_sound (Bool.and_eq_true_iff.mp hg1).1 (ρ', g') hstCA
                rw [hq'] at hg2; dsimp only at hg2
                exact .inr ⟨u₀, hu₀, rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hg2⟩
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNd⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        exact .inr (.inl (hSatAllClosed v hvSt hvNd hj))
      · -- `v = n + u`
        obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        have hch := (Bool.and_eq_true_iff.mp hn).2
        rw [hρ'Aff, Bool.not_true, Bool.false_or] at hch
        rcases Bool.or_eq_true_iff.mp hch with hiso | hautoBranch
        · simp only [Bool.and_eq_true] at hiso
          refine .inl ⟨?_, ?_, ?_⟩
          · rw [hout_ge u hu, Array.isEmpty_iff.mp hiso.1.1]; simp
          · apply array_eq_empty_of_toList_nil
            cases hlst : ((graftState st g).inn.getD (n + u) #[]).toList with
            | nil => rfl
            | cons pair _ =>
              have hmem : pair ∈ ((graftState st g).inn.getD (n + u) #[]).toList := by
                rw [hlst]; exact List.mem_cons_self ..
              simp only [graftState] at hmem
              rw [mem_graftInn_ge hu] at hmem
              obtain ⟨u₀, hu₀, e, he, hres, _⟩ := hmem
              have htb := hlocEdgeBounds u₀ hu₀ e he
              cases hte : e.target with
              | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
              | localNode u' =>
                rw [hte] at htb hres; simp only [resolveTarget] at hres
                have : u' = u := by omega
                subst this
                have hmemI := htb.2
                rw [Array.isEmpty_iff.mp hiso.1.2] at hmemI; simp at hmemI
          · rw [hlo_ge u hu]; exact not_mem_of_hashSet_isEmpty hiso.2
        · cases hautoEq : ctx.auto? with
          | none => rw [hautoEq] at hautoBranch; cases hautoBranch
          | some auto =>
            rw [hautoEq] at hautoBranch
            have hcu := hlocCanGraft auto hautoEq u hu
            cases hcanU : locTbl.canonArr.getD u (.localNode u) with
            | satNode cv =>
              have hcanEq : canonNom c (graftState st g) (graftCrit crit g) (n + u) = cv := by
                rw [hcu.1, hcanU]; rfl
              have hcvSpec := canonNom_spec_of_nomCoo c hgraftLabelListIff hgraftNomCoo hv
              rw [hcanEq] at hcvSpec
              have hcvlt : cv < n := hcu.2.2 cv hcanU
              rcases (hact_iff cv).mp hcvSpec.1 with ⟨_, hcvSt, hcvNd⟩ | ⟨hge', _⟩
              · have hjCv : j ∈ st.labels.getD cv {} := by
                  rw [← hlab_lt cv hcvlt]
                  exact (hcvSpec.2.2.1 j).mp (by rw [hlab_ge u hu]; exact hj)
                obtain ⟨auto2, hcert2, hclCv⟩ := hSatAllClosed cv hcvSt hcvNd hjCv
                have hcvIdem : canonNom c (graftState st g) (graftCrit crit g) cv = cv := hcvSpec.2.2.2
                refine .inr (.inl ⟨auto2, hcert2, ?_⟩)
                unfold AutoAllClosed at hclCv ⊢
                rwa [hcanEq, ← hcvIdem]
              · omega
            | localNode cu =>
              have hlocTblEq : locTbl = buildLocalCanonTable c st crit g := by simp only [locTbl, hautoEq]
              dsimp only at hautoBranch
              rw [← hlocTblEq] at hautoBranch
              rw [hcanU] at hautoBranch
              simp only [Bool.and_eq_true] at hautoBranch
              obtain ⟨hnullB, hstepB⟩ := hautoBranch
              have hcuLt : cu < m := (hcu.2.1 cu hcanU).1
              have hcanEq : canonNom c (graftState st g) (graftCrit crit g) (n + u) = n + cu := by
                rw [hcu.1, hcanU]; rfl
              refine .inr (.inl ⟨auto, hautoCert auto hautoEq,
                hAutoAllClosed auto hautoEq ρ' g' (n + u) ?_ ?_⟩)
              · intro hnull
                rw [hnull, Bool.not_true, Bool.false_or] at hnullB
                rw [hcanEq, hlab_ge cu hcuLt]; exact Std.HashSet.contains_iff_mem.mp hnullB
              · intro a w' hw'Act hw'Can hstep q' hq'
                rw [hcanEq] at hstep
                obtain ⟨tgt, hres, hok, hsatLt⟩ := allLocalCanonGraphSteps_sound c hcl.clashedSize hcl.critSize
                  hcl.outSize hgoutS hcl.loopsSize hgloS hcuLt hlocEdgeTgt
                  (hstCanGraft auto hautoEq) (hlocCanGraft auto hautoEq) hstepB hstep
                rw [hq'] at hok; dsimp only at hok
                cases hte : tgt with
                | localNode u' =>
                  rw [hte] at hres hok; simp only [resolveTarget] at hres; subst hres
                  dsimp only at hok
                  have hu' : u' < m := by
                    rcases (hact_iff (n + u')).mp hw'Act with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
                  have hu'Can : locTbl.canonArr.getD u' (.localNode u') = .localNode u' := by
                    have hcu' := hlocCanGraft auto hautoEq u' hu'
                    rw [hcu'.1] at hw'Can
                    cases hte2 : locTbl.canonArr.getD u' (.localNode u') with
                    | satNode r =>
                      have := hcu'.2.2 r hte2; rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can; omega
                    | localNode u1 =>
                      rw [hte2] at hw'Can; simp only [resolveTarget] at hw'Can
                      have : u1 = u' := by omega
                      rw [this]
                  rw [hu'Can, bne_self_eq_false, Bool.false_or] at hok
                  have hlocVisEq : locAllVis = buildLocalAllVis c c.index ctx g locInn locTbl auto := by
                    simp only [locAllVis, hautoEq]
                  exact .inr ⟨u', hu', rfl, by rw [hlocVisEq]; exact Std.HashSet.contains_iff_mem.mp hok⟩
                | satNode v' =>
                  rw [hte] at hres hok; simp only [resolveTarget] at hres; subst hres
                  dsimp only at hok
                  exact .inl ⟨hsatLt v' hte, Std.HashSet.contains_iff_mem.mp hok⟩
    maxNotAffected := by
      intro v hv j hj cnt s d hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.maxNotAffected v hvSt j hj cnt s d hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hn
        exact not_affected_of_not_mem_affSet c hcore haffOk hn.1.1.1.1.1.1 hn.1.1.1.1.1.2
    maxBound := by
      intro v hv j hj cnt s d hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        rw [mergeCandidates_graft_lt c hcl.labelsSize hcl.loopsSize hcl.outSize hvlt
            (fun e he => (hcl.outWf v hvSt e he).1)]
        exact hcl.maxBound v hvSt j hj cnt s d hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
        rw [← localMergeCandidates_eq c hcl.labelsSize hglabS hcl.loopsSize hgloS hcl.outSize hgoutS hu
            (fun e he => by
              have hb := hlocEdgeBounds u hu e he
              cases hte : e.target with
              | localNode u' => rw [hte] at hb; exact hb.1
              | satNode v' => rw [hte] at hb; exact hb)]
        exact hn.1.1.1.1.2
    maxLoopDecided := by
      intro v hv j hj cnt s d hnd hlo
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj ⊢; rw [hlo_lt v hvlt] at hlo
        exact hcl.maxLoopDecided v hvSt j hj cnt s d hnd hlo
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj ⊢; rw [hlo_ge u hu] at hlo
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hd := hn.1.1.1.2
        rw [Std.HashSet.contains_iff_mem.mpr hlo, Bool.not_true, Bool.false_or] at hd
        exact hdecided_sound (node_max_filler_lt c ((hlocSync u hu).2.1 j hj) hnd) hd
    maxOutDecided := by
      intro v hv j hj cnt s d hnd e he hsup
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hout_lt v hvlt] at he
        have htlt := (hcl.outWf v hvSt e he).1
        rw [hlab_lt e.target htlt]
        exact hcl.maxOutDecided v hvSt j hj cnt s d hnd e he hsup
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        simp only [Bool.and_eq_true] at hn
        have hd := array_all_sound hn.1.1.2 e₀ he₀
        simp only [toWitnessEdge] at hsup ⊢
        rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at hd
        rw [htargetLab u hu e₀ he₀]
        exact hdecided_sound (node_max_filler_lt c ((hlocSync u hu).2.1 j hj) hnd) hd
    maxTightParent := by
      intro u hu e he hnoNom j hj cnt s d hnd hmc hsup
      rcases (hact_iff u).mp hu with ⟨ult, uSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt u ult] at he
        have htAct := hcl.activeOut u uSt e he
        rw [hlab_lt e.target htAct.1] at hj
        rw [mergeCandidates_graft_lt c hcl.labelsSize hcl.loopsSize hcl.outSize htAct.1
            (fun e' he' => (hcl.outWf e.target htAct e' he').1)] at hmc
        rw [hlab_lt u ult]
        exact hcl.maxTightParent u uSt e he
          (fun hn => hnoNom ((hasPosNom_graft_lt c hcl.labelsSize htAct.1).mpr hn))
          j hj cnt s d hnd hmc hsup
      · obtain ⟨u₀, hu₀, rfl⟩ : ∃ u₀ < m, u = n + u₀ := ⟨u - n, by omega, by omega⟩
        rw [hout_ge u₀ hu₀, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have ht := hlocEdgeTgt u₀ hu₀ e₀ he₀
        have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        simp only [toWitnessEdge] at hj hmc hsup
        rw [hlab_ge u₀ hu₀]
        cases hte : e₀.target with
        | satNode v' =>
          rw [hte] at ht hj hmc; simp only [resolveTarget] at hj hmc
          rw [hlab_lt v' ht.1.1] at hj
          rw [mergeCandidates_graft_lt c hcl.labelsSize hcl.loopsSize hcl.outSize ht.1.1
              (fun e' he' => (hcl.outWf v' ht.1 e' he').1)] at hmc
          have hstM := array_all_sound (hstNodeV v' ht.1).2.2.2 j ((hcl.labelListIff v' ht.1 j).mpr hj)
          rw [hnd] at hstM; dsimp only at hstM
          rw [hmc, bne_self_eq_false, Bool.false_or] at hstM
          have hsd : (s, d) ∈ (ctx.tightList.getD v' #[]).toList := mem_of_contains_array hstM
          have he1 := array_all_sound hedges.1.1 e₀ he₀
          simp only [Bool.and_eq_true] at he1
          have hgr := he1.2; rw [hte] at hgr
          simp only [Bool.and_eq_true] at hgr
          have htp := array_all_sound hgr.2 (s, d) hsd
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at htp
          obtain ⟨hnotD, hndE⟩ := Bool.and_eq_true_iff.mp htp
          refine ⟨(fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hnotD; cases hnotD), ?_⟩
          rw [hdualEq d (node_max_filler_lt c (hcl.labelInBounds v' ht.1 j hj) hnd)] at hndE
          cases hlk : c.table.lookup (c.concept d).dual with
          | none => rw [hlk] at hndE; cases hndE
          | some nd =>
            rw [hlk] at hndE
            exact ⟨nd, Std.HashSet.contains_iff_mem.mp hndE, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
        | localNode u' =>
          rw [hte] at ht hj hmc; simp only [resolveTarget] at hj hmc
          rw [hlab_ge u' ht.1] at hj
          rw [← localMergeCandidates_eq c hcl.labelsSize hglabS hcl.loopsSize hgloS hcl.outSize hgoutS ht.1
              (fun e' he' => by
                have hb := hlocEdgeBounds u' ht.1 e' he'
                cases hte' : e'.target with
                | localNode u'' => rw [hte'] at hb; exact hb.1
                | satNode v'' => rw [hte'] at hb; exact hb)] at hmc
          have h1 := array_all_sound (hnodeU u' ht.1).1.1.2 j ((hlocSync u' ht.1).1 j |>.mpr hj)
          simp only [Bool.and_eq_true] at h1
          have hn := h1.2; rw [hnd] at hn
          simp only [Bool.and_eq_true] at hn
          have htg := hn.1.2
          rw [hmc, bne_self_eq_false, Bool.false_or] at htg
          have hsd : (s, d) ∈ (locTight.getD u' #[]).toList := mem_of_contains_array htg
          have htp0 := array_all_sound hedges.2 e₀ he₀
          rw [hte] at htp0
          have htp := array_all_sound htp0 (s, d) hsd
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup), Bool.not_true, Bool.false_or] at htp
          obtain ⟨hnotD, hndE⟩ := Bool.and_eq_true_iff.mp htp
          refine ⟨(fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hnotD; cases hnotD), ?_⟩
          rw [hdualEq d (node_max_filler_lt c ((hlocSync u' ht.1).2.1 j hj) hnd)] at hndE
          cases hlk : c.table.lookup (c.concept d).dual with
          | none => rw [hlk] at hndE; cases hndE
          | some nd =>
            rw [hlk] at hndE
            exact ⟨nd, Std.HashSet.contains_iff_mem.mp hndE, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
    selfPosClosed := by
      intro v hv j hj r hnd ρ hlk
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hlo_lt v hvlt]
        exact hcl.selfPosClosed v hvSt j hj r hnd ρ hlk
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj; rw [hlo_ge u hu]
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn; dsimp only at hn; rw [hlk] at hn
        exact Std.HashSet.contains_iff_mem.mp hn
    selfNegClosed := by
      intro v hv j hj r hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; rw [hlo_lt v hvlt]
        exact hcl.selfNegClosed v hvSt j hj r hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj; rw [hlo_ge u hu]
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn; dsimp only at hn
        cases hlk : c.table.lookupRole r with
        | none => rw [hlk] at hn; cases hn
        | some ρ₀ =>
          rw [hlk] at hn
          obtain ⟨hnaff, hnlo⟩ := Bool.and_eq_true_iff.mp hn
          have hspec := Table.lookupRole_spec hlk
          have hρlt := Table.lt_of_getElem? hspec
          have hreq := c.role_eq_of_getElem? hspec
          refine ⟨by rw [← hreq]; exact not_affected_of_not_mem_affSet c hcore haffOk hρlt (by simpa using hnaff), ?_⟩
          intro ρ hlk' hmem
          have heq : ρ₀ = ρ := Option.some.inj hlk'
          subst heq
          rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnlo; cases hnlo
    atomValid := by
      intro v hv j hj cpt hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj; exact hcl.atomValid v hvSt j hj cpt hnd
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        cases cpt <;> simp at hn ⊢
    nomCoo := hgraftNomCoo
    nomCoLe := by
      intro v hv hnom j hj cnt s d hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, hvNotDeact⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        have hnomSt := (hasPosNom_graft_lt c hcl.labelsSize hvlt).mp hnom
        obtain ⟨hinnSt, hloSt, houtSt⟩ := hcl.nomCoLe v hvSt hnomSt j hj cnt s d hnd
        refine ⟨?_, by rw [hlo_lt v hvlt]; exact hloSt, by rw [hout_lt v hvlt]; exact houtSt⟩
        intro ρ w hin hsup
        simp only [graftState] at hin
        rw [mem_graftInn_lt hvlt] at hin
        rcases hin with hin0 | ⟨u₀, hu₀, e, he, hres, hpair⟩
        · obtain ⟨hwNom, ⟨j0, hj0, a0, hnd0, hno0⟩, hminC, e', he', hsup', htgt'⟩ := hinnSt ρ w hin0 hsup
          have hwlt : w < n := by
            rcases htgt' with heq | ⟨jn, hjnW, _, _, _⟩
            · exact heq ▸ (hcl.outWf v hvSt e' he').1
            · exact Nat.lt_of_not_le fun hge => by
                have hnotlt : st.labels.size ≤ w := by rw [hcl.labelsSize]; exact hge
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hnotlt] at hjnW
                simp at hjnW
          have he'lt : e'.target < n := (hcl.outWf v hvSt e' he').1
          have hvNotOv : overrideLookup g.nomOverrides v = none := by
            cases hov : overrideLookup g.nomOverrides v with
            | none => rfl
            | some _ => simp [isDeactivated, isOverridden, hov] at hvNotDeact
          refine ⟨(hasPosNom_graft_lt c hcl.labelsSize hwlt).mpr hwNom,
            ⟨j0, (hlab_lt v hvlt).symm ▸ hj0, a0, hnd0, by
              simp only [graftState, graftNodeOf_getElem?, hno0, Option.map_some, hvNotOv]⟩,
            ?_, e', by rw [hout_lt v hvlt]; exact he', hsup', ?_⟩
          · intro jn hjn a r' hndN hnoN
            rw [hlab_lt v hvlt] at hjn
            simp only [graftState, graftNodeOf_getElem?] at hnoN
            cases hno0 : st.nodeOf[jn]? with
            | none => rw [hno0] at hnoN; simp at hnoN
            | some r0 =>
              rw [hno0] at hnoN
              have hle := hminC jn hjn a r0 hndN hno0
              cases hov : overrideLookup g.nomOverrides r0 with
              | none =>
                rw [Option.map_some, hov] at hnoN
                have hrEq : r0 = r' := Option.some.inj hnoN
                omega
              | some uOv =>
                rw [Option.map_some, hov] at hnoN
                have hrEq : n + uOv = r' := Option.some.inj hnoN
                omega
          · rcases htgt' with heq | ⟨jn, hjnW, an, hndJn, hjnT⟩
            · exact .inl heq
            · exact .inr ⟨jn, (hlab_lt w hwlt).symm ▸ hjnW, an, hndJn, (hlab_lt e'.target he'lt).symm ▸ hjnT⟩
        · have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
          subst hpair1
          have htg : e.target = .satNode v := by
            cases hte : e.target with
            | localNode u' => rw [hte] at hres; simp only [resolveTarget] at hres; omega
            | satNode v' => rw [hte] at hres; simp only [resolveTarget] at hres; rw [hres]
          have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
          simp only [Bool.and_eq_true] at hedges
          have he1 := array_all_sound hedges.1.1 e he
          simp only [Bool.and_eq_true] at he1
          have hgr := he1.2; rw [htg] at hgr
          simp only [Bool.and_eq_true] at hgr
          have hmx := array_all_sound hgr.1.1 j ((hcl.labelListIff v hvSt j).mpr hj)
          rw [hnd] at hmx; dsimp only at hmx
          rw [(hstHasNom_iff v hvSt).mpr hnomSt, Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)] at hmx
          cases hmx
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn
        have hnc := (Bool.and_eq_true_iff.mp hn).2
        have hnomB : hasPosNomList c (g.labelList.getD u #[]) = true :=
          (hasPosNomList_iff c (hlocSync u hu).1).mpr ((hasPosNom_graft_ge c hcl.labelsSize hglabS hu).mp hnom)
        rw [hnomB, Bool.not_true, Bool.false_or] at hnc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnc
        obtain ⟨⟨hinc, hlo⟩, hcnt⟩ := hnc
        refine ⟨?_, ?_, ?_⟩
        · intro ρ w hin hsup
          simp only [graftState] at hin
          rw [mem_graftInn_ge hu] at hin
          obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
          have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
          subst hpair1
          have htb := hlocEdgeBounds u₀ hu₀ e he
          have hmemI : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
            cases hte : e.target with
            | satNode v' => rw [hte] at htb hres; simp only [resolveTarget] at hres; omega
            | localNode u' =>
              rw [hte] at htb hres; simp only [resolveTarget] at hres
              have : u' = u := by omega
              subst this; exact htb.2
          have hi := array_all_sound hinc (e.role, u₀) hmemI
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)] at hi; cases hi
        · intro ρ hρ hsup
          rw [hlo_ge u hu] at hρ
          have hl := allHashSet_sound hlo ρ hρ
          rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)] at hl; cases hl
        · rw [hout_ge u hu, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
          rw [← Array.foldl_toList] at hcnt
          exact hcnt
    nomNegHasNode := by
      intro v hv j hj a hnd
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hj
        obtain ⟨jpos, r, hlk, hno, hrAct⟩ := hcl.nomNegHasNode v hvSt j hj a hnd
        cases hov : overrideLookup g.nomOverrides r with
        | none =>
          have hno' : (graftState st g).nodeOf[jpos]? = some r := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
          exact ⟨jpos, r, hlk, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomLookup hno hlk hov⟩)⟩
        | some u =>
          obtain ⟨_, _, _, hult, _⟩ := hovEntry r u hov
          have hno' : (graftState st g).nodeOf[jpos]? = some (n + u) := by
            simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
          exact ⟨jpos, n + u, hlk, hno', (hact_iff (n + u)).mpr (.inr ⟨by omega, by omega⟩)⟩
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hj
        have h1 := array_all_sound (hnodeU u hu).1.1.2 j ((hlocSync u hu).1 j |>.mpr hj)
        simp only [Bool.and_eq_true] at h1
        have hn := h1.2; rw [hnd] at hn; dsimp only at hn
        cases hlk : c.table.lookup (.nom a true) with
        | none => rw [hlk] at hn; cases hn
        | some jpos =>
          rw [hlk] at hn; dsimp only at hn
          cases hno : st.nodeOf[jpos]? with
          | none => rw [hno] at hn; cases hn
          | some r =>
            rw [hno] at hn; dsimp only at hn
            cases hov : overrideLookup g.nomOverrides r with
            | some u_r =>
              rw [hov] at hn; dsimp only at hn
              have hu_rLt := decide_eq_true_eq.mp hn
              have hno' : (graftState st g).nodeOf[jpos]? = some (n + u_r) := by
                simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
              exact ⟨jpos, n + u_r, rfl, hno', (hact_iff (n + u_r)).mpr (.inr ⟨by omega, by omega⟩)⟩
            | none =>
              rw [hov] at hn; dsimp only at hn
              have hrAct := isActiveB_iff.mp hn
              have hno' : (graftState st g).nodeOf[jpos]? = some r := by
                simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
              exact ⟨jpos, r, rfl, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomLookup hno hlk hov⟩)⟩
    nomTargetCountOne := by
      intro v hv e he hnom
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hout_lt v hvlt] at he
        have htlt := (hcl.outWf v hvSt e he).1
        exact hcl.nomTargetCountOne v hvSt e he ((hasPosNom_graft_lt c hcl.labelsSize htlt).mp hnom)
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        have hedges := (hnodeU u hu).1.1.1.1.2
        simp only [Bool.and_eq_true] at hedges
        have he1 := array_all_sound hedges.1.1 e₀ he₀
        simp only [Bool.and_eq_true] at he1
        have hnc := he1.1.1.2
        rw [(htargetNom_iff u hu e₀ he₀).mpr hnom, Bool.not_true, Bool.false_or] at hnc
        exact decide_eq_true_eq.mp hnc
    dataCSPClosed := by
      intro v hv hne
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [nodeData_graft_lt c.table hcl.labelListSize hvlt] at hne ⊢
        exact hcl.dataCSPClosed v hvSt hne
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [nodeData_graft_ge c.table hcl.labelListSize hgllS hu] at hne ⊢
        have hdt := (hnodeU u hu).1.2
        have hneB : (localNodeData c.table g u).isEmpty = false := by
          cases h : localNodeData c.table g u with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        rw [hneB, ite_eq_right (by decide)] at hdt
        simp only [Bool.and_eq_true] at hdt
        exact ⟨hdt.1.1, hdt.1.2⟩
    dataAnteClosed := by
      intro v hv k hklt hpt hdt hkNot
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hkNot
        rw [nodeData_graft_lt c.table hcl.labelListSize hvlt]
        exact hcl.dataAnteClosed v hvSt k hklt hpt hdt hkNot
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hkNot
        rw [nodeData_graft_ge c.table hcl.labelListSize hgllS hu]
        by_cases hne0 : localNodeData c.table g u = []
        · exact .inl fun d hd => by rw [hne0] at hd; cases hd
        have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
        have hpm := (Bool.and_eq_true_iff.mp (allHashSet_sound hposMapsOk k hkPos)).2
        rw [decide_eq_true hklt, hdt, Bool.and_true, Bool.not_true, Bool.false_or] at hpm
        have hdtU := (hnodeU u hu).1.2
        have hneB : (localNodeData c.table g u).isEmpty = false := by
          cases h : localNodeData c.table g u with
          | nil => exact absurd h hne0
          | cons _ _ => rfl
        rw [hneB, ite_eq_right (by decide)] at hdtU
        have ha1 := array_all_sound (Bool.and_eq_true_iff.mp hdtU).2 k (mem_of_contains_array hpm)
        have hnotC : (g.labels.getD u {}).contains k = false := by
          cases hc : (g.labels.getD u {}).contains k with
          | false => rfl
          | true => exact absurd (Std.HashSet.contains_iff_mem.mp hc) hkNot
        rw [hnotC, Bool.false_or] at ha1
        rcases Bool.or_eq_true_iff.mp ha1 with hsr | hall
        · exact .inr hsr
        · refine .inl fun d hd low hlow => ?_
          have ha2 := List.all_eq_true.mp hall d hd
          rw [hlow] at ha2
          exact beq_iff_eq.mp ha2
    tboxAnteHandled := by
      intro v hv e he
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rcases hcl.tboxAnteHandled v hvSt e he with h1 | h2 | h3
        · exact .inl h1
        · exact .inr (.inl (by rw [hlab_lt v hvlt]; exact h2))
        · exact .inr (.inr (conjRefuted_graft_lt c hcl.labelsSize hvlt h3))
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        cases huB : isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 with
        | false => exact .inl rfl
        | true =>
          have hu1 := array_all_sound hunsupOk e he
          rw [huB, Bool.not_true, Bool.false_or] at hu1
          have htb := (hnodeU u hu).2
          simp only [Bool.and_eq_true] at htb
          have h1 := array_all_sound htb.2 e (mem_of_contains_array hu1)
          rcases Bool.or_eq_true_iff.mp h1 with h2 | h3
          · exact .inr (.inl (by rw [hlab_ge u hu]; exact Std.HashSet.contains_iff_mem.mp h2))
          · exact .inr (.inr (conjRefutedLocalD_sound c hdualEq (by rw [hlab_ge u hu]; exact h3)))
    tboxTold := by
      intro v hv e he he1
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at he1 ⊢; exact hcl.tboxTold v hvSt e he he1
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at he1 ⊢
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        have h1 := array_all_sound htb.1.1.1.1 e.1 ((hlocSync u hu).1 e.1 |>.mpr he1)
        simp only [Bool.and_eq_true] at h1
        have ht1 := array_all_sound htoldOk e he
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.1 e.2 (mem_of_contains_array ht1))
    tboxConj := by
      intro v hv k hklt l r hnd hpt hl hr
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hl hr ⊢; exact hcl.tboxConj v hvSt k hklt l r hnd hpt hl hr
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hl hr ⊢
        have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
        have hpm := (Bool.and_eq_true_iff.mp (allHashSet_sound hposMapsOk k hkPos)).1
        simp only [hklt, ↓reduceIte, hnd] at hpm
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        have h1 := array_all_sound htb.1.1.1.1 l ((hlocSync u hu).1 l |>.mpr hl)
        simp only [Bool.and_eq_true] at h1
        have h2 := array_all_sound h1.1.2 (r, k) (mem_of_contains_array hpm)
        rw [Std.HashSet.contains_iff_mem.mpr hr, Bool.not_true, Bool.false_or] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
    tboxDisj := by
      intro v hv k hklt l r hnd hpt hlr
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlab_lt v hvlt] at hlr ⊢; exact hcl.tboxDisj v hvSt k hklt l r hnd hpt hlr
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlab_ge u hu] at hlr ⊢
        have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
        have hpm := (Bool.and_eq_true_iff.mp (allHashSet_sound hposMapsOk k hkPos)).1
        simp only [hklt, ↓reduceIte, hnd] at hpm
        obtain ⟨hpl, hpr⟩ := Bool.and_eq_true_iff.mp hpm
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        rcases hlr with hl | hr
        · have h1 := array_all_sound htb.1.1.1.1 l ((hlocSync u hu).1 l |>.mpr hl)
          simp only [Bool.and_eq_true] at h1
          exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mem_of_contains_array hpl))
        · have h1 := array_all_sound htb.1.1.1.1 r ((hlocSync u hu).1 r |>.mpr hr)
          simp only [Bool.and_eq_true] at h1
          exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mem_of_contains_array hpr))
    tboxExist := by
      intro v hv k hklt r f hnd hpt hcond
      have hrlt : r < c.table.roles.size := node_exist_role_lt c hklt hnd
      have hkPos := mem_posSet_of_tbox_posSubterm c hposOk hpt
      have hpm0 := (Bool.and_eq_true_iff.mp (allHashSet_sound hposMapsOk k hkPos)).1
      have hpm : (ctx.existByRole.getD r #[]).contains (f, k) = true ∧
          (ctx.existByRoleFiller.getD (r, f) #[]).contains k = true ∧
          (!ctx.affSet.contains r || ctx.chainExistTriples.contains (k, r, f)) = true := by
        rcases hnd with hnd | hnd <;>
          (simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm0; exact ⟨hpm0.1.1, hpm0.1.2, hpm0.2⟩)
      have hfkMem : (f, k) ∈ (ctx.existByRole.getD r #[]).toList := mem_of_contains_array hpm.1
      have hfkFMem : k ∈ (ctx.existByRoleFiller.getD (r, f) #[]).toList := mem_of_contains_array hpm.2.1
      rcases hcond with ⟨ρ, hρ, hsup, hf⟩ | ⟨e, he, hsup, hf⟩ | ⟨⟨ρ, w, hin, hsup, hfW⟩, hnoAuto⟩ | ⟨haffR, _, hnoAuto⟩
      · -- Loop disjunct
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
        · rw [hlo_lt v hvlt] at hρ; rw [hlab_lt v hvlt] at hf ⊢
          exact hcl.tboxExist v hvSt k hklt r f hnd hpt (.inl ⟨ρ, hρ, hsup, hf⟩)
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hlo_ge u hu] at hρ; rw [hlab_ge u hu] at hf ⊢
          have htb := (hnodeU u hu).2
          simp only [Bool.and_eq_true] at htb
          have h1 := (Bool.and_eq_true_iff.mp (allHashSet_sound htb.1.1.1.2 ρ hρ)).2
          exact checkExistFast_sound (array_all_sound h1 r hsup) (hlocSync u hu).1 hfkMem hfkFMem hf
      · -- Outgoing edge disjunct
        rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
        · rw [hout_lt v hvlt] at he
          have htlt := (hcl.outWf v hvSt e he).1
          rw [hlab_lt e.target htlt] at hf
          rw [hlab_lt v hvlt]
          exact hcl.tboxExist v hvSt k hklt r f hnd hpt (.inr (.inl ⟨e, he, hsup, hf⟩))
        · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
          rw [hout_ge u hu, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          simp only [toWitnessEdge] at hsup hf
          rw [htargetLab u hu e₀ he₀] at hf
          rw [hlab_ge u hu]
          have htb := (hnodeU u hu).2
          simp only [Bool.and_eq_true] at htb
          have h1 := array_all_sound (array_all_sound htb.1.1.2 e₀ he₀) r hsup
          have htgIff : ∀ j, j ∈ (match e₀.target with
              | .localNode u' => g.labelList.getD u' #[]
              | .satNode v' => st.labelList.getD v' #[]).toList ↔
              j ∈ (match e₀.target with
              | .localNode u' => g.labels.getD u' {}
              | .satNode v' => st.labels.getD v' {}) := by
            have htbE := hlocEdgeTgt u hu e₀ he₀
            cases hte : e₀.target with
            | localNode u' => rw [hte] at htbE; exact (hlocSync u' htbE.1).1
            | satNode v' => rw [hte] at htbE; exact hcl.labelListIff v' htbE.1
          exact checkExistFast_sound h1 htgIff hfkMem hfkFMem hf
      · -- Incoming edge disjunct
        cases hrAff : ctx.affSet.contains r with
        | true =>
          have htr := hpm.2.2; rw [hrAff, Bool.not_true, Bool.false_or] at htr
          exact Classical.byContradiction fun hkNot =>
            hnoAuto (hAutoExistClosed v hv k r f (mem_of_contains_array htr) hrlt hkNot)
        | false =>
          rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
          · simp only [graftState] at hin
            rw [mem_graftInn_lt hvlt] at hin
            rw [hlab_lt v hvlt]
            rcases hin with hinSt | ⟨u₀, hu₀, e, he, hres, hpair⟩
            · have hwlt : w < n := ((hstNodeV v hvSt).2.2.1 (ρ, w) hinSt).1
              rw [hlab_lt w hwlt] at hfW
              rcases ((hstNodeV v hvSt).2.2.1 (ρ, w) hinSt).2 r hsup with haffT | hall
              · rw [hrAff] at haffT; cases haffT
              · exact hall (f, k) hfkMem hfW
            · have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
              have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
              subst hpair1; subst hpair2
              rw [hlab_ge u₀ hu₀] at hfW
              have htg : e.target = .satNode v := by
                cases hte : e.target with
                | localNode u' => rw [hte] at hres; simp only [resolveTarget] at hres; omega
                | satNode v' => rw [hte] at hres; simp only [resolveTarget] at hres; rw [hres]
              have hedges := (hnodeU u₀ hu₀).1.1.1.1.2
              simp only [Bool.and_eq_true] at hedges
              have he1 := array_all_sound hedges.1.1 e he
              simp only [Bool.and_eq_true] at he1
              have hgr := he1.2; rw [htg] at hgr
              simp only [Bool.and_eq_true] at hgr
              have hi := array_all_sound hgr.1.2 r hsup
              rw [hrAff, Bool.false_or] at hi
              exact checkExistFast_sound hi (hlocSync u₀ hu₀).1 hfkMem hfkFMem hfW
          · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
            simp only [graftState] at hin
            rw [mem_graftInn_ge hu] at hin
            obtain ⟨u₀, hu₀, e, he, hres, hpair⟩ := hin
            have hpair1 : ρ = e.role := (Prod.mk.inj hpair).1
            have hpair2 : w = n + u₀ := (Prod.mk.inj hpair).2
            subst hpair1; subst hpair2
            rw [hlab_ge u₀ hu₀] at hfW
            have htbB := hlocEdgeBounds u₀ hu₀ e he
            have hmemI : (e.role, u₀) ∈ (locInn.getD u #[]).toList := by
              cases hte : e.target with
              | satNode v' => rw [hte] at htbB hres; simp only [resolveTarget] at hres; omega
              | localNode u' =>
                rw [hte] at htbB hres; simp only [resolveTarget] at hres
                have : u' = u := by omega
                subst this; exact htbB.2
            have htb := (hnodeU u hu).2
            simp only [Bool.and_eq_true] at htb
            have hi := array_all_sound (array_all_sound htb.1.2 (e.role, u₀) hmemI) r hsup
            rw [hrAff, Bool.false_or] at hi
            rw [hlab_ge u hu]
            exact checkExistFast_sound hi (hlocSync u₀ hu₀).1 hfkMem hfkFMem hfW
      · -- Affected role disjunct
        have hrAff : ctx.affSet.contains r = true :=
          Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haffOk hrlt haffR)
        have htr := hpm.2.2; rw [hrAff, Bool.not_true, Bool.false_or] at htr
        exact Classical.byContradiction fun hkNot =>
          hnoAuto (hAutoExistClosed v hv k r f (mem_of_contains_array htr) hrlt hkNot)
    tboxSelf := by
      intro v hv k hklt r hnd ρ hlk hlo
      rcases (hact_iff v).mp hv with ⟨hvlt, hvSt, _⟩ | ⟨hge, hlt⟩
      · rw [hlo_lt v hvlt] at hlo; rw [hlab_lt v hvlt]
        exact hcl.tboxSelf v hvSt k hklt r hnd ρ hlk hlo
      · obtain ⟨u, hu, rfl⟩ : ∃ u < m, v = n + u := ⟨v - n, by omega, by omega⟩
        rw [hlo_ge u hu] at hlo; rw [hlab_ge u hu]
        have hsm := allRange_sound hselfMapOk k hklt
        rw [hnd] at hsm; dsimp only at hsm; rw [hlk] at hsm
        have htb := (hnodeU u hu).2
        simp only [Bool.and_eq_true] at htb
        have h1 := (Bool.and_eq_true_iff.mp (allHashSet_sound htb.1.1.1.2 ρ hlo)).1
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1 k (mem_of_contains_array hsm))
    tboxNomSeeded := by
      intro k hklt hpt a hnd
      obtain ⟨r, hno, hrAct⟩ := hcl.tboxNomSeeded k hklt hpt a hnd
      cases hov : overrideLookup g.nomOverrides r with
      | none =>
        have hno' : (graftState st g).nodeOf[k]? = some r := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
        exact ⟨r, hno', (hact_iff r).mpr (.inl ⟨hrAct.1, hrAct, hnotDeact_of_nomNode hno hnd hov⟩)⟩
      | some u =>
        obtain ⟨_, _, _, hult, _⟩ := hovEntry r u hov
        have hno' : (graftState st g).nodeOf[k]? = some (n + u) := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
        exact ⟨n + u, hno', (hact_iff (n + u)).mpr (.inr ⟨by omega, by omega⟩)⟩
    aboxLabels := by
      intro ac hac
      obtain ⟨j, v, l, hlk, hno, hvAct, hlkl, hlmem⟩ := hcl.aboxLabels ac hac
      cases hov : overrideLookup g.nomOverrides v with
      | none =>
        have hno' : (graftState st g).nodeOf[j]? = some v := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]
        exact ⟨j, v, l, hlk, hno', (hact_iff v).mpr (.inl ⟨hvAct.1, hvAct, hnotDeact_of_nomLookup hno hlk hov⟩),
          hlkl, by rw [hlab_lt v hvAct.1]; exact hlmem⟩
      | some u =>
        obtain ⟨_, _, _, hult, _, hsub, _⟩ := hovEntry v u hov
        have hno' : (graftState st g).nodeOf[j]? = some (n + u) := by
          simp only [graftState, graftNodeOf_getElem?, hno, Option.map_some, hov]; rfl
        exact ⟨j, n + u, l, hlk, hno', (hact_iff (n + u)).mpr (.inr ⟨by omega, by omega⟩),
          hlkl, by rw [hlab_ge u hult]; exact hsub l hlmem⟩
    aboxDiffInds := by
      intro ab hab
      obtain ⟨ja, va, jb, vb, hlka, hnoa, hva, hlkb, hnob, hvb, hnot⟩ := hcl.aboxDiffInds ab hab
      have hvbMap : ∃ vb', (graftState st g).nodeOf[jb]? = some vb' ∧
          ActiveNode (graftState st g) (graftCrit crit g) vb' := by
        cases hovB : overrideLookup g.nomOverrides vb with
        | none =>
          exact ⟨vb, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB],
            (hact_iff vb).mpr (.inl ⟨hvb.1, hvb, hnotDeact_of_nomLookup hnob hlkb hovB⟩)⟩
        | some ub =>
          obtain ⟨_, _, _, hublt, _⟩ := hovEntry vb ub hovB
          exact ⟨n + ub, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB]; rfl,
            (hact_iff (n + ub)).mpr (.inr ⟨by omega, by omega⟩)⟩
      obtain ⟨vb', hnob', hvb'⟩ := hvbMap
      cases hovA : overrideLookup g.nomOverrides va with
      | none =>
        have hnoa' : (graftState st g).nodeOf[ja]? = some va := by
          simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA]
        exact ⟨ja, va, jb, vb', hlka, hnoa', (hact_iff va).mpr (.inl ⟨hva.1, hva, hnotDeact_of_nomLookup hnoa hlka hovA⟩),
          hlkb, hnob', hvb', by rw [hlab_lt va hva.1]; exact hnot⟩
      | some ua =>
        obtain ⟨_, _, _, hualt, _, hsub, hdiff, _⟩ := hovEntry va ua hovA
        have hnoa' : (graftState st g).nodeOf[ja]? = some (n + ua) := by
          simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA]; rfl
        have hdMem : (ja, jb) ∈ ctx.diffIndIds.toList := by
          have h1 := List.all_eq_true.mp hchDiff ab hab
          rw [hlka, hlkb] at h1
          exact mem_of_contains_array h1
        have hjaInUa : ja ∈ g.labels.getD ua {} := by
          have hrep := (hcl.nodeOfWf ja va hnoa).2
          have hjaVa : ja ∈ st.labels.getD va {} := hrep ▸ hcl.repInLabels va hva
          exact hsub ja hjaVa
        refine ⟨ja, n + ua, jb, vb', hlka, hnoa', (hact_iff (n + ua)).mpr (.inr ⟨by omega, by omega⟩),
          hlkb, hnob', hvb', ?_⟩
        rw [hlab_ge ua hualt]
        intro hjb
        exact hdiff (ja, jb) hdMem ⟨hjaInUa, hjb⟩
    aboxNegObj := by
      intro rab hrab
      obtain ⟨hch, ja, va, jb, vb, ρ, hlka, hnoa, hva, hlkb, hnob, hvb, hlkρ, hfwd, hrev⟩ :=
        hcl.aboxNegObj rab hrab
      have hvaMap : ∃ va', (graftState st g).nodeOf[ja]? = some va' ∧
          ActiveNode (graftState st g) (graftCrit crit g) va' := by
        cases hovA : overrideLookup g.nomOverrides va with
        | none =>
          exact ⟨va, by simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA],
            (hact_iff va).mpr (.inl ⟨hva.1, hva, hnotDeact_of_nomLookup hnoa hlka hovA⟩)⟩
        | some ua =>
          obtain ⟨_, _, _, hualt, _⟩ := hovEntry va ua hovA
          exact ⟨n + ua, by simp only [graftState, graftNodeOf_getElem?, hnoa, Option.map_some, hovA]; rfl,
            (hact_iff (n + ua)).mpr (.inr ⟨by omega, by omega⟩)⟩
      have hvbMap : ∃ vb', (graftState st g).nodeOf[jb]? = some vb' ∧
          ActiveNode (graftState st g) (graftCrit crit g) vb' := by
        cases hovB : overrideLookup g.nomOverrides vb with
        | none =>
          exact ⟨vb, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB],
            (hact_iff vb).mpr (.inl ⟨hvb.1, hvb, hnotDeact_of_nomLookup hnob hlkb hovB⟩)⟩
        | some ub =>
          obtain ⟨_, _, _, hublt, _⟩ := hovEntry vb ub hovB
          exact ⟨n + ub, by simp only [graftState, graftNodeOf_getElem?, hnob, Option.map_some, hovB]; rfl,
            (hact_iff (n + ub)).mpr (.inr ⟨by omega, by omega⟩)⟩
      obtain ⟨va', hnoa', hva'⟩ := hvaMap
      obtain ⟨vb', hnob', hvb'⟩ := hvbMap
      have hnegMem : (ρ, ja, jb) ∈ ctx.negObjIds.toList := by
        have h1 := List.all_eq_true.mp hchNegObj rab hrab
        rw [hlkρ, hlka, hlkb] at h1
        exact mem_of_contains_array h1
      refine ⟨hch, ja, va', jb, vb', ρ, hlka, hnoa', hva', hlkb, hnob', hvb', hlkρ, ?_, ?_⟩
      · intro jc u hno huAct hja
        simp only [graftState, graftNodeOf_getElem?, Option.map_eq_some_iff] at hno
        obtain ⟨u0, hno0, rfl⟩ := hno
        have hu0lt := (hcl.nodeOfWf jc u0 hno0).1
        cases hov : overrideLookup g.nomOverrides u0 with
        | none =>
          simp only [hov] at huAct hja ⊢
          have huSt : ActiveNode st crit u0 := by
            rcases (hact_iff u0).mp huAct with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          rw [hlab_lt u0 hu0lt] at hja
          obtain ⟨hlo, hout⟩ := hfwd jc u0 hno0 huSt hja
          refine ⟨by rw [hlo_lt u0 hu0lt, hlab_lt u0 hu0lt]; exact hlo, ?_⟩
          intro e he
          rw [hout_lt u0 hu0lt] at he
          have htlt := (hcl.outWf u0 huSt e he).1
          rw [hlab_lt e.target htlt]
          exact hout e he
        | some uL =>
          simp only [hov] at huAct hja ⊢
          obtain ⟨_, _, _, huLlt, _, _, _, hneg⟩ := hovEntry u0 uL hov
          rw [hlab_ge uL huLlt] at hja
          obtain ⟨hlo, hout⟩ := (hneg (ρ, ja, jb) hnegMem).1 hja
          refine ⟨by rw [hlo_ge uL huLlt, hlab_ge uL huLlt]; exact hlo, ?_⟩
          intro e he
          rw [hout_ge uL huLlt, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          exact hout e₀ he₀
      · intro jd u hno huAct hjb
        simp only [graftState, graftNodeOf_getElem?, Option.map_eq_some_iff] at hno
        obtain ⟨u0, hno0, rfl⟩ := hno
        have hu0lt := (hcl.nodeOfWf jd u0 hno0).1
        cases hov : overrideLookup g.nomOverrides u0 with
        | none =>
          simp only [hov] at huAct hjb ⊢
          have huSt : ActiveNode st crit u0 := by
            rcases (hact_iff u0).mp huAct with ⟨_, h, _⟩ | ⟨hge, _⟩
            · exact h
            · omega
          rw [hlab_lt u0 hu0lt] at hjb
          intro e he
          rw [hout_lt u0 hu0lt] at he
          have htlt := (hcl.outWf u0 huSt e he).1
          rw [hlab_lt e.target htlt]
          exact hrev jd u0 hno0 huSt hjb e he
        | some uL =>
          simp only [hov] at huAct hjb ⊢
          obtain ⟨_, _, _, huLlt, _, _, _, hneg⟩ := hovEntry u0 uL hov
          rw [hlab_ge uL huLlt] at hjb
          have hout := (hneg (ρ, ja, jb) hnegMem).2 hjb
          intro e he
          rw [hout_ge uL huLlt, Array.toList_map, List.mem_map] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          exact hout e₀ he₀
  }, ?_⟩
  -- Root condition where predecessor witnessing is disabled (`allowPred = false` or node `0`)
  intro u hu hnp
  have hv0 : ActiveNode (graftState st g) (graftCrit crit g) (n + u) :=
    (hact_iff _).mpr (.inr ⟨by omega, by omega⟩)
  have hnot : ¬ (n + u < n ∨ allowPred = true ∧ n + u ≠ n) := by
    rintro (hlt | ⟨hap, hne⟩)
    · omega
    rcases hnp with h | h
    · rw [h] at hap; cases hap
    · exact hne (by rw [h]; rfl)
  exact ⟨fun j hj ρ f hnd => (hsomeGen _ hv0 j hj ρ f hnd).resolve_right (fun h => hnot h.1),
    fun j hj cnt ρ f hnd hc => (hminGen _ hv0 j hj cnt ρ f hnd hc).resolve_right (fun h => hnot h.1)⟩

/-- Every certified local model grafts onto the saturation into a closed graph (`SatClosed`). -/
theorem checkLocalModel_satClosed (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    SatClosed c (graftState st g) (graftCrit crit g) :=
  (checkLocalModel_satClosed_root c hcore hctx hg).1

/-- `localRootOk` at local node `u` discharges the unravelling root condition at the grafted node
    `st.rep.size + u`: node `0` by `checkLocalModel_satClosed_root`, other nodes because they have no
    active predecessor (`rootSomeOk_of_noActiveInn`). -/
theorem localRootOk_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true)
    {u : Nat} (hu : u < g.rep.size) (h : localRootOk allowPred st g u = true) :
    RootSomeOk c (graftState st g) (graftCrit crit g) (st.rep.size + u) := by
  obtain ⟨hcl, hroot0⟩ := checkLocalModel_satClosed_root c hcore hctx hg
  unfold localRootOk at h
  rcases Bool.or_eq_true_iff.mp h with h0 | hno
  · rcases Bool.or_eq_true_iff.mp h0 with hap | h0
    · exact hroot0 u hu (.inl (by simpa using hap))
    · exact hroot0 u hu (.inr (beq_iff_eq.mp h0))
  · have hclSt := certifySatClosed_sound c hcore (by
      unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
      exact hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1)
    have hv : ActiveNode (graftState st g) (graftCrit crit g) (st.rep.size + u) :=
      (activeNode_graft_iff hclSt.clashedSize hclSt.critSize).mpr (.inr ⟨by omega, by omega⟩)
    have hgoutS : g.out.size = g.rep.size := by
      have h1 := hcl.outSize; have h2 := hclSt.outSize
      simp only [graftState, Array.size_append, Array.size_map] at h1; omega
    refine rootSomeOk_of_noActiveInn hcl hv fun ρ' w hin _ => ?_
    simp only [graftState] at hin
    rw [mem_graftInn_ge hu] at hin
    obtain ⟨u₀, hu₀, e, he, hres, _⟩ := hin
    have hu₀o : u₀ < g.out.size := hgoutS ▸ hu₀
    have hgo : g.out.getD u₀ #[] ∈ g.out.toList := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hu₀o, Option.getD_some]
      exact Array.mem_def.mp (Array.getElem_mem hu₀o)
    have h1 := array_all_sound (array_all_sound hno _ hgo) e he
    rw [hres] at h1
    simp at h1

/-! ### 6. Headline Soundness & Bulk Countermodel Theorems -/

/-- Generalized soundness theorem for certified local models at any local node `u < g.rep.size`:
    if `certLocalCertCtx` and `checkLocalModel` pass on a core problem, then for every `u < g.rep.size`
    there exists a model `i` of `p` and an element `x₀` realizing every concept in `g.labels[u]`,
    and a core named class `b` holds at `x₀` iff `b` appears as a positive literal in `g.labels[u]`. -/
theorem checkLocalModel_sound_at (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true)
    (u : Nat) (hu : u < g.rep.size) (hroot : localRootOk allowPred st g u = true) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧
      ∃ x₀ : i.Object,
        (∀ j ∈ g.labels.getD u {}, holds i x₀ (c.concept j)) ∧
        (∀ b : IRI, isCoreClassIRI b = true →
          (i.classes b x₀ ↔ ∃ j ∈ g.labels.getD u {}, c.concept j = .lit b true)) := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := checkLocalModel_satClosed c hcore hctx hg
  have hstClS : st.clashed.size = st.rep.size := by
    unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
    exact (certifySatClosed_sound c hcore hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1).clashedSize
  have hcritS : crit.size = st.rep.size := by
    unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
    exact (certifySatClosed_sound c hcore hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1).critSize
  have hlabS : st.labels.size = st.rep.size := by
    unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
    exact (certifySatClosed_sound c hcore hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1).labelsSize
  have hglabS : g.labels.size = g.rep.size := by
    have h1 := hcl.labelsSize
    simp only [graftState, Array.size_append] at h1
    omega
  let v₀ := st.rep.size + u
  have hv₀ : ActiveNode (graftState st g) (graftCrit crit g) v₀ :=
    (activeNode_graft_iff hstClS hcritS).mpr (.inr ⟨by omega, by omega⟩)
  have hv₀Lab : (graftState st g).labels.getD v₀ {} = g.labels.getD u {} := by
    simp only [graftState, v₀]
    rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
  have hrootV := localRootOk_sound c hcore hctx hg hu hroot
  have hm := unravel_models c hcl hcore hv₀ hrootV
  let i := unravelInterp c (graftState st g) (graftCrit crit g) v₀ hcl hv₀
  let x₀ := rootObj c (graftState st g) (graftCrit crit g) v₀ hcl hv₀
  refine ⟨i, hm, x₀, ?_, ?_⟩
  · intro j hj
    have hj' : j ∈ (graftState st g).labels.getD v₀ {} := hv₀Lab.symm ▸ hj
    have hjlt := hcl.labelInBounds v₀ hv₀ j hj'
    have hjRoot := (rootObj_labels_iff c hcl hv₀ j).mpr hj'
    exact unravel_holds_label hcl hcore hv₀ hrootV j hjlt x₀ hjRoot
  · intro b hcoreB'
    have hiff := unravel_named_iff c hcl hv₀ hcoreB'
    rw [hv₀Lab] at hiff
    exact hiff

/-- Headline soundness theorem for certified local models at root node `0`. -/
theorem checkLocalModel_sound (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧
      ∃ x₀ : i.Object,
        (∀ j ∈ g.labels.getD 0 {}, holds i x₀ (c.concept j)) ∧
        (∀ b : IRI, isCoreClassIRI b = true →
          (i.classes b x₀ ↔ ∃ j ∈ g.labels.getD 0 {}, c.concept j = .lit b true)) := by
  have hmPos : 0 < g.rep.size := Nat.pos_of_ne_zero fun hz => by
    unfold checkLocalModel at hg; simp [hz] at hg
  exact checkLocalModel_sound_at c hcoreB hctx hg 0 hmPos (by simp [localRootOk])

/-- Generalized bulk satisfiability and countermodel harvesting at any local node `u < g.rep.size`
    of a shared multi-root certified `LocalGraph`. -/
theorem checkLocalModel_sat_and_nonEntails_at (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true)
    (u : Nat) (hu : u < g.rep.size) (hroot : localRootOk allowPred st g u = true) :
    (∃ (i : Interpretation datatypeMap), p.Models i) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD u {} →
      ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD u {} →
      ∀ b, isCoreClassIRI b = true →
        (∀ idxB, c.table.lookup (.lit b true) = some idxB → idxB ∉ g.labels.getD u {}) →
        ¬ (∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x)) := by
  have hcore := certifyCoreProblem_sound c hcoreB
  obtain ⟨i, hm, x₀, hholds, hnamed⟩ := checkLocalModel_sound_at c hcoreB hctx hg u hu hroot
  refine ⟨⟨i, hm⟩, ?_, ?_⟩
  · intro a idx hlk hmem
    have ha := hholds idx hmem
    rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)] at ha
    exact ⟨i, hm, x₀, ha⟩
  · intro a idx hlk hmem b hcoreB' hnotB hent
    have ha := hholds idx hmem
    rw [c.concept_eq_of_getElem? (Table.lookup_spec hlk)] at ha
    have hb : i.classes b x₀ := hent i hm x₀ ha
    obtain ⟨j, hjMem, hcj⟩ := (hnamed b hcoreB').mp hb
    have hjlt : j < c.table.concepts.size := by
      have hcl := checkLocalModel_satClosed c hcore hctx hg
      have hstClS := (certifySatClosed_sound c hcore (by
        unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
        exact hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1)).clashedSize
      have hcritS := (certifySatClosed_sound c hcore (by
        unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
        exact hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1)).critSize
      have hlabS := (certifySatClosed_sound c hcore (by
        unfold certLocalCertCtx at hctx; dsimp only at hctx; simp only [Bool.and_eq_true] at hctx
        exact hctx.1.1.1.1.1.1.1.1.1.1.1.1.1.1)).labelsSize
      have hglabS : g.labels.size = g.rep.size := by
        have h1 := hcl.labelsSize
        simp only [graftState, Array.size_append] at h1
        omega
      have hv₀ : ActiveNode (graftState st g) (graftCrit crit g) (st.rep.size + u) :=
        (activeNode_graft_iff hstClS hcritS).mpr (.inr ⟨by omega, by omega⟩)
      have hv₀Lab : (graftState st g).labels.getD (st.rep.size + u) {} = g.labels.getD u {} := by
        simp only [graftState]
        rw [array_getD_append_right (by omega) (by rw [hlabS, hglabS]; omega), hlabS, Nat.add_sub_cancel_left]
      exact hcl.labelInBounds (st.rep.size + u) hv₀ j (hv₀Lab.symm ▸ hjMem)
    have hcj' : c.table.concepts[j]'hjlt = .lit b true := by
      have : c.concept j = c.table.concepts[j]'hjlt := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
      exact this.symm.trans hcj
    have hlkB : c.table.lookup (.lit b true) = some j := by
      rw [← hcj']; exact hcore.canon.lookupComplete j hjlt
    exact hnotB j hlkB hjMem

/-- Bulk satisfiability and countermodel harvesting from a single certified `LocalGraph`:
    proves `a` is satisfiable AND simultaneously refutes `a ⊑ b` for every core named class `b`
    absent from `g.labels[0]`. -/
theorem checkLocalModel_sat_and_nonEntails (c : CoreTBox p)
    {st : State} {crit : Array Bool} {ctx : LocalCertCtx} {g : LocalGraph} {allowPred : Bool}
    (hcoreB : certifyCoreProblem c = true)
    (hctx : certLocalCertCtx c c.index st crit ctx = true)
    (hg : checkLocalModel c c.index st crit ctx g allowPred = true) :
    (∃ (i : Interpretation datatypeMap), p.Models i) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD 0 {} →
      ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x) ∧
    (∀ a idx, c.table.lookup (.lit a true) = some idx → idx ∈ g.labels.getD 0 {} →
      ∀ b, isCoreClassIRI b = true →
        (∀ idxB, c.table.lookup (.lit b true) = some idxB → idxB ∉ g.labels.getD 0 {}) →
        ¬ (∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x)) := by
  have hmPos : 0 < g.rep.size := Nat.pos_of_ne_zero fun hz => by
    unfold checkLocalModel at hg; simp [hz] at hg
  exact checkLocalModel_sat_and_nonEntails_at c hcoreB hctx hg 0 hmPos (by simp [localRootOk])

end Sabrina.OWL2.SatGraph.Coupled
