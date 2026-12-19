import Sabrina.Kernel.SaturationCompleteness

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

/-- `overrideLookup ov` as a hash map, built in one pass (`overrideIndex_getElem?`): the earliest
pair for a node wins, as in `overrideLookup`. -/
def overrideIndex (ov : Array (Nat × Nat)) : Std.HashMap Nat Nat :=
  ov.foldr (fun p m => m.insert p.1 p.2) {}

theorem overrideIndex_getElem? (ov : Array (Nat × Nat)) (r : Nat) :
    (overrideIndex ov)[r]? = overrideLookup ov r := by
  rcases ov with ⟨l⟩
  simp only [overrideIndex, overrideLookup, List.foldr_toArray', List.findSome?_toArray]
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.findSome?_cons]
    by_cases h : p.1 = r
    · simp [h]
    · simp [h, ih]

/-- Redirect `st.nodeOf` entries targeting overridden saturation nodes `r` to `st.rep.size + u`.
Looks overrides up in `overrideIndex`: one pass over `nomOverrides`, not one per entry. -/
def graftNodeOf (st : State) (g : LocalGraph) : Std.HashMap Nat Nat :=
  let n := st.rep.size
  let ix := overrideIndex g.nomOverrides
  st.nodeOf.map fun _ v =>
    match ix[v]? with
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

def parAllRange4 (n : Nat) (f : Nat → Bool) : Bool :=
  if n < 2048 then allRange n f
  else
    let q := n / 8
    let t1 := Task.spawn fun _ => allRangeAux f q 0
    let t2 := Task.spawn fun _ => allRangeAux f q q
    let t3 := Task.spawn fun _ => allRangeAux f q (2 * q)
    let t4 := Task.spawn fun _ => allRangeAux f q (3 * q)
    let t5 := Task.spawn fun _ => allRangeAux f q (4 * q)
    let t6 := Task.spawn fun _ => allRangeAux f q (5 * q)
    let t7 := Task.spawn fun _ => allRangeAux f q (6 * q)
    let b8 := allRangeAux f (n - 7 * q) (7 * q)
    t1.get && t2.get && t3.get && t4.get && t5.get && t6.get && t7.get && b8

theorem parAllRange4_sound {n : Nat} {f : Nat → Bool} (h : parAllRange4 n f = true) :
    ∀ k, k < n → f k = true := by
  unfold parAllRange4 at h
  by_cases hlt : n < 2048
  · rw [ite_eq_left hlt] at h
    exact allRange_sound h
  · rw [ite_eq_right hlt] at h
    dsimp only at h
    simp only [Task.spawn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    intro k hk
    by_cases hk1 : k < n / 8
    · exact allRangeAux_sound f (n / 8) 0 h1 k (Nat.zero_le _) (by omega)
    · by_cases hk2 : k < 2 * (n / 8)
      · exact allRangeAux_sound f (n / 8) (n / 8) h2 k (by omega) (by omega)
      · by_cases hk3 : k < 3 * (n / 8)
        · exact allRangeAux_sound f (n / 8) (2 * (n / 8)) h3 k (by omega) (by omega)
        · by_cases hk4 : k < 4 * (n / 8)
          · exact allRangeAux_sound f (n / 8) (3 * (n / 8)) h4 k (by omega) (by omega)
          · by_cases hk5 : k < 5 * (n / 8)
            · exact allRangeAux_sound f (n / 8) (4 * (n / 8)) h5 k (by omega) (by omega)
            · by_cases hk6 : k < 6 * (n / 8)
              · exact allRangeAux_sound f (n / 8) (5 * (n / 8)) h6 k (by omega) (by omega)
              · by_cases hk7 : k < 7 * (n / 8)
                · exact allRangeAux_sound f (n / 8) (6 * (n / 8)) h7 k (by omega) (by omega)
                · exact allRangeAux_sound f (n - 7 * (n / 8)) (7 * (n / 8)) h8 k (by omega) (by omega)

/-- Evaluate two pure Boolean checks in parallel when `large = true`. -/
def parAnd2 (large : Bool) (a b : Unit → Bool) : Bool :=
  if large then
    let t1 := Task.spawn a
    let b2 := b ()
    t1.get && b2
  else
    a () && b ()

theorem parAnd2_eq (large : Bool) (a b : Unit → Bool) :
    parAnd2 large a b = (a () && b ()) := by
  unfold parAnd2; cases large <;> simp [Task.spawn]

/-- HashSet index over an `Array` for O(1) membership checks in certificates. -/
def arrayContainsSet {α : Type} [BEq α] [Hashable α] (a : Array α) : Std.HashSet α :=
  a.foldl (fun s e => s.insert e) {}

theorem mem_of_arrayContainsSet {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {a : Array α} {x : α} (h : (arrayContainsSet a).contains x = true) : x ∈ a.toList := by
  have h1 : x ∈ arrayContainsSet a := Std.HashSet.contains_iff_mem.mp h
  unfold arrayContainsSet at h1
  rw [← Array.foldl_toList] at h1
  have hfold : ∀ (l : List α) (s : Std.HashSet α),
      x ∈ l.foldl (fun acc e => acc.insert e) s → x ∈ s ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro s hs; exact .inl hs
    | cons y rest ih =>
      intro s hs
      simp only [List.foldl_cons] at hs
      rcases ih _ hs with hmem | hrest
      · rcases Std.HashSet.mem_insert.mp hmem with hbeq | hs0
        · exact .inr (List.mem_cons.mpr (.inl (beq_iff_eq.mp hbeq).symm))
        · exact .inl hs0
      · exact .inr (List.mem_cons_of_mem _ hrest)
  rcases hfold a.toList {} h1 with h0 | hm
  · exact absurd h0 (by simp)
  · exact hm

theorem not_mem_of_not_contains_array {α : Type} [BEq α] [LawfulBEq α] {a : Array α} {x : α}
    (h : (!a.contains x) = true) : x ∉ a.toList := by
  intro hm
  rw [Array.contains_iff_mem.mpr (Array.mem_def.mpr hm)] at h
  cases h

theorem array_eq_empty_of_toList_nil {α : Type} {a : Array α} (h : a.toList = []) :
    a = #[] := by
  cases a with
  | mk l => simp at h; subst h; rfl

def isActiveB (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  decide (v < st.rep.size) && !crit.getD v false && !st.clashed.getD v false

theorem isActiveB_iff {st : State} {crit : Array Bool} {v : Nat} :
    isActiveB st crit v = true ↔ ActiveNode st crit v := by
  unfold isActiveB ActiveNode
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

def hasPosNomList (c : CoreTBox p) (ll : Array Nat) : Bool :=
  ll.any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

theorem hasPosNomList_iff (c : CoreTBox p) {lab : Std.HashSet Nat} {ll : Array Nat}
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

theorem array_getD_append_left {α : Type} {a b : Array α} {i : Nat} {d : α}
    (hi : i < a.size) : (a ++ b).getD i d = a.getD i d := by
  have hlt : i < (a ++ b).size := by simp; omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hi]
  simp [Array.getElem_append_left hi]

theorem array_getD_append_right {α : Type} {a b : Array α} {i : Nat} {d : α}
    (hge : a.size ≤ i) (hlt : i < a.size + b.size) :
    (a ++ b).getD i d = b.getD (i - a.size) d := by
  have hlt1 : i < (a ++ b).size := by simp; omega
  have hlt2 : i - a.size < b.size := by omega
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hlt1, Array.getElem?_eq_getElem hlt2]
  simp [Array.getElem_append_right hge]

theorem mem_graftExtraInn_iff {n : Nat} {g : LocalGraph} {w : Nat} {pair : Nat × Nat} :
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

theorem mem_graftInn_lt {st : State} {g : LocalGraph} {w : Nat}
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

theorem mem_graftInn_ge {st : State} {g : LocalGraph} {u' : Nat}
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

theorem overrideLookup_mem {ov : Array (Nat × Nat)} {r u : Nat}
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

theorem graftNodeOf_getElem? (st : State) (g : LocalGraph) (k : Nat) :
    (graftNodeOf st g)[k]? =
      st.nodeOf[k]?.map fun v =>
        match overrideLookup g.nomOverrides v with
        | some u => st.rep.size + u
        | none => v := by
  simp [graftNodeOf, Std.HashMap.getElem?_map, overrideIndex_getElem?]

theorem activeNode_graft_iff {st : State} {crit : Array Bool} {g : LocalGraph}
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


end Sabrina.OWL2.SatGraph.Coupled
