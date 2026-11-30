import Sabrina.OWL2.Tableau.SROIQD.Semantics
import Sabrina.OWL2.Tableau.SROIQD.ConceptHash

/-!
# Interned core representation (architecture v2, V1)

One integer representation of a normalized problem, shared by the v2 engines. Every concept
and subconcept of the TBox gets an id whose `Node` records its shape with the ids of its
children and roles, so saturation and search walk integers instead of strings or concept
trees. Roles get ids as well.

Interning is self-verifying (as `FastCB.internExprRaw`): a hash-map hit is used only when the
stored concept is equal to the requested one, so correctness does not depend on hash-map
invariants. `Table.WF` states that every node decodes to its concept, with children earlier in
the table; `intern_spec` proves interning preserves it and returns an id for exactly the given
concept. `CoreTBox p` lists the TBox and role inclusions of a `Problem` as id pairs, with
proofs that they are exactly `p`'s (`CoreTBox.tbox_iff`, `CoreTBox.rules_iff`), so a
statement about the ids is a statement about `p`.
-/

namespace Sabrina.OWL2.Interned

open Sabrina.OWL2.SROIQD

local instance : Hashable Concept := ⟨hashConcept⟩

/-- Shape of an interned concept: constructors over child and role ids. Nominals, `Self`, and
    data restrictions are kept whole (`atom`). -/
inductive Node where
  | top
  | bottom
  | lit (name : IRI) (positive : Bool)
  | conj (left right : Nat)
  | disj (left right : Nat)
  | some (role filler : Nat)
  | all (role filler : Nat)
  | min (count role filler : Nat)
  | max (count role filler : Nat)
  | atom (c : Concept)
  deriving Inhabited

structure Table where
  concepts : Array Concept := #[]
  nodes : Array Node := #[]
  ids : Std.HashMap Concept Nat := {}
  roles : Array Sabrina.ALC.OrientedRole := #[]
  roleIds : Std.HashMap Sabrina.ALC.OrientedRole Nat := {}

namespace Table

/-- Node `i` decodes to concept `i`, with children earlier in the table. -/
def NodeOK (t : Table) (i : Nat) : Prop :=
  match t.nodes[i]?, t.concepts[i]? with
  | some n, some c =>
    match n with
    | .top => c = .top
    | .bottom => c = .bottom
    | .lit a b => c = .lit a b
    | .conj l r => l < i ∧ r < i ∧
        ∃ cl cr, t.concepts[l]? = some cl ∧ t.concepts[r]? = some cr ∧ c = .conj cl cr
    | .disj l r => l < i ∧ r < i ∧
        ∃ cl cr, t.concepts[l]? = some cl ∧ t.concepts[r]? = some cr ∧ c = .disj cl cr
    | .some ρ f => f < i ∧ ∃ rr cf, t.roles[ρ]? = some rr ∧ t.concepts[f]? = some cf ∧ c = .some rr cf
    | .all ρ f => f < i ∧ ∃ rr cf, t.roles[ρ]? = some rr ∧ t.concepts[f]? = some cf ∧ c = .all rr cf
    | .min n ρ f => f < i ∧
        ∃ rr cf, t.roles[ρ]? = some rr ∧ t.concepts[f]? = some cf ∧ c = .min n rr cf
    | .max n ρ f => f < i ∧
        ∃ rr cf, t.roles[ρ]? = some rr ∧ t.concepts[f]? = some cf ∧ c = .max n rr cf
    | .atom c' => c = c'
  | _, _ => False

structure WF (t : Table) : Prop where
  size : t.nodes.size = t.concepts.size
  nodes : ∀ i, i < t.nodes.size → t.NodeOK i

/-- `t'` keeps every concept, node and role of `t` at the same id. -/
structure Extends (t t' : Table) : Prop where
  concepts : ∀ i, i < t.concepts.size → t'.concepts[i]? = t.concepts[i]?
  nodes : ∀ i, i < t.nodes.size → t'.nodes[i]? = t.nodes[i]?
  roles : ∀ i, i < t.roles.size → t'.roles[i]? = t.roles[i]?
  conceptsLe : t.concepts.size ≤ t'.concepts.size
  nodesLe : t.nodes.size ≤ t'.nodes.size
  rolesLe : t.roles.size ≤ t'.roles.size

theorem Extends.refl (t : Table) : Extends t t :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Extends.trans {t₁ t₂ t₃ : Table} (h₁ : Extends t₁ t₂) (h₂ : Extends t₂ t₃) :
    Extends t₁ t₃ :=
  ⟨fun i hi => (h₂.concepts i (Nat.lt_of_lt_of_le hi h₁.conceptsLe)).trans (h₁.concepts i hi),
   fun i hi => (h₂.nodes i (Nat.lt_of_lt_of_le hi h₁.nodesLe)).trans (h₁.nodes i hi),
   fun i hi => (h₂.roles i (Nat.lt_of_lt_of_le hi h₁.rolesLe)).trans (h₁.roles i hi),
   Nat.le_trans h₁.conceptsLe h₂.conceptsLe, Nat.le_trans h₁.nodesLe h₂.nodesLe,
   Nat.le_trans h₁.rolesLe h₂.rolesLe⟩

theorem lt_of_getElem? {α : Type} {xs : Array α} {i : Nat} {v : α} (h : xs[i]? = some v) :
    i < xs.size := by
  apply Classical.byContradiction; intro hge
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h

/-- Concept lookups survive extension. -/
theorem Extends.concept {t t' : Table} (h : Extends t t') {i : Nat} {c : Concept}
    (hc : t.concepts[i]? = some c) : t'.concepts[i]? = some c :=
  (h.concepts i (lt_of_getElem? hc)).trans hc

theorem Extends.role {t t' : Table} (h : Extends t t') {i : Nat} {r : Sabrina.ALC.OrientedRole}
    (hr : t.roles[i]? = some r) : t'.roles[i]? = some r :=
  (h.roles i (lt_of_getElem? hr)).trans hr

theorem NodeOK.mono {t t' : Table} (h : Extends t t') {i : Nat} (hi : i < t.nodes.size)
    (hc : i < t.concepts.size) (hok : t.NodeOK i) : t'.NodeOK i := by
  unfold NodeOK at hok ⊢
  rw [h.nodes i hi, h.concepts i hc]
  cases hn : t.nodes[i]? with
  | none => rw [hn] at hok; exact hok
  | some n =>
    cases hcc : t.concepts[i]? with
    | none => rw [hn, hcc] at hok; exact hok
    | some c =>
      rw [hn, hcc] at hok
      simp only at hok ⊢
      cases n with
      | conj l r =>
        obtain ⟨hl, hr, cl, cr, h1, h2, h3⟩ := hok
        exact ⟨hl, hr, cl, cr, h.concept h1, h.concept h2, h3⟩
      | disj l r =>
        obtain ⟨hl, hr, cl, cr, h1, h2, h3⟩ := hok
        exact ⟨hl, hr, cl, cr, h.concept h1, h.concept h2, h3⟩
      | some ρ f =>
        obtain ⟨hf, rr, cf, h1, h2, h3⟩ := hok
        exact ⟨hf, rr, cf, h.role h1, h.concept h2, h3⟩
      | all ρ f =>
        obtain ⟨hf, rr, cf, h1, h2, h3⟩ := hok
        exact ⟨hf, rr, cf, h.role h1, h.concept h2, h3⟩
      | min n ρ f =>
        obtain ⟨hf, rr, cf, h1, h2, h3⟩ := hok
        exact ⟨hf, rr, cf, h.role h1, h.concept h2, h3⟩
      | max n ρ f =>
        obtain ⟨hf, rr, cf, h1, h2, h3⟩ := hok
        exact ⟨hf, rr, cf, h.role h1, h.concept h2, h3⟩
      | _ => exact hok

/-! ### Roles -/

/-- Id of a role, adding it if new. A hash-map hit is used only when it is verified. -/
def internRole (t : Table) (r : Sabrina.ALC.OrientedRole) : Nat × Table :=
  let push : Nat × Table :=
    (t.roles.size, { t with roles := t.roles.push r, roleIds := t.roleIds.insert r t.roles.size })
  match t.roleIds[r]? with
  | some j => if t.roles[j]? == some r then (j, t) else push
  | none => push

theorem internRole_spec {t : Table} (hwf : t.WF) (r : Sabrina.ALC.OrientedRole) :
    let res := t.internRole r
    res.2.WF ∧ Extends t res.2 ∧ res.2.roles[res.1]? = some r := by
  have hpush :
      let t' : Table := { t with roles := t.roles.push r, roleIds := t.roleIds.insert r t.roles.size }
      t'.WF ∧ Extends t t' ∧ t'.roles[t.roles.size]? = some r := by
    have hext : Extends t { t with roles := t.roles.push r, roleIds := t.roleIds.insert r t.roles.size } :=
      ⟨fun _ _ => rfl, fun _ _ => rfl,
       fun i hi => by simp [Array.getElem?_push_lt hi],
       Nat.le_refl _, Nat.le_refl _, by simp⟩
    refine ⟨⟨hwf.size, fun i hi => NodeOK.mono hext hi (hwf.size ▸ hi) (hwf.nodes i hi)⟩, hext, ?_⟩
    simp
  unfold internRole
  cases hj : t.roleIds[r]? with
  | none => exact hpush
  | some j =>
    simp only
    split
    · rename_i hc
      exact ⟨hwf, Extends.refl t, beq_iff_eq.mp hc⟩
    · exact hpush

-- Keep `internRole` folded inside `intern`'s equations.
attribute [local irreducible] internRole

/-! ### Concepts -/

/-- Verified lookup: a hash-map hit counts only when the stored concept is the one asked for. -/
def lookup (t : Table) (c : Concept) : Option Nat :=
  match t.ids[c]? with
  | some j => if t.concepts[j]? == some c then some j else none
  | none => none

theorem lookup_spec {t : Table} {c : Concept} {j : Nat} (h : t.lookup c = some j) :
    t.concepts[j]? = some c := by
  unfold lookup at h
  split at h
  · split at h
    · rename_i hc; cases h; exact beq_iff_eq.mp hc
    · cases h
  · cases h

/-- Append a node for `c`. -/
def pushNode (t : Table) (c : Concept) (n : Node) : Nat × Table :=
  (t.concepts.size,
   { t with concepts := t.concepts.push c, nodes := t.nodes.push n,
            ids := t.ids.insert c t.concepts.size })

theorem pushNode_extends {t : Table} (hwf : t.WF) (c : Concept) (n : Node) :
    Extends t (t.pushNode c n).2 :=
  ⟨fun i hi => by simp [pushNode, Array.getElem?_push_lt hi],
   fun i hi => by simp [pushNode, Array.getElem?_push_lt hi],
   fun _ _ => rfl, by simp [pushNode], by simp [pushNode], Nat.le_refl _⟩

/-- `pushNode` keeps `WF` when the new node decodes to `c` over the old table. -/
theorem pushNode_wf {t : Table} (hwf : t.WF) (c : Concept) (n : Node)
    (hok : (t.pushNode c n).2.NodeOK t.concepts.size) : (t.pushNode c n).2.WF := by
  have hext := pushNode_extends hwf c n
  refine ⟨by simp [pushNode, hwf.size], fun i hi => ?_⟩
  simp only [pushNode, Array.size_push] at hi
  by_cases hlt : i < t.nodes.size
  · exact NodeOK.mono hext hlt (hwf.size ▸ hlt) (hwf.nodes i hlt)
  · have : i = t.concepts.size := by rw [← hwf.size]; omega
    subst this
    exact hok

theorem pushNode_get {t : Table} (hwf : t.WF) (c : Concept) (n : Node) :
    (t.pushNode c n).2.concepts[t.concepts.size]? = some c ∧
    (t.pushNode c n).2.nodes[t.concepts.size]? = some n := by
  refine ⟨by simp [pushNode], ?_⟩
  simp [pushNode, ← hwf.size]

/-- Id of a concept, interning its subconcepts first. -/
def intern (t : Table) : Concept → Nat × Table
  | c@(.top) => match t.lookup c with | some j => (j, t) | none => t.pushNode c .top
  | c@(.bottom) => match t.lookup c with | some j => (j, t) | none => t.pushNode c .bottom
  | c@(.lit a b) => match t.lookup c with | some j => (j, t) | none => t.pushNode c (.lit a b)
  | c@(.conj a b) =>
    match t.lookup c with
    | some j => (j, t)
    | none =>
      let (ia, t₁) := t.intern a
      let (ib, t₂) := t₁.intern b
      t₂.pushNode c (.conj ia ib)
  | c@(.disj a b) =>
    match t.lookup c with
    | some j => (j, t)
    | none =>
      let (ia, t₁) := t.intern a
      let (ib, t₂) := t₁.intern b
      t₂.pushNode c (.disj ia ib)
  | c@(.some r f) =>
    match t.lookup c with
    | some j => (j, t)
    | none =>
      let (ρ, t₁) := t.internRole r
      let (i, t₂) := t₁.intern f
      t₂.pushNode c (.some ρ i)
  | c@(.all r f) =>
    match t.lookup c with
    | some j => (j, t)
    | none =>
      let (ρ, t₁) := t.internRole r
      let (i, t₂) := t₁.intern f
      t₂.pushNode c (.all ρ i)
  | c@(.min n r f) =>
    match t.lookup c with
    | some j => (j, t)
    | none =>
      let (ρ, t₁) := t.internRole r
      let (i, t₂) := t₁.intern f
      t₂.pushNode c (.min n ρ i)
  | c@(.max n r f) =>
    match t.lookup c with
    | some j => (j, t)
    | none =>
      let (ρ, t₁) := t.internRole r
      let (i, t₂) := t₁.intern f
      t₂.pushNode c (.max n ρ i)
  | c => match t.lookup c with | some j => (j, t) | none => t.pushNode c (.atom c)

/-- What interning guarantees. -/
def InternOK (t : Table) (c : Concept) (res : Nat × Table) : Prop :=
  res.2.WF ∧ Extends t res.2 ∧ res.2.concepts[res.1]? = some c

theorem InternOK.of_lookup {t : Table} (hwf : t.WF) {c : Concept} {j : Nat}
    (h : t.lookup c = some j) : InternOK t c (j, t) :=
  ⟨hwf, Extends.refl t, lookup_spec h⟩

/-- A leaf node (no children) for `c`. -/
theorem InternOK.leaf {t : Table} (hwf : t.WF) (c : Concept) (n : Node)
    (hdec : match n with
      | .top => c = .top | .bottom => c = .bottom | .lit a b => c = .lit a b
      | .atom c' => c = c' | _ => False) :
    InternOK t c (t.pushNode c n) := by
  have hget := pushNode_get hwf c n
  refine ⟨pushNode_wf hwf c n ?_, pushNode_extends hwf c n, hget.1⟩
  unfold NodeOK
  rw [hget.1, hget.2]
  cases n <;> simp_all

theorem intern_spec {t : Table} (hwf : t.WF) : ∀ (c : Concept), InternOK t c (t.intern c) := by
  intro c
  induction c generalizing t with
  | top =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · exact InternOK.leaf hwf _ .top rfl
  | bottom =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · exact InternOK.leaf hwf _ .bottom rfl
  | lit a b =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · exact InternOK.leaf hwf _ (.lit a b) rfl
  | conj a b iha ihb =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · obtain ⟨hw₁, he₁, hg₁⟩ := iha (t := t) hwf
      obtain ⟨hw₂, he₂, hg₂⟩ := ihb (t := (t.intern a).2) hw₁
      let t₂ := ((t.intern a).2.intern b).2
      have hget := pushNode_get hw₂ (.conj a b) (.conj (t.intern a).1 ((t.intern a).2.intern b).1)
      refine ⟨pushNode_wf hw₂ _ _ ?_, he₁.trans (he₂.trans (pushNode_extends hw₂ _ _)), hget.1⟩
      have hext := pushNode_extends hw₂ (.conj a b) (.conj (t.intern a).1 ((t.intern a).2.intern b).1)
      unfold NodeOK
      rw [hget.1, hget.2]
      simp only
      refine ⟨?_, ?_, a, b, hext.concept (he₂.concept hg₁), hext.concept hg₂, rfl⟩
      · exact Nat.lt_of_lt_of_le (lt_of_getElem? hg₁) he₂.conceptsLe
      · exact lt_of_getElem? hg₂
  | disj a b iha ihb =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · obtain ⟨hw₁, he₁, hg₁⟩ := iha (t := t) hwf
      obtain ⟨hw₂, he₂, hg₂⟩ := ihb (t := (t.intern a).2) hw₁
      let t₂ := ((t.intern a).2.intern b).2
      have hget := pushNode_get hw₂ (.disj a b) (.disj (t.intern a).1 ((t.intern a).2.intern b).1)
      refine ⟨pushNode_wf hw₂ _ _ ?_, he₁.trans (he₂.trans (pushNode_extends hw₂ _ _)), hget.1⟩
      have hext := pushNode_extends hw₂ (.disj a b) (.disj (t.intern a).1 ((t.intern a).2.intern b).1)
      unfold NodeOK
      rw [hget.1, hget.2]
      simp only
      refine ⟨?_, ?_, a, b, hext.concept (he₂.concept hg₁), hext.concept hg₂, rfl⟩
      · exact Nat.lt_of_lt_of_le (lt_of_getElem? hg₁) he₂.conceptsLe
      · exact lt_of_getElem? hg₂
  | some r f ih =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · obtain ⟨hw₁, he₁, hr₁⟩ := internRole_spec hwf r
      obtain ⟨hw₂, he₂, hg₂⟩ := ih (t := (t.internRole r).2) hw₁
      let t₂ := ((t.internRole r).2.intern f).2
      have hget := pushNode_get hw₂ (.some r f) (.some (t.internRole r).1 ((t.internRole r).2.intern f).1)
      refine ⟨pushNode_wf hw₂ _ _ ?_, he₁.trans (he₂.trans (pushNode_extends hw₂ _ _)), hget.1⟩
      have hext := pushNode_extends hw₂ (.some r f) (.some (t.internRole r).1 ((t.internRole r).2.intern f).1)
      unfold NodeOK
      rw [hget.1, hget.2]
      simp only
      exact ⟨lt_of_getElem? hg₂, r, f, hext.role (he₂.role hr₁), hext.concept hg₂, rfl⟩
  | all r f ih =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · obtain ⟨hw₁, he₁, hr₁⟩ := internRole_spec hwf r
      obtain ⟨hw₂, he₂, hg₂⟩ := ih (t := (t.internRole r).2) hw₁
      let t₂ := ((t.internRole r).2.intern f).2
      have hget := pushNode_get hw₂ (.all r f) (.all (t.internRole r).1 ((t.internRole r).2.intern f).1)
      refine ⟨pushNode_wf hw₂ _ _ ?_, he₁.trans (he₂.trans (pushNode_extends hw₂ _ _)), hget.1⟩
      have hext := pushNode_extends hw₂ (.all r f) (.all (t.internRole r).1 ((t.internRole r).2.intern f).1)
      unfold NodeOK
      rw [hget.1, hget.2]
      simp only
      exact ⟨lt_of_getElem? hg₂, r, f, hext.role (he₂.role hr₁), hext.concept hg₂, rfl⟩
  | min n r f ih =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · obtain ⟨hw₁, he₁, hr₁⟩ := internRole_spec hwf r
      obtain ⟨hw₂, he₂, hg₂⟩ := ih (t := (t.internRole r).2) hw₁
      let t₂ := ((t.internRole r).2.intern f).2
      have hget := pushNode_get hw₂ (.min n r f) (.min n (t.internRole r).1 ((t.internRole r).2.intern f).1)
      refine ⟨pushNode_wf hw₂ _ _ ?_, he₁.trans (he₂.trans (pushNode_extends hw₂ _ _)), hget.1⟩
      have hext := pushNode_extends hw₂ (.min n r f) (.min n (t.internRole r).1 ((t.internRole r).2.intern f).1)
      unfold NodeOK
      rw [hget.1, hget.2]
      simp only
      exact ⟨lt_of_getElem? hg₂, r, f, hext.role (he₂.role hr₁), hext.concept hg₂, rfl⟩
  | max n r f ih =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · obtain ⟨hw₁, he₁, hr₁⟩ := internRole_spec hwf r
      obtain ⟨hw₂, he₂, hg₂⟩ := ih (t := (t.internRole r).2) hw₁
      let t₂ := ((t.internRole r).2.intern f).2
      have hget := pushNode_get hw₂ (.max n r f) (.max n (t.internRole r).1 ((t.internRole r).2.intern f).1)
      refine ⟨pushNode_wf hw₂ _ _ ?_, he₁.trans (he₂.trans (pushNode_extends hw₂ _ _)), hget.1⟩
      have hext := pushNode_extends hw₂ (.max n r f) (.max n (t.internRole r).1 ((t.internRole r).2.intern f).1)
      unfold NodeOK
      rw [hget.1, hget.2]
      simp only
      exact ⟨lt_of_getElem? hg₂, r, f, hext.role (he₂.role hr₁), hext.concept hg₂, rfl⟩
  | _ =>
    unfold intern; split
    · rename_i j h; exact InternOK.of_lookup hwf h
    · exact InternOK.leaf hwf _ (.atom _) rfl

theorem empty_wf : ({} : Table).WF := ⟨rfl, fun i hi => by simp at hi⟩

end Table

/-! ### The interned TBox of a problem -/

/-- The TBox and role inclusions of `p` as id pairs over one table, exactly `p`'s. -/
structure CoreTBox (p : Problem) where
  table : Table
  tbox : Array (Nat × Nat)
  rules : Array (Nat × Nat)
  wf : table.WF
  tboxSound : ∀ e ∈ tbox.toList, ∃ q ∈ p.tbox,
    table.concepts[e.1]? = some q.sub ∧ table.concepts[e.2]? = some q.sup
  tboxComplete : ∀ q ∈ p.tbox, ∃ e ∈ tbox.toList,
    table.concepts[e.1]? = some q.sub ∧ table.concepts[e.2]? = some q.sup
  rulesSound : ∀ e ∈ rules.toList, ∃ rs ∈ p.rules,
    table.roles[e.1]? = some rs.1 ∧ table.roles[e.2]? = some rs.2
  rulesComplete : ∀ rs ∈ p.rules, ∃ e ∈ rules.toList,
    table.roles[e.1]? = some rs.1 ∧ table.roles[e.2]? = some rs.2

namespace CoreTBox

/-- Intern a list of inclusions, appending their id pairs. -/
def addTBox : List Inclusion → Table → Array (Nat × Nat) → Table × Array (Nat × Nat)
  | [], t, arr => (t, arr)
  | q :: rest, t, arr =>
    let r₁ := t.intern q.sub
    let r₂ := r₁.2.intern q.sup
    addTBox rest r₂.2 (arr.push (r₁.1, r₂.1))

theorem addTBox_spec : ∀ (qs : List Inclusion) (t : Table) (arr : Array (Nat × Nat)), t.WF →
    let res := addTBox qs t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    (∀ e ∈ res.2.toList, e ∈ arr.toList ∨ ∃ q ∈ qs,
      res.1.concepts[e.1]? = some q.sub ∧ res.1.concepts[e.2]? = some q.sup) ∧
    (∀ e ∈ arr.toList, e ∈ res.2.toList) ∧
    (∀ q ∈ qs, ∃ e ∈ res.2.toList,
      res.1.concepts[e.1]? = some q.sub ∧ res.1.concepts[e.2]? = some q.sup) := by
  intro qs
  induction qs with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, fun e he => .inl he, fun _ h => h, fun _ h => by simp at h⟩
  | cons q rest ih =>
    intro t arr hwf
    have h₁ := Table.intern_spec hwf q.sub
    have h₂ := Table.intern_spec h₁.1 q.sup
    obtain ⟨hx, hw, hs, hp, hc⟩ := ih ((t.intern q.sub).2.intern q.sup).2
      (arr.push ((t.intern q.sub).1, ((t.intern q.sub).2.intern q.sup).1)) h₂.1
    simp only [addTBox]
    refine ⟨(h₁.2.1.trans h₂.2.1).trans hx, hw, fun e he => ?_, fun e he => hp e (by simp [he]), fun q' hq' => ?_⟩
    · rcases hs e he with hin | ⟨q', hq', h⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | rfl
        · exact .inl hin
        · exact .inr ⟨q, by simp, hx.concept (h₂.2.1.concept h₁.2.2), hx.concept h₂.2.2⟩
      · exact .inr ⟨q', by simp [hq'], h⟩
    · rcases List.mem_cons.mp hq' with rfl | hr
      · exact ⟨((t.intern q'.sub).1, ((t.intern q'.sub).2.intern q'.sup).1), hp _ (by simp),
          hx.concept (h₂.2.1.concept h₁.2.2), hx.concept h₂.2.2⟩
      · exact hc q' hr

/-- Intern a list of role inclusions, appending their id pairs. -/
def addRules : List (Sabrina.ALC.OrientedRole × Sabrina.ALC.OrientedRole) → Table →
    Array (Nat × Nat) → Table × Array (Nat × Nat)
  | [], t, arr => (t, arr)
  | rs :: rest, t, arr =>
    let r₁ := t.internRole rs.1
    let r₂ := r₁.2.internRole rs.2
    addRules rest r₂.2 (arr.push (r₁.1, r₂.1))

theorem addRules_spec : ∀ (rss : List (Sabrina.ALC.OrientedRole × Sabrina.ALC.OrientedRole))
    (t : Table) (arr : Array (Nat × Nat)), t.WF →
    let res := addRules rss t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    (∀ e ∈ res.2.toList, e ∈ arr.toList ∨ ∃ rs ∈ rss,
      res.1.roles[e.1]? = some rs.1 ∧ res.1.roles[e.2]? = some rs.2) ∧
    (∀ e ∈ arr.toList, e ∈ res.2.toList) ∧
    (∀ rs ∈ rss, ∃ e ∈ res.2.toList,
      res.1.roles[e.1]? = some rs.1 ∧ res.1.roles[e.2]? = some rs.2) := by
  intro rss
  induction rss with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, fun e he => .inl he, fun _ h => h, fun _ h => by simp at h⟩
  | cons rs rest ih =>
    intro t arr hwf
    have h₁ := Table.internRole_spec hwf rs.1
    have h₂ := Table.internRole_spec h₁.1 rs.2
    obtain ⟨hx, hw, hs, hp, hc⟩ := ih ((t.internRole rs.1).2.internRole rs.2).2
      (arr.push ((t.internRole rs.1).1, ((t.internRole rs.1).2.internRole rs.2).1)) h₂.1
    simp only [addRules]
    refine ⟨(h₁.2.1.trans h₂.2.1).trans hx, hw, fun e he => ?_, fun e he => hp e (by simp [he]), fun rs' hrs' => ?_⟩
    · rcases hs e he with hin | ⟨rs', hrs', h⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | rfl
        · exact .inl hin
        · exact .inr ⟨rs, by simp, hx.role (h₂.2.1.role h₁.2.2), hx.role h₂.2.2⟩
      · exact .inr ⟨rs', by simp [hrs'], h⟩
    · rcases List.mem_cons.mp hrs' with rfl | hr
      · exact ⟨((t.internRole rs'.1).1, ((t.internRole rs'.1).2.internRole rs'.2).1), hp _ (by simp),
          hx.role (h₂.2.1.role h₁.2.2), hx.role h₂.2.2⟩
      · exact hc rs' hr

/-- Intern the converse of every listed role, so every role id has an inverse id. -/
def addInverses : List Sabrina.ALC.OrientedRole → Table → Table
  | [], t => t
  | r :: rest, t => addInverses rest (t.internRole (r.1, !r.2)).2

theorem addInverses_spec : ∀ (rs : List Sabrina.ALC.OrientedRole) (t : Table), t.WF →
    Table.Extends t (addInverses rs t) ∧ (addInverses rs t).WF := by
  intro rs
  induction rs with
  | nil => intro t hwf; exact ⟨Table.Extends.refl t, hwf⟩
  | cons r rest ih =>
    intro t hwf
    have h₁ := Table.internRole_spec hwf (r.1, !r.2)
    obtain ⟨hx, hw⟩ := ih _ h₁.1
    exact ⟨h₁.2.1.trans hx, hw⟩

private def addConcepts : List Concept → Table → Table
  | [], t => t
  | c :: cs, t => addConcepts cs (t.intern c).2

private theorem addConcepts_wf (cs : List Concept) (t : Table) (wf : t.WF) :
    (addConcepts cs t).WF := by
  induction cs generalizing t with
  | nil => exact wf
  | cons c cs ih => exact ih _ (Table.intern_spec wf c).1

/-- Intern the TBox and role inclusions of `p`, and the converse of every role.
    Seed concepts add table entries without adding inclusions. -/
def build (p : Problem) (seeds : List Concept := []) : CoreTBox p :=
  let reflexive := p.chars.reflexive.map fun r => Concept.self (r, false) true
  let start := addConcepts (seeds ++ reflexive) {}
  let a := addTBox p.tbox start #[]
  have ha := addTBox_spec p.tbox start #[] (addConcepts_wf (seeds ++ reflexive) {} Table.empty_wf)
  let b := addRules p.rules a.1 #[]
  have hb := addRules_spec p.rules a.1 #[] ha.2.1
  let specialRoles := (b.1.concepts.toList.filterMap fun
      | .self r _ => some r
      | _ => none) ++
    (p.chains.flatMap fun chain => (chain.head, false) :: chain.body) ++
    (p.chars.irreflexive ++ p.chars.asymmetric).map (·, false) ++
    (p.chars.disjoint.flatMap fun (r, s) => [r, s])
  let roles := b.1.roles.toList ++ specialRoles ++ specialRoles.map (fun r => (r.1, !r.2))
  let t := addInverses roles b.1
  have hi := addInverses_spec roles b.1 hb.2.1
  { table := t, tbox := a.2, rules := b.2, wf := hi.2
    tboxSound := fun e he => by
      rcases ha.2.2.1 e he with h | ⟨q, hq, h1, h2⟩
      · simp at h
      · exact ⟨q, hq, hi.1.concept (hb.1.concept h1), hi.1.concept (hb.1.concept h2)⟩
    tboxComplete := fun q hq => by
      obtain ⟨e, he, h1, h2⟩ := ha.2.2.2.2 q hq
      exact ⟨e, he, hi.1.concept (hb.1.concept h1), hi.1.concept (hb.1.concept h2)⟩
    rulesSound := fun e he => by
      rcases hb.2.2.1 e he with h | ⟨rs, hrs, h1, h2⟩
      · simp at h
      · exact ⟨rs, hrs, hi.1.role h1, hi.1.role h2⟩
    rulesComplete := fun rs hrs => by
      obtain ⟨e, he, h1, h2⟩ := hb.2.2.2.2 rs hrs
      exact ⟨e, he, hi.1.role h1, hi.1.role h2⟩ }

variable {p : Problem}

/-- The concept with id `i` (`⊤` outside the table). -/
def concept (c : CoreTBox p) (i : Nat) : Concept := c.table.concepts.getD i .top

/-- The TBox as id pairs holds in an interpretation exactly when `p`'s TBox does. -/
theorem tbox_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.tbox.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) ↔
      (∀ q ∈ p.tbox, ∀ x, holds i x q.sub → holds i x q.sup) := by
  have hget : ∀ {j : Nat} {d : Concept}, c.table.concepts[j]? = some d → c.concept j = d := by
    intro j d h
    simp [concept, Array.getD_eq_getD_getElem?, h]
  constructor
  · intro h q hq x hx
    obtain ⟨e, he, h1, h2⟩ := c.tboxComplete q hq
    have := h e he x (by rw [hget h1]; exact hx)
    rwa [hget h2] at this
  · intro h e he x hx
    obtain ⟨q, hq, h1, h2⟩ := c.tboxSound e he
    rw [hget h1] at hx
    rw [hget h2]
    exact h q hq x hx

/-- The role inclusions as id pairs hold exactly when `p`'s do. -/
theorem rules_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.rules.toList, ∀ x y,
      holdsOriented i (c.table.roles.getD e.1 ("", false)) x y →
      holdsOriented i (c.table.roles.getD e.2 ("", false)) x y) ↔
      (∀ rs ∈ p.rules, ∀ x y, holdsOriented i rs.1 x y → holdsOriented i rs.2 x y) := by
  have hget : ∀ {j : Nat} {r : Sabrina.ALC.OrientedRole}, c.table.roles[j]? = some r →
      c.table.roles.getD j ("", false) = r := by
    intro j r h
    simp [Array.getD_eq_getD_getElem?, h]
  constructor
  · intro h rs hrs x y hxy
    obtain ⟨e, he, h1, h2⟩ := c.rulesComplete rs hrs
    have := h e he x y (by rw [hget h1]; exact hxy)
    rwa [hget h2] at this
  · intro h e he x y hxy
    obtain ⟨rs, hrs, h1, h2⟩ := c.rulesSound e he
    rw [hget h1] at hxy
    rw [hget h2]
    exact h rs hrs x y hxy

/-! ### Per-id metadata for the saturation rules -/

/-- Lookups the saturation rules need, derived once from the table and the id pairs. Each
    entry is a plain function of `CoreTBox` data; a rule that relies on one is justified by
    the corresponding id pairs (`tbox_iff`, `rules_iff`). -/
structure Index where
  /-- For each concept id, the right-hand ids of inclusions with that left-hand side. -/
  told : Array (Array Nat)
  /-- For each atomic conjunct id, `(other conjunct ids, right-hand id)` of inclusions whose
      left-hand side is a conjunction containing it (binary and n-ary absorption). -/
  conjTriggers : Array (Array (Array Nat × Nat))
  /-- The flattened conjunct ids of each concept id (itself when it is not a conjunction). -/
  conjuncts : Array (Array Nat)
  /-- For each role id, the id of its converse. -/
  inverse : Array Nat
  /-- For each role id, its reflexive-transitive super-role ids (closed under converse). -/
  superRoles : Array (Array Nat)

/-- Flattened conjunct ids of `i` (bounded by the table, since children come first). -/
def conjunctIds (t : Table) : Nat → Nat → Array Nat
  | 0, i => #[i]
  | fuel + 1, i =>
    match t.nodes[i]? with
    | some (.conj l r) => conjunctIds t fuel l ++ conjunctIds t fuel r
    | _ => #[i]

def index (c : CoreTBox p) : Index := Id.run do
  let t := c.table
  let n := t.concepts.size
  let conjuncts := (Array.range n).map fun i => conjunctIds t n i
  let mut told : Array (Array Nat) := Array.replicate n #[]
  let mut trig : Array (Array (Array Nat × Nat)) := Array.replicate n #[]
  for (sub, sup) in c.tbox do
    let cs := conjuncts.getD sub #[sub]
    if cs.size ≤ 1 then
      told := told.modify sub (·.push sup)
    else
      for k in cs do
        trig := trig.modify k (·.push (cs.filter (· != k), sup))
  let nr := t.roles.size
  let inverse := (Array.range nr).map fun ρ =>
    match t.roles[ρ]? with
    | some r => (t.roleIds.getD (r.1, !r.2) ρ)
    | none => ρ
  -- Direct super-roles, both orientations, then reflexive-transitive closure.
  let mut up : Array (Array Nat) := (Array.range nr).map fun ρ => #[ρ]
  for (a, b) in c.rules do
    up := up.modify a (·.push b)
    up := up.modify (inverse.getD a a) (·.push (inverse.getD b b))
  let mut sup : Array (Array Nat) := #[]
  for ρ in [0:nr] do
    let mut seen : Std.HashSet Nat := {}
    let mut stack : List Nat := [ρ]
    while !stack.isEmpty do
      let x := stack.head!
      stack := stack.tail!
      if seen.contains x then continue
      seen := seen.insert x
      for y in up.getD x #[] do stack := y :: stack
    sup := sup.push seen.toArray
  return { told, conjTriggers := trig, conjuncts, inverse, superRoles := sup }

end CoreTBox

end Sabrina.OWL2.Interned
