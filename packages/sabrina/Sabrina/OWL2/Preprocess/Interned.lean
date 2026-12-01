import Sabrina.OWL2.Tableau.SROIQD.Semantics
import Sabrina.OWL2.Tableau.SROIQD.ConceptHash
import Std.Data.HashSet.Lemmas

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

/-- Verified role lookup: a hash-map hit counts only when the stored role is the one asked for. -/
def lookupRole (t : Table) (r : Sabrina.ALC.OrientedRole) : Option Nat :=
  match t.roleIds[r]? with
  | some j => if t.roles[j]? == some r then some j else none
  | none => none

theorem lookupRole_spec {t : Table} {r : Sabrina.ALC.OrientedRole} {j : Nat}
    (h : t.lookupRole r = some j) : t.roles[j]? = some r := by
  unfold lookupRole at h
  split at h
  · split at h
    · rename_i hc; cases h; exact beq_iff_eq.mp hc
    · cases h
  · cases h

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

theorem internRole_mem_roles {t : Table} (r : Sabrina.ALC.OrientedRole) :
    ∀ s ∈ (t.internRole r).2.roles.toList, s ∈ t.roles.toList ∨ s = r := by
  unfold internRole
  cases hj : t.roleIds[r]? with
  | none => intro s hs; simpa [Array.toList_push] using hs
  | some j =>
    simp only
    split
    · intro s hs; exact .inl hs
    · intro s hs; simpa [Array.toList_push] using hs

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

theorem pushNode_extends {t : Table} (_hwf : t.WF) (c : Concept) (n : Node) :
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

/-! ### The interned core of a problem -/

/-- An interned role chain: body role ids and head role id. -/
structure InternedChain where
  body : Array Nat
  head : Nat
  deriving Inhabited, BEq, DecidableEq

/-- The TBox, RBox (role inclusions, chains, characteristics), and ABox assertions of `p`
    as integer ids over one table, proven to describe `p` exactly. -/
structure CoreTBox (p : Problem) where
  table : Table
  tbox : Array (Nat × Nat)
  rules : Array (Nat × Nat)
  chains : Array InternedChain
  reflexive : Array Nat
  irreflexive : Array Nat
  asymmetric : Array Nat
  disjoint : Array (Nat × Nat)
  classAssertions : Array (Nat × Nat)
  objAssertions : Array (Nat × Nat × Nat)
  negObjAssertions : Array (Nat × Nat × Nat)
  sameInds : Array (Nat × Nat)
  diffInds : Array (Nat × Nat)
  dataAssertions : Array (Nat × Nat)
  negDataAssertions : Array (Nat × Nat)
  wf : table.WF
  tboxSound : ∀ e ∈ tbox.toList, ∃ q ∈ p.tbox,
    table.concepts[e.1]? = some q.sub ∧ table.concepts[e.2]? = some q.sup
  tboxComplete : ∀ q ∈ p.tbox, ∃ e ∈ tbox.toList,
    table.concepts[e.1]? = some q.sub ∧ table.concepts[e.2]? = some q.sup
  rulesSound : ∀ e ∈ rules.toList, ∃ rs ∈ p.rules,
    table.roles[e.1]? = some rs.1 ∧ table.roles[e.2]? = some rs.2
  rulesComplete : ∀ rs ∈ p.rules, ∃ e ∈ rules.toList,
    table.roles[e.1]? = some rs.1 ∧ table.roles[e.2]? = some rs.2
  chainsSound : ∀ ch ∈ chains.toList, ∃ orig ∈ p.chains,
    ch.body.toList.map (fun r => table.roles[r]?) = orig.body.map some ∧
    table.roles[ch.head]? = some (orig.head, false)
  chainsComplete : ∀ orig ∈ p.chains, ∃ ch ∈ chains.toList,
    ch.body.toList.map (fun r => table.roles[r]?) = orig.body.map some ∧
    table.roles[ch.head]? = some (orig.head, false)
  reflexiveSound : ∀ r ∈ reflexive.toList, ∃ rn ∈ p.chars.reflexive,
    table.roles[r]? = some (rn, false)
  reflexiveComplete : ∀ rn ∈ p.chars.reflexive, ∃ r ∈ reflexive.toList,
    table.roles[r]? = some (rn, false)
  irreflexiveSound : ∀ r ∈ irreflexive.toList, ∃ rn ∈ p.chars.irreflexive,
    table.roles[r]? = some (rn, false)
  irreflexiveComplete : ∀ rn ∈ p.chars.irreflexive, ∃ r ∈ irreflexive.toList,
    table.roles[r]? = some (rn, false)
  asymmetricSound : ∀ r ∈ asymmetric.toList, ∃ rn ∈ p.chars.asymmetric,
    table.roles[r]? = some (rn, false)
  asymmetricComplete : ∀ rn ∈ p.chars.asymmetric, ∃ r ∈ asymmetric.toList,
    table.roles[r]? = some (rn, false)
  disjointSound : ∀ e ∈ disjoint.toList, ∃ rs ∈ p.chars.disjoint,
    table.roles[e.1]? = some rs.1 ∧ table.roles[e.2]? = some rs.2
  disjointComplete : ∀ rs ∈ p.chars.disjoint, ∃ e ∈ disjoint.toList,
    table.roles[e.1]? = some rs.1 ∧ table.roles[e.2]? = some rs.2
  classAssertionsSound : ∀ e ∈ classAssertions.toList, ∃ ac ∈ p.classAssertions,
    table.concepts[e.1]? = some (.nom ac.1 true) ∧ table.concepts[e.2]? = some ac.2
  classAssertionsComplete : ∀ ac ∈ p.classAssertions, ∃ e ∈ classAssertions.toList,
    table.concepts[e.1]? = some (.nom ac.1 true) ∧ table.concepts[e.2]? = some ac.2
  objAssertionsSound : ∀ e ∈ objAssertions.toList, ∃ rab ∈ p.objAssertions,
    table.roles[e.1]? = some (rab.1, false) ∧
    table.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
    table.concepts[e.2.2]? = some (.nom rab.2.2 true)
  objAssertionsComplete : ∀ rab ∈ p.objAssertions, ∃ e ∈ objAssertions.toList,
    table.roles[e.1]? = some (rab.1, false) ∧
    table.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
    table.concepts[e.2.2]? = some (.nom rab.2.2 true)
  negObjAssertionsSound : ∀ e ∈ negObjAssertions.toList, ∃ rab ∈ p.negObjAssertions,
    table.roles[e.1]? = some (rab.1, false) ∧
    table.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
    table.concepts[e.2.2]? = some (.nom rab.2.2 true)
  negObjAssertionsComplete : ∀ rab ∈ p.negObjAssertions, ∃ e ∈ negObjAssertions.toList,
    table.roles[e.1]? = some (rab.1, false) ∧
    table.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
    table.concepts[e.2.2]? = some (.nom rab.2.2 true)
  sameIndsSound : ∀ e ∈ sameInds.toList, ∃ ab ∈ p.sameInds,
    table.concepts[e.1]? = some (.nom ab.1 true) ∧ table.concepts[e.2]? = some (.nom ab.2 true)
  sameIndsComplete : ∀ ab ∈ p.sameInds, ∃ e ∈ sameInds.toList,
    table.concepts[e.1]? = some (.nom ab.1 true) ∧ table.concepts[e.2]? = some (.nom ab.2 true)
  diffIndsSound : ∀ e ∈ diffInds.toList, ∃ ab ∈ p.diffInds,
    table.concepts[e.1]? = some (.nom ab.1 true) ∧ table.concepts[e.2]? = some (.nom ab.2 true)
  diffIndsComplete : ∀ ab ∈ p.diffInds, ∃ e ∈ diffInds.toList,
    table.concepts[e.1]? = some (.nom ab.1 true) ∧ table.concepts[e.2]? = some (.nom ab.2 true)
  dataAssertionsSound : ∀ e ∈ dataAssertions.toList, ∃ ral ∈ p.dataAssertions,
    table.concepts[e.1]? = some (.nom ral.2.1 true) ∧
    table.concepts[e.2]? = some (.dataValue ral.1 ral.2.2 true)
  dataAssertionsComplete : ∀ ral ∈ p.dataAssertions, ∃ e ∈ dataAssertions.toList,
    table.concepts[e.1]? = some (.nom ral.2.1 true) ∧
    table.concepts[e.2]? = some (.dataValue ral.1 ral.2.2 true)
  negDataAssertionsSound : ∀ e ∈ negDataAssertions.toList, ∃ ral ∈ p.negDataAssertions,
    table.concepts[e.1]? = some (.nom ral.2.1 true) ∧
    table.concepts[e.2]? = some (.dataValue ral.1 ral.2.2 false)
  negDataAssertionsComplete : ∀ ral ∈ p.negDataAssertions, ∃ e ∈ negDataAssertions.toList,
    table.concepts[e.1]? = some (.nom ral.2.1 true) ∧
    table.concepts[e.2]? = some (.dataValue ral.1 ral.2.2 false)
  inversesClosed : ∀ r ∈ table.roles.toList, (r.1, !r.2) ∈ table.roles.toList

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

private theorem mem_roles_of_getElem? {t : Table} {i : Nat} {r : Sabrina.ALC.OrientedRole}
    (h : t.roles[i]? = some r) : r ∈ t.roles.toList := by
  have hi : i < t.roles.size := Table.lt_of_getElem? h
  have heq : t.roles[i] = r := by
    have := Array.getElem?_eq_getElem hi
    rw [this] at h
    exact Option.some.inj h
  rw [← heq]
  exact Array.getElem_mem_toList hi

private theorem mem_roles_mono {t t' : Table} (h : Table.Extends t t')
    {r : Sabrina.ALC.OrientedRole} (hr : r ∈ t.roles.toList) : r ∈ t'.roles.toList := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr)
  have h1 : t.roles[i]? = some t.roles[i] := Array.getElem?_eq_getElem hi
  exact mem_roles_of_getElem? (h.role h1)

theorem addInverses_spec : ∀ (rs : List Sabrina.ALC.OrientedRole) (t : Table), t.WF →
    Table.Extends t (addInverses rs t) ∧ (addInverses rs t).WF ∧
    (∀ r ∈ rs, (r.1, !r.2) ∈ (addInverses rs t).roles.toList) ∧
    (∀ s ∈ (addInverses rs t).roles.toList, s ∈ t.roles.toList ∨ ∃ r ∈ rs, s = (r.1, !r.2)) := by
  intro rs
  induction rs with
  | nil =>
    intro t hwf
    exact ⟨Table.Extends.refl t, hwf, fun _ h => by simp at h, fun _ h => .inl h⟩
  | cons r rest ih =>
    intro t hwf
    have h₁ := Table.internRole_spec hwf (r.1, !r.2)
    obtain ⟨hx, hw, hmem, hsub⟩ := ih _ h₁.1
    refine ⟨h₁.2.1.trans hx, hw, ?_, ?_⟩
    · intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hrest
      · exact mem_roles_mono hx (mem_roles_of_getElem? h₁.2.2)
      · exact hmem x hrest
    · intro s hs
      rcases hsub s hs with hs1 | ⟨x, hx', rfl⟩
      · rcases Table.internRole_mem_roles (r.1, !r.2) s hs1 with hst | rfl
        · exact .inl hst
        · exact .inr ⟨r, by simp, rfl⟩
      · exact .inr ⟨x, by simp [hx'], rfl⟩

private def addConcepts : List Concept → Table → Table
  | [], t => t
  | c :: cs, t => addConcepts cs (t.intern c).2

private theorem addConcepts_wf (cs : List Concept) (t : Table) (wf : t.WF) :
    (addConcepts cs t).WF := by
  induction cs generalizing t with
  | nil => exact wf
  | cons c cs ih => exact ih _ (Table.intern_spec wf c).1

/-- Intern a list of oriented roles into an array of role ids. -/
def addRoleList : List Sabrina.ALC.OrientedRole → Table → Array Nat → Table × Array Nat
  | [], t, arr => (t, arr)
  | r :: rest, t, arr =>
    let r₁ := t.internRole r
    addRoleList rest r₁.2 (arr.push r₁.1)

theorem addRoleList_spec : ∀ (rs : List Sabrina.ALC.OrientedRole) (t : Table) (arr : Array Nat),
    t.WF →
    let res := addRoleList rs t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    res.2.toList.map (fun id => res.1.roles[id]?) =
      arr.toList.map (fun id => res.1.roles[id]?) ++ rs.map some := by
  intro rs
  induction rs with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, by simp [addRoleList]⟩
  | cons r rest ih =>
    intro t arr hwf
    have h₁ := Table.internRole_spec hwf r
    obtain ⟨hx, hw, hmap⟩ := ih (t.internRole r).2 (arr.push (t.internRole r).1) h₁.1
    refine ⟨h₁.2.1.trans hx, hw, ?_⟩
    simp only [addRoleList]
    rw [hmap]
    simp [hx.role h₁.2.2]

/-- Intern a list of role chains. -/
def addChains : List Sabrina.RoleChains.Chain → Table → Array InternedChain →
    Table × Array InternedChain
  | [], t, arr => (t, arr)
  | ch :: rest, t, arr =>
    let b := addRoleList ch.body t #[]
    let h := b.1.internRole (ch.head, false)
    addChains rest h.2 (arr.push ⟨b.2, h.1⟩)

theorem addChains_spec : ∀ (cs : List Sabrina.RoleChains.Chain) (t : Table) (arr : Array InternedChain),
    t.WF →
    let res := addChains cs t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    (∀ e ∈ res.2.toList, e ∈ arr.toList ∨ ∃ orig ∈ cs,
      e.body.toList.map (fun r => res.1.roles[r]?) = orig.body.map some ∧
      res.1.roles[e.head]? = some (orig.head, false)) ∧
    (∀ e ∈ arr.toList, e ∈ res.2.toList) ∧
    (∀ orig ∈ cs, ∃ e ∈ res.2.toList,
      e.body.toList.map (fun r => res.1.roles[r]?) = orig.body.map some ∧
      res.1.roles[e.head]? = some (orig.head, false)) := by
  intro cs
  induction cs with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, fun e he => .inl he, fun _ h => h, fun _ h => by simp at h⟩
  | cons ch rest ih =>
    intro t arr hwf
    have hb := addRoleList_spec ch.body t #[] hwf
    have hh := Table.internRole_spec hb.2.1 (ch.head, false)
    let b := addRoleList ch.body t #[]
    let h := b.1.internRole (ch.head, false)
    obtain ⟨hx, hw, hs, hp, hc⟩ := ih h.2 (arr.push ⟨b.2, h.1⟩) hh.1
    have hbodyExt : b.2.toList.map (fun r => (addChains rest h.2 (arr.push ⟨b.2, h.1⟩)).1.roles[r]?) =
        ch.body.map some := by
      have h0 : b.2.toList.map (fun r => b.1.roles[r]?) = ch.body.map some := by
        simpa [b] using hb.2.2
      rw [← h0]
      apply List.map_congr_left
      intro r hr
      have : b.1.roles[r]? ∈ ch.body.map some := by
        rw [← h0]; exact List.mem_map_of_mem hr
      obtain ⟨ori, _, hori⟩ := List.mem_map.mp this
      exact ((hh.2.1.trans hx).role hori.symm).trans hori
    have hheadExt : (addChains rest h.2 (arr.push ⟨b.2, h.1⟩)).1.roles[h.1]? = some (ch.head, false) :=
      hx.role hh.2.2
    simp only [addChains]
    refine ⟨(hb.1.trans hh.2.1).trans hx, hw, fun e he => ?_, fun e he => hp e (by simp [he]), fun orig horig => ?_⟩
    · rcases hs e he with hin | ⟨orig, horig, h1, h2⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | rfl
        · exact .inl hin
        · exact .inr ⟨ch, by simp, hbodyExt, hheadExt⟩
      · exact .inr ⟨orig, by simp [horig], h1, h2⟩
    · rcases List.mem_cons.mp horig with rfl | hr
      · exact ⟨⟨b.2, h.1⟩, hp _ (by simp), hbodyExt, hheadExt⟩
      · exact hc orig hr

/-- Intern a list of named roles as positive oriented role ids. -/
def addNamedRoles : List IRI → Table → Array Nat → Table × Array Nat
  | [], t, arr => (t, arr)
  | r :: rest, t, arr =>
    let r₁ := t.internRole (r, false)
    addNamedRoles rest r₁.2 (arr.push r₁.1)

theorem addNamedRoles_spec : ∀ (rs : List IRI) (t : Table) (arr : Array Nat), t.WF →
    let res := addNamedRoles rs t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    (∀ e ∈ res.2.toList, e ∈ arr.toList ∨ ∃ rn ∈ rs, res.1.roles[e]? = some (rn, false)) ∧
    (∀ e ∈ arr.toList, e ∈ res.2.toList) ∧
    (∀ rn ∈ rs, ∃ e ∈ res.2.toList, res.1.roles[e]? = some (rn, false)) := by
  intro rs
  induction rs with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, fun e he => .inl he, fun _ h => h, fun _ h => by simp at h⟩
  | cons rn rest ih =>
    intro t arr hwf
    have h₁ := Table.internRole_spec hwf (rn, false)
    obtain ⟨hx, hw, hs, hp, hc⟩ := ih (t.internRole (rn, false)).2 (arr.push (t.internRole (rn, false)).1) h₁.1
    simp only [addNamedRoles]
    refine ⟨h₁.2.1.trans hx, hw, fun e he => ?_, fun e he => hp e (by simp [he]), fun rn' hrn' => ?_⟩
    · rcases hs e he with hin | ⟨rn', hrn', h⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | rfl
        · exact .inl hin
        · exact .inr ⟨rn, by simp, hx.role h₁.2.2⟩
      · exact .inr ⟨rn', by simp [hrn'], h⟩
    · rcases List.mem_cons.mp hrn' with rfl | hr
      · exact ⟨(t.internRole (rn', false)).1, hp _ (by simp), hx.role h₁.2.2⟩
      · exact hc rn' hr

/-- Intern a list of concept pairs. -/
def addConceptPairs : List (Concept × Concept) → Table → Array (Nat × Nat) →
    Table × Array (Nat × Nat)
  | [], t, arr => (t, arr)
  | (c₁, c₂) :: rest, t, arr =>
    let r₁ := t.intern c₁
    let r₂ := r₁.2.intern c₂
    addConceptPairs rest r₂.2 (arr.push (r₁.1, r₂.1))

theorem addConceptPairs_spec : ∀ (ps : List (Concept × Concept)) (t : Table) (arr : Array (Nat × Nat)),
    t.WF →
    let res := addConceptPairs ps t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    (∀ e ∈ res.2.toList, e ∈ arr.toList ∨ ∃ p ∈ ps,
      res.1.concepts[e.1]? = some p.1 ∧ res.1.concepts[e.2]? = some p.2) ∧
    (∀ e ∈ arr.toList, e ∈ res.2.toList) ∧
    (∀ p ∈ ps, ∃ e ∈ res.2.toList,
      res.1.concepts[e.1]? = some p.1 ∧ res.1.concepts[e.2]? = some p.2) := by
  intro ps
  induction ps with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, fun e he => .inl he, fun _ h => h, fun _ h => by simp at h⟩
  | cons pr rest ih =>
    intro t arr hwf
    rcases pr with ⟨c₁, c₂⟩
    have h₁ := Table.intern_spec hwf c₁
    have h₂ := Table.intern_spec h₁.1 c₂
    obtain ⟨hx, hw, hs, hp, hc⟩ := ih ((t.intern c₁).2.intern c₂).2
      (arr.push ((t.intern c₁).1, ((t.intern c₁).2.intern c₂).1)) h₂.1
    simp only [addConceptPairs]
    refine ⟨(h₁.2.1.trans h₂.2.1).trans hx, hw, fun e he => ?_, fun e he => hp e (by simp [he]), fun p hp' => ?_⟩
    · rcases hs e he with hin | ⟨p, hp', h⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | rfl
        · exact .inl hin
        · exact .inr ⟨(c₁, c₂), by simp, hx.concept (h₂.2.1.concept h₁.2.2), hx.concept h₂.2.2⟩
      · exact .inr ⟨p, by simp [hp'], h⟩
    · rcases List.mem_cons.mp hp' with rfl | hr
      · exact ⟨((t.intern c₁).1, ((t.intern c₁).2.intern c₂).1), hp _ (by simp),
          hx.concept (h₂.2.1.concept h₁.2.2), hx.concept h₂.2.2⟩
      · exact hc p hr

/-- Intern object property assertions `(r, a, b)` as `(roleId (r, false), nomId a, nomId b)`. -/
def addObjAssertions : List (IRI × Individual × Individual) → Table → Array (Nat × Nat × Nat) →
    Table × Array (Nat × Nat × Nat)
  | [], t, arr => (t, arr)
  | (r, a, b) :: rest, t, arr =>
    let rr := t.internRole (r, false)
    let ra := rr.2.intern (.nom a true)
    let rb := ra.2.intern (.nom b true)
    addObjAssertions rest rb.2 (arr.push (rr.1, ra.1, rb.1))

theorem addObjAssertions_spec : ∀ (xs : List (IRI × Individual × Individual)) (t : Table)
    (arr : Array (Nat × Nat × Nat)), t.WF →
    let res := addObjAssertions xs t arr
    Table.Extends t res.1 ∧ res.1.WF ∧
    (∀ e ∈ res.2.toList, e ∈ arr.toList ∨ ∃ rab ∈ xs,
      res.1.roles[e.1]? = some (rab.1, false) ∧
      res.1.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
      res.1.concepts[e.2.2]? = some (.nom rab.2.2 true)) ∧
    (∀ e ∈ arr.toList, e ∈ res.2.toList) ∧
    (∀ rab ∈ xs, ∃ e ∈ res.2.toList,
      res.1.roles[e.1]? = some (rab.1, false) ∧
      res.1.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
      res.1.concepts[e.2.2]? = some (.nom rab.2.2 true)) := by
  intro xs
  induction xs with
  | nil =>
    intro t arr hwf
    exact ⟨Table.Extends.refl t, hwf, fun e he => .inl he, fun _ h => h, fun _ h => by simp at h⟩
  | cons x rest ih =>
    intro t arr hwf
    rcases x with ⟨r, a, b⟩
    have hr := Table.internRole_spec hwf (r, false)
    have ha := Table.intern_spec hr.1 (.nom a true)
    have hb := Table.intern_spec ha.1 (.nom b true)
    let rr := t.internRole (r, false)
    let ra := rr.2.intern (.nom a true)
    let rb := ra.2.intern (.nom b true)
    obtain ⟨hx, hw, hs, hp, hc⟩ := ih rb.2 (arr.push (rr.1, ra.1, rb.1)) hb.1
    simp only [addObjAssertions]
    refine ⟨((hr.2.1.trans ha.2.1).trans hb.2.1).trans hx, hw, fun e he => ?_,
      fun e he => hp e (by simp [he]), fun rab hrab => ?_⟩
    · rcases hs e he with hin | ⟨rab, hrab, h⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hin
        rcases hin with hin | rfl
        · exact .inl hin
        · exact .inr ⟨(r, a, b), by simp,
            hx.role (hb.2.1.role (ha.2.1.role hr.2.2)),
            hx.concept (hb.2.1.concept ha.2.2),
            hx.concept hb.2.2⟩
      · exact .inr ⟨rab, by simp [hrab], h⟩
    · rcases List.mem_cons.mp hrab with rfl | hrest
      · exact ⟨(rr.1, ra.1, rb.1), hp _ (by simp),
          hx.role (hb.2.1.role (ha.2.1.role hr.2.2)),
          hx.concept (hb.2.1.concept ha.2.2),
          hx.concept hb.2.2⟩
      · exact hc rab hrest

private theorem map_roles_ext {t t' : Table} (h : Table.Extends t t') {ids : List Nat}
    {rs : List Sabrina.ALC.OrientedRole}
    (hm : ids.map (fun r => t.roles[r]?) = rs.map some) :
    ids.map (fun r => t'.roles[r]?) = rs.map some := by
  rw [← hm]
  apply List.map_congr_left
  intro r hr
  have : t.roles[r]? ∈ rs.map some := by rw [← hm]; exact List.mem_map_of_mem hr
  obtain ⟨ori, _, hori⟩ := List.mem_map.mp this
  exact (h.role hori.symm).trans hori

attribute [local irreducible] addTBox addRules addChains addNamedRoles addConceptPairs
  addObjAssertions addInverses addConcepts

/-- Bind a table-building step via a function parameter so nested stages stay O(1) during
    typechecking instead of zeta-expanding. -/
private def withStage {α β : Type} {t₀ : Table} (P : Table → α → Prop)
    (res : Table × α) (h : Table.Extends t₀ res.1 ∧ res.1.WF ∧ P res.1 res.2)
    (k : (t : Table) → (d : α) → Table.Extends t₀ t → t.WF → P t d → β) : β :=
  k res.1 res.2 h.1 h.2.1 h.2.2

private def TBoxOk (qs : List Inclusion) (t : Table) (d : Array (Nat × Nat)) : Prop :=
  (∀ e ∈ d.toList, e ∈ (#[] : Array (Nat × Nat)).toList ∨ ∃ q ∈ qs,
    t.concepts[e.1]? = some q.sub ∧ t.concepts[e.2]? = some q.sup) ∧
  (∀ e ∈ (#[] : Array (Nat × Nat)).toList, e ∈ d.toList) ∧
  (∀ q ∈ qs, ∃ e ∈ d.toList, t.concepts[e.1]? = some q.sub ∧ t.concepts[e.2]? = some q.sup)

private def RulesOk (rss : List (Sabrina.ALC.OrientedRole × Sabrina.ALC.OrientedRole))
    (t : Table) (d : Array (Nat × Nat)) : Prop :=
  (∀ e ∈ d.toList, e ∈ (#[] : Array (Nat × Nat)).toList ∨ ∃ rs ∈ rss,
    t.roles[e.1]? = some rs.1 ∧ t.roles[e.2]? = some rs.2) ∧
  (∀ e ∈ (#[] : Array (Nat × Nat)).toList, e ∈ d.toList) ∧
  (∀ rs ∈ rss, ∃ e ∈ d.toList, t.roles[e.1]? = some rs.1 ∧ t.roles[e.2]? = some rs.2)

private def ChainsOk (cs : List Sabrina.RoleChains.Chain) (t : Table) (d : Array InternedChain) : Prop :=
  (∀ e ∈ d.toList, e ∈ (#[] : Array InternedChain).toList ∨ ∃ orig ∈ cs,
    e.body.toList.map (fun r => t.roles[r]?) = orig.body.map some ∧
    t.roles[e.head]? = some (orig.head, false)) ∧
  (∀ e ∈ (#[] : Array InternedChain).toList, e ∈ d.toList) ∧
  (∀ orig ∈ cs, ∃ e ∈ d.toList,
    e.body.toList.map (fun r => t.roles[r]?) = orig.body.map some ∧
    t.roles[e.head]? = some (orig.head, false))

private def NamedRolesOk (rs : List IRI) (t : Table) (d : Array Nat) : Prop :=
  (∀ e ∈ d.toList, e ∈ (#[] : Array Nat).toList ∨ ∃ rn ∈ rs, t.roles[e]? = some (rn, false)) ∧
  (∀ e ∈ (#[] : Array Nat).toList, e ∈ d.toList) ∧
  (∀ rn ∈ rs, ∃ e ∈ d.toList, t.roles[e]? = some (rn, false))

private def PairsOk (ps : List (Concept × Concept)) (t : Table) (d : Array (Nat × Nat)) : Prop :=
  (∀ e ∈ d.toList, e ∈ (#[] : Array (Nat × Nat)).toList ∨ ∃ p ∈ ps,
    t.concepts[e.1]? = some p.1 ∧ t.concepts[e.2]? = some p.2) ∧
  (∀ e ∈ (#[] : Array (Nat × Nat)).toList, e ∈ d.toList) ∧
  (∀ p ∈ ps, ∃ e ∈ d.toList, t.concepts[e.1]? = some p.1 ∧ t.concepts[e.2]? = some p.2)

private def ObjOk (xs : List (IRI × Individual × Individual)) (t : Table)
    (d : Array (Nat × Nat × Nat)) : Prop :=
  (∀ e ∈ d.toList, e ∈ (#[] : Array (Nat × Nat × Nat)).toList ∨ ∃ rab ∈ xs,
    t.roles[e.1]? = some (rab.1, false) ∧
    t.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
    t.concepts[e.2.2]? = some (.nom rab.2.2 true)) ∧
  (∀ e ∈ (#[] : Array (Nat × Nat × Nat)).toList, e ∈ d.toList) ∧
  (∀ rab ∈ xs, ∃ e ∈ d.toList,
    t.roles[e.1]? = some (rab.1, false) ∧
    t.concepts[e.2.1]? = some (.nom rab.2.1 true) ∧
    t.concepts[e.2.2]? = some (.nom rab.2.2 true))

/-- Intern the TBox, role inclusions, chains, role characteristics, ABox assertions, and
    the converse of every role. Seed concepts add table entries without adding inclusions. -/
def build (p : Problem) (seeds : List Concept := []) : CoreTBox p :=
  let reflexiveSelf := p.chars.reflexive.map fun r => Concept.self (r, false) true
  let start := addConcepts (seeds ++ reflexiveSelf) {}
  have hstart : start.WF := addConcepts_wf (seeds ++ reflexiveSelf) {} Table.empty_wf
  withStage (TBoxOk p.tbox) (addTBox p.tbox start #[]) (addTBox_spec p.tbox start #[] hstart) fun tA dA _ wfA okA =>
  withStage (RulesOk p.rules) (addRules p.rules tA #[]) (addRules_spec p.rules tA #[] wfA) fun tB dB extB wfB okB =>
  withStage (ChainsOk p.chains) (addChains p.chains tB #[]) (addChains_spec p.chains tB #[] wfB) fun tCh dCh extCh wfCh okCh =>
  withStage (NamedRolesOk p.chars.reflexive) (addNamedRoles p.chars.reflexive tCh #[]) (addNamedRoles_spec p.chars.reflexive tCh #[] wfCh) fun tRefl dRefl extRefl wfRefl okRefl =>
  withStage (NamedRolesOk p.chars.irreflexive) (addNamedRoles p.chars.irreflexive tRefl #[]) (addNamedRoles_spec p.chars.irreflexive tRefl #[] wfRefl) fun tIrrefl dIrrefl extIrrefl wfIrrefl okIrrefl =>
  withStage (NamedRolesOk p.chars.asymmetric) (addNamedRoles p.chars.asymmetric tIrrefl #[]) (addNamedRoles_spec p.chars.asymmetric tIrrefl #[] wfIrrefl) fun tAsym dAsym extAsym wfAsym okAsym =>
  withStage (RulesOk p.chars.disjoint) (addRules p.chars.disjoint tAsym #[]) (addRules_spec p.chars.disjoint tAsym #[] wfAsym) fun tDisj dDisj extDisj wfDisj okDisj =>
  let clsPairs := p.classAssertions.map fun (ind, c) => (.nom ind true, c)
  withStage (PairsOk clsPairs) (addConceptPairs clsPairs tDisj #[]) (addConceptPairs_spec clsPairs tDisj #[] wfDisj) fun tCls dCls extCls wfCls okCls =>
  withStage (ObjOk p.objAssertions) (addObjAssertions p.objAssertions tCls #[]) (addObjAssertions_spec p.objAssertions tCls #[] wfCls) fun tObj dObj extObj wfObj okObj =>
  withStage (ObjOk p.negObjAssertions) (addObjAssertions p.negObjAssertions tObj #[]) (addObjAssertions_spec p.negObjAssertions tObj #[] wfObj) fun tNegObj dNegObj extNegObj wfNegObj okNegObj =>
  let samePairs := p.sameInds.map fun (x, y) => (.nom x true, .nom y true)
  withStage (PairsOk samePairs) (addConceptPairs samePairs tNegObj #[]) (addConceptPairs_spec samePairs tNegObj #[] wfNegObj) fun tSame dSame extSame wfSame okSame =>
  let diffPairs := p.diffInds.map fun (x, y) => (.nom x true, .nom y true)
  withStage (PairsOk diffPairs) (addConceptPairs diffPairs tSame #[]) (addConceptPairs_spec diffPairs tSame #[] wfSame) fun tDiff dDiff extDiff wfDiff okDiff =>
  let dataPairs := p.dataAssertions.map fun (dp, ind, l) => (.nom ind true, .dataValue dp l true)
  withStage (PairsOk dataPairs) (addConceptPairs dataPairs tDiff #[]) (addConceptPairs_spec dataPairs tDiff #[] wfDiff) fun tData dData extData wfData okData =>
  let negDataPairs := p.negDataAssertions.map fun (dp, ind, l) => (.nom ind true, .dataValue dp l false)
  withStage (PairsOk negDataPairs) (addConceptPairs negDataPairs tData #[]) (addConceptPairs_spec negDataPairs tData #[] wfData) fun tNegData dNegData extNegData wfNegData okNegData =>
  let selfRoles := tNegData.concepts.toList.filterMap fun
      | .self r _ => some r
      | _ => none
  let roles := tNegData.roles.toList ++ selfRoles ++ selfRoles.map (fun r => (r.1, !r.2))
  let t := addInverses roles tNegData
  have hi := addInverses_spec roles tNegData wfNegData
  have e_negData : Table.Extends tNegData t := hi.1
  have e_data : Table.Extends tData t := extNegData.trans e_negData
  have e_diff : Table.Extends tDiff t := extData.trans e_data
  have e_same : Table.Extends tSame t := extDiff.trans e_diff
  have e_negObj : Table.Extends tNegObj t := extSame.trans e_same
  have e_obj : Table.Extends tObj t := extNegObj.trans e_negObj
  have e_cls : Table.Extends tCls t := extObj.trans e_obj
  have e_disj : Table.Extends tDisj t := extCls.trans e_cls
  have e_asym : Table.Extends tAsym t := extDisj.trans e_disj
  have e_irrefl : Table.Extends tIrrefl t := extAsym.trans e_asym
  have e_refl : Table.Extends tRefl t := extIrrefl.trans e_irrefl
  have e_ch : Table.Extends tCh t := extRefl.trans e_refl
  have e_b : Table.Extends tB t := extCh.trans e_ch
  have e_a : Table.Extends tA t := extB.trans e_b
  { table := t, tbox := dA, rules := dB, chains := dCh
    reflexive := dRefl, irreflexive := dIrrefl, asymmetric := dAsym, disjoint := dDisj
    classAssertions := dCls, objAssertions := dObj, negObjAssertions := dNegObj
    sameInds := dSame, diffInds := dDiff, dataAssertions := dData, negDataAssertions := dNegData
    wf := hi.2.1
    inversesClosed := fun r hr => by
      rcases hi.2.2.2 r hr with hr0 | ⟨s, hs, rfl⟩
      · exact hi.2.2.1 r (List.mem_append_left _ (List.mem_append_left _ hr0))
      · simp only [Bool.not_not]
        rcases List.mem_append.mp hs with hs1 | hs2
        · rcases List.mem_append.mp hs1 with hs0 | hself
          · exact mem_roles_mono hi.1 hs0
          · have hflip : (s.1, !s.2) ∈ roles :=
              List.mem_append_right _ (List.mem_map.mpr ⟨s, hself, rfl⟩)
            simpa using hi.2.2.1 (s.1, !s.2) hflip
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs2
          exact hi.2.2.1 u (List.mem_append_left _ (List.mem_append_right _ hu))
    tboxSound := fun e he => by
      rcases okA.1 e he with h | ⟨q, hq, h1, h2⟩
      · simp at h
      · exact ⟨q, hq, e_a.concept h1, e_a.concept h2⟩
    tboxComplete := fun q hq => by
      obtain ⟨e, he, h1, h2⟩ := okA.2.2 q hq
      exact ⟨e, he, e_a.concept h1, e_a.concept h2⟩
    rulesSound := fun e he => by
      rcases okB.1 e he with h | ⟨rs, hrs, h1, h2⟩
      · simp at h
      · exact ⟨rs, hrs, e_b.role h1, e_b.role h2⟩
    rulesComplete := fun rs hrs => by
      obtain ⟨e, he, h1, h2⟩ := okB.2.2 rs hrs
      exact ⟨e, he, e_b.role h1, e_b.role h2⟩
    chainsSound := fun e he => by
      rcases okCh.1 e he with h | ⟨orig, horig, h1, h2⟩
      · simp at h
      · exact ⟨orig, horig, map_roles_ext e_ch h1, e_ch.role h2⟩
    chainsComplete := fun orig horig => by
      obtain ⟨e, he, h1, h2⟩ := okCh.2.2 orig horig
      exact ⟨e, he, map_roles_ext e_ch h1, e_ch.role h2⟩
    reflexiveSound := fun e he => by
      rcases okRefl.1 e he with h | ⟨rn, hrn, h1⟩
      · simp at h
      · exact ⟨rn, hrn, e_refl.role h1⟩
    reflexiveComplete := fun rn hrn => by
      obtain ⟨e, he, h1⟩ := okRefl.2.2 rn hrn
      exact ⟨e, he, e_refl.role h1⟩
    irreflexiveSound := fun e he => by
      rcases okIrrefl.1 e he with h | ⟨rn, hrn, h1⟩
      · simp at h
      · exact ⟨rn, hrn, e_irrefl.role h1⟩
    irreflexiveComplete := fun rn hrn => by
      obtain ⟨e, he, h1⟩ := okIrrefl.2.2 rn hrn
      exact ⟨e, he, e_irrefl.role h1⟩
    asymmetricSound := fun e he => by
      rcases okAsym.1 e he with h | ⟨rn, hrn, h1⟩
      · simp at h
      · exact ⟨rn, hrn, e_asym.role h1⟩
    asymmetricComplete := fun rn hrn => by
      obtain ⟨e, he, h1⟩ := okAsym.2.2 rn hrn
      exact ⟨e, he, e_asym.role h1⟩
    disjointSound := fun e he => by
      rcases okDisj.1 e he with h | ⟨rs, hrs, h1, h2⟩
      · simp at h
      · exact ⟨rs, hrs, e_disj.role h1, e_disj.role h2⟩
    disjointComplete := fun rs hrs => by
      obtain ⟨e, he, h1, h2⟩ := okDisj.2.2 rs hrs
      exact ⟨e, he, e_disj.role h1, e_disj.role h2⟩
    classAssertionsSound := fun e he => by
      rcases okCls.1 e he with h | ⟨pr, hpr, h1, h2⟩
      · simp at h
      · obtain ⟨ac, hac, rfl⟩ := List.mem_map.mp hpr
        exact ⟨ac, hac, e_cls.concept h1, e_cls.concept h2⟩
    classAssertionsComplete := fun ac hac => by
      obtain ⟨e, he, h1, h2⟩ := okCls.2.2 (.nom ac.1 true, ac.2) (List.mem_map.mpr ⟨ac, hac, rfl⟩)
      exact ⟨e, he, e_cls.concept h1, e_cls.concept h2⟩
    objAssertionsSound := fun e he => by
      rcases okObj.1 e he with h | ⟨rab, hrab, h1, h2, h3⟩
      · simp at h
      · exact ⟨rab, hrab, e_obj.role h1, e_obj.concept h2, e_obj.concept h3⟩
    objAssertionsComplete := fun rab hrab => by
      obtain ⟨e, he, h1, h2, h3⟩ := okObj.2.2 rab hrab
      exact ⟨e, he, e_obj.role h1, e_obj.concept h2, e_obj.concept h3⟩
    negObjAssertionsSound := fun e he => by
      rcases okNegObj.1 e he with h | ⟨rab, hrab, h1, h2, h3⟩
      · simp at h
      · exact ⟨rab, hrab, e_negObj.role h1, e_negObj.concept h2, e_negObj.concept h3⟩
    negObjAssertionsComplete := fun rab hrab => by
      obtain ⟨e, he, h1, h2, h3⟩ := okNegObj.2.2 rab hrab
      exact ⟨e, he, e_negObj.role h1, e_negObj.concept h2, e_negObj.concept h3⟩
    sameIndsSound := fun e he => by
      rcases okSame.1 e he with h | ⟨pr, hpr, h1, h2⟩
      · simp at h
      · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hpr
        exact ⟨ab, hab, e_same.concept h1, e_same.concept h2⟩
    sameIndsComplete := fun ab hab => by
      obtain ⟨e, he, h1, h2⟩ := okSame.2.2 (.nom ab.1 true, .nom ab.2 true) (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact ⟨e, he, e_same.concept h1, e_same.concept h2⟩
    diffIndsSound := fun e he => by
      rcases okDiff.1 e he with h | ⟨pr, hpr, h1, h2⟩
      · simp at h
      · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hpr
        exact ⟨ab, hab, e_diff.concept h1, e_diff.concept h2⟩
    diffIndsComplete := fun ab hab => by
      obtain ⟨e, he, h1, h2⟩ := okDiff.2.2 (.nom ab.1 true, .nom ab.2 true) (List.mem_map.mpr ⟨ab, hab, rfl⟩)
      exact ⟨e, he, e_diff.concept h1, e_diff.concept h2⟩
    dataAssertionsSound := fun e he => by
      rcases okData.1 e he with h | ⟨pr, hpr, h1, h2⟩
      · simp at h
      · obtain ⟨ral, hral, rfl⟩ := List.mem_map.mp hpr
        exact ⟨ral, hral, e_data.concept h1, e_data.concept h2⟩
    dataAssertionsComplete := fun ral hral => by
      obtain ⟨e, he, h1, h2⟩ := okData.2.2 (.nom ral.2.1 true, .dataValue ral.1 ral.2.2 true)
        (List.mem_map.mpr ⟨ral, hral, rfl⟩)
      exact ⟨e, he, e_data.concept h1, e_data.concept h2⟩
    negDataAssertionsSound := fun e he => by
      rcases okNegData.1 e he with h | ⟨pr, hpr, h1, h2⟩
      · simp at h
      · obtain ⟨ral, hral, rfl⟩ := List.mem_map.mp hpr
        exact ⟨ral, hral, e_negData.concept h1, e_negData.concept h2⟩
    negDataAssertionsComplete := fun ral hral => by
      obtain ⟨e, he, h1, h2⟩ := okNegData.2.2 (.nom ral.2.1 true, .dataValue ral.1 ral.2.2 false)
        (List.mem_map.mpr ⟨ral, hral, rfl⟩)
      exact ⟨e, he, e_negData.concept h1, e_negData.concept h2⟩ }

variable {p : Problem}

/-- The concept with id `i` (`⊤` outside the table). -/
def concept (c : CoreTBox p) (i : Nat) : Concept := c.table.concepts.getD i .top

/-- The oriented role with id `ρ` (`("", false)` outside the table). -/
def role (c : CoreTBox p) (ρ : Nat) : Sabrina.ALC.OrientedRole := c.table.roles.getD ρ ("", false)

theorem concept_eq_of_getElem? (c : CoreTBox p) {j : Nat} {d : Concept}
    (h : c.table.concepts[j]? = some d) : c.concept j = d := by
  simp [concept, Array.getD_eq_getD_getElem?, h]

theorem role_eq_of_getElem? (c : CoreTBox p) {j : Nat} {r : Sabrina.ALC.OrientedRole}
    (h : c.table.roles[j]? = some r) : c.role j = r := by
  simp [role, Array.getD_eq_getD_getElem?, h]

/-- The TBox as id pairs holds in an interpretation exactly when `p`'s TBox does. -/
theorem tbox_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.tbox.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) ↔
      (∀ q ∈ p.tbox, ∀ x, holds i x q.sub → holds i x q.sup) := by
  constructor
  · intro h q hq x hx
    obtain ⟨e, he, h1, h2⟩ := c.tboxComplete q hq
    have := h e he x (by rw [c.concept_eq_of_getElem? h1]; exact hx)
    rwa [c.concept_eq_of_getElem? h2] at this
  · intro h e he x hx
    obtain ⟨q, hq, h1, h2⟩ := c.tboxSound e he
    rw [c.concept_eq_of_getElem? h1] at hx
    rw [c.concept_eq_of_getElem? h2]
    exact h q hq x hx

/-- The role inclusions as id pairs hold exactly when `p`'s do. -/
theorem rules_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.rules.toList, ∀ x y,
      holdsOriented i (c.role e.1) x y → holdsOriented i (c.role e.2) x y) ↔
      (∀ rs ∈ p.rules, ∀ x y, holdsOriented i rs.1 x y → holdsOriented i rs.2 x y) := by
  constructor
  · intro h rs hrs x y hxy
    obtain ⟨e, he, h1, h2⟩ := c.rulesComplete rs hrs
    have := h e he x y (by rw [c.role_eq_of_getElem? h1]; exact hxy)
    rwa [c.role_eq_of_getElem? h2] at this
  · intro h e he x y hxy
    obtain ⟨rs, hrs, h1, h2⟩ := c.rulesSound e he
    rw [c.role_eq_of_getElem? h1] at hxy
    rw [c.role_eq_of_getElem? h2]
    exact h rs hrs x y hxy

private theorem map_role_of_getElem? (c : CoreTBox p) {ids : List Nat}
    {rs : List Sabrina.ALC.OrientedRole}
    (h : ids.map (fun r => c.table.roles[r]?) = rs.map some) :
    ids.map c.role = rs := by
  induction ids generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons id tail ih =>
    cases rs with
    | nil => simp at h
    | cons r rtail =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨c.role_eq_of_getElem? h.1, ih h.2⟩

/-- The interned role chains hold exactly when `p.chains` do. -/
theorem chains_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ ch ∈ c.chains.toList, ∀ x y,
      objPath i (ch.body.toList.map c.role) x y → holdsOriented i (c.role ch.head) x y) ↔
      (∀ ch ∈ p.chains, ∀ x y, objPath i ch.body x y → i.objectProperties ch.head x y) := by
  constructor
  · intro h orig horig x y hp
    obtain ⟨ch, hch, hb, hh⟩ := c.chainsComplete orig horig
    have := h ch hch x y (by rw [c.map_role_of_getElem? hb]; exact hp)
    simpa [c.role_eq_of_getElem? hh, holdsOriented] using this
  · intro h ch hch x y hp
    obtain ⟨orig, horig, hb, hh⟩ := c.chainsSound ch hch
    rw [c.map_role_of_getElem? hb] at hp
    simpa [c.role_eq_of_getElem? hh, holdsOriented] using h orig horig x y hp

theorem reflexive_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ r ∈ c.reflexive.toList, ∀ x, holdsOriented i (c.role r) x x) ↔
      (∀ rn ∈ p.chars.reflexive, ∀ x, i.objectProperties rn x x) := by
  constructor
  · intro h rn hrn x
    obtain ⟨r, hr, h1⟩ := c.reflexiveComplete rn hrn
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using h r hr x
  · intro h r hr x
    obtain ⟨rn, hrn, h1⟩ := c.reflexiveSound r hr
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using h rn hrn x

theorem irreflexive_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ r ∈ c.irreflexive.toList, ∀ x, ¬ holdsOriented i (c.role r) x x) ↔
      (∀ rn ∈ p.chars.irreflexive, ∀ x, ¬ i.objectProperties rn x x) := by
  constructor
  · intro h rn hrn x
    obtain ⟨r, hr, h1⟩ := c.irreflexiveComplete rn hrn
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using h r hr x
  · intro h r hr x
    obtain ⟨rn, hrn, h1⟩ := c.irreflexiveSound r hr
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using h rn hrn x

theorem asymmetric_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ r ∈ c.asymmetric.toList, ∀ x y,
      holdsOriented i (c.role r) x y → ¬ holdsOriented i (c.role r) y x) ↔
      (∀ rn ∈ p.chars.asymmetric, ∀ x y,
        i.objectProperties rn x y → ¬ i.objectProperties rn y x) := by
  constructor
  · intro h rn hrn x y
    obtain ⟨r, hr, h1⟩ := c.asymmetricComplete rn hrn
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using h r hr x y
  · intro h r hr x y
    obtain ⟨rn, hrn, h1⟩ := c.asymmetricSound r hr
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using h rn hrn x y

theorem disjoint_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.disjoint.toList, ∀ x y,
      ¬ (holdsOriented i (c.role e.1) x y ∧ holdsOriented i (c.role e.2) x y)) ↔
      (∀ rs ∈ p.chars.disjoint, ∀ x y,
        ¬ (holdsOriented i rs.1 x y ∧ holdsOriented i rs.2 x y)) := by
  constructor
  · intro h rs hrs x y
    obtain ⟨e, he, h1, h2⟩ := c.disjointComplete rs hrs
    simpa [c.role_eq_of_getElem? h1, c.role_eq_of_getElem? h2] using h e he x y
  · intro h e he x y
    obtain ⟨rs, hrs, h1, h2⟩ := c.disjointSound e he
    simpa [c.role_eq_of_getElem? h1, c.role_eq_of_getElem? h2] using h rs hrs x y

theorem classAssertions_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.classAssertions.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) ↔
      (∀ ac ∈ p.classAssertions, holds i (i.individuals ac.1) ac.2) := by
  constructor
  · intro h ac hac
    obtain ⟨e, he, h1, h2⟩ := c.classAssertionsComplete ac hac
    have := h e he (i.individuals ac.1) (by simp [c.concept_eq_of_getElem? h1, holds])
    rwa [c.concept_eq_of_getElem? h2] at this
  · intro h e he x hx
    obtain ⟨ac, hac, h1, h2⟩ := c.classAssertionsSound e he
    rw [c.concept_eq_of_getElem? h1] at hx
    simp only [holds] at hx
    rw [c.concept_eq_of_getElem? h2, hx]
    exact h ac hac

theorem objAssertions_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.objAssertions.toList, ∀ x y,
      holds i x (c.concept e.2.1) → holds i y (c.concept e.2.2) →
      holdsOriented i (c.role e.1) x y) ↔
      (∀ rab ∈ p.objAssertions,
        i.objectProperties rab.1 (i.individuals rab.2.1) (i.individuals rab.2.2)) := by
  constructor
  · intro h rab hrab
    obtain ⟨e, he, h1, h2, h3⟩ := c.objAssertionsComplete rab hrab
    have := h e he (i.individuals rab.2.1) (i.individuals rab.2.2)
      (by simp [c.concept_eq_of_getElem? h2, holds])
      (by simp [c.concept_eq_of_getElem? h3, holds])
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using this
  · intro h e he x y hx hy
    obtain ⟨rab, hrab, h1, h2, h3⟩ := c.objAssertionsSound e he
    rw [c.concept_eq_of_getElem? h2] at hx
    rw [c.concept_eq_of_getElem? h3] at hy
    simp only [holds] at hx hy
    simpa [c.role_eq_of_getElem? h1, holdsOriented, hx, hy] using h rab hrab

theorem negObjAssertions_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.negObjAssertions.toList, ∀ x y,
      holds i x (c.concept e.2.1) → holds i y (c.concept e.2.2) →
      ¬ holdsOriented i (c.role e.1) x y) ↔
      (∀ rab ∈ p.negObjAssertions,
        ¬ i.objectProperties rab.1 (i.individuals rab.2.1) (i.individuals rab.2.2)) := by
  constructor
  · intro h rab hrab
    obtain ⟨e, he, h1, h2, h3⟩ := c.negObjAssertionsComplete rab hrab
    have := h e he (i.individuals rab.2.1) (i.individuals rab.2.2)
      (by simp [c.concept_eq_of_getElem? h2, holds])
      (by simp [c.concept_eq_of_getElem? h3, holds])
    simpa [c.role_eq_of_getElem? h1, holdsOriented] using this
  · intro h e he x y hx hy
    obtain ⟨rab, hrab, h1, h2, h3⟩ := c.negObjAssertionsSound e he
    rw [c.concept_eq_of_getElem? h2] at hx
    rw [c.concept_eq_of_getElem? h3] at hy
    simp only [holds] at hx hy
    simpa [c.role_eq_of_getElem? h1, holdsOriented, hx, hy] using h rab hrab

theorem sameInds_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.sameInds.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) ↔
      (∀ ab ∈ p.sameInds, i.individuals ab.1 = i.individuals ab.2) := by
  constructor
  · intro h ab hab
    obtain ⟨e, he, h1, h2⟩ := c.sameIndsComplete ab hab
    have := h e he (i.individuals ab.1) (by simp [c.concept_eq_of_getElem? h1, holds])
    simpa [c.concept_eq_of_getElem? h2, holds] using this
  · intro h e he x hx
    obtain ⟨ab, hab, h1, h2⟩ := c.sameIndsSound e he
    rw [c.concept_eq_of_getElem? h1] at hx
    simp only [holds] at hx
    rw [c.concept_eq_of_getElem? h2]
    simp only [holds, hx]
    exact h ab hab

theorem diffInds_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.diffInds.toList, ∀ x, ¬ (holds i x (c.concept e.1) ∧ holds i x (c.concept e.2))) ↔
      (∀ ab ∈ p.diffInds, i.individuals ab.1 ≠ i.individuals ab.2) := by
  constructor
  · intro h ab hab heq
    obtain ⟨e, he, h1, h2⟩ := c.diffIndsComplete ab hab
    exact h e he (i.individuals ab.1)
      ⟨by simp [c.concept_eq_of_getElem? h1, holds],
       by simp [c.concept_eq_of_getElem? h2, holds, heq]⟩
  · intro h e he x ⟨h1x, h2x⟩
    obtain ⟨ab, hab, h1, h2⟩ := c.diffIndsSound e he
    rw [c.concept_eq_of_getElem? h1] at h1x
    rw [c.concept_eq_of_getElem? h2] at h2x
    simp only [holds] at h1x h2x
    exact h ab hab (h1x.symm.trans h2x)

theorem dataAssertions_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.dataAssertions.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) ↔
      (∀ ral ∈ p.dataAssertions,
        i.dataProperties ral.1 (i.individuals ral.2.1) (i.literalValue ral.2.2)) := by
  constructor
  · intro h ral hral
    obtain ⟨e, he, h1, h2⟩ := c.dataAssertionsComplete ral hral
    have := h e he (i.individuals ral.2.1) (by simp [c.concept_eq_of_getElem? h1, holds])
    simpa [c.concept_eq_of_getElem? h2, holds] using this
  · intro h e he x hx
    obtain ⟨ral, hral, h1, h2⟩ := c.dataAssertionsSound e he
    rw [c.concept_eq_of_getElem? h1] at hx
    simp only [holds] at hx
    rw [c.concept_eq_of_getElem? h2]
    simpa [holds, hx] using h ral hral

theorem negDataAssertions_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm) :
    (∀ e ∈ c.negDataAssertions.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) ↔
      (∀ ral ∈ p.negDataAssertions,
        ¬ i.dataProperties ral.1 (i.individuals ral.2.1) (i.literalValue ral.2.2)) := by
  constructor
  · intro h ral hral
    obtain ⟨e, he, h1, h2⟩ := c.negDataAssertionsComplete ral hral
    have := h e he (i.individuals ral.2.1) (by simp [c.concept_eq_of_getElem? h1, holds])
    simpa [c.concept_eq_of_getElem? h2, holds] using this
  · intro h e he x hx
    obtain ⟨ral, hral, h1, h2⟩ := c.negDataAssertionsSound e he
    rw [c.concept_eq_of_getElem? h1] at hx
    simp only [holds] at hx
    rw [c.concept_eq_of_getElem? h2]
    simpa [holds, hx] using h ral hral

/-! ### Decoding lemmas from `Table.WF` -/

theorem concept_of_node_conj (c : CoreTBox p) {k l r : Nat}
    (h : c.table.nodes[k]? = some (.conj l r)) :
    c.concept k = .conj (c.concept l) (c.concept r) := by
  have hk := Table.lt_of_getElem? h
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    obtain ⟨_, _, cl, cr, hl, hr, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hc, c.concept_eq_of_getElem? hl, c.concept_eq_of_getElem? hr]

theorem concept_of_node_disj (c : CoreTBox p) {k l r : Nat}
    (h : c.table.nodes[k]? = some (.disj l r)) :
    c.concept k = .disj (c.concept l) (c.concept r) := by
  have hk := Table.lt_of_getElem? h
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    obtain ⟨_, _, cl, cr, hl, hr, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hc, c.concept_eq_of_getElem? hl, c.concept_eq_of_getElem? hr]

theorem concept_of_node_some (c : CoreTBox p) {k ρ f : Nat}
    (h : c.table.nodes[k]? = some (.some ρ f)) :
    c.concept k = .some (c.role ρ) (c.concept f) := by
  have hk := Table.lt_of_getElem? h
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    obtain ⟨_, rr, cf, hr, hf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hc, c.role_eq_of_getElem? hr, c.concept_eq_of_getElem? hf]

theorem concept_of_node_all (c : CoreTBox p) {k ρ f : Nat}
    (h : c.table.nodes[k]? = some (.all ρ f)) :
    c.concept k = .all (c.role ρ) (c.concept f) := by
  have hk := Table.lt_of_getElem? h
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    obtain ⟨_, rr, cf, hr, hf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hc, c.role_eq_of_getElem? hr, c.concept_eq_of_getElem? hf]

theorem concept_of_node_min (c : CoreTBox p) {k n ρ f : Nat}
    (h : c.table.nodes[k]? = some (.min n ρ f)) :
    c.concept k = .min n (c.role ρ) (c.concept f) := by
  have hk := Table.lt_of_getElem? h
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    obtain ⟨_, rr, cf, hr, hf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hc, c.role_eq_of_getElem? hr, c.concept_eq_of_getElem? hf]

theorem concept_of_node_max (c : CoreTBox p) {k n ρ f : Nat}
    (h : c.table.nodes[k]? = some (.max n ρ f)) :
    c.concept k = .max n (c.role ρ) (c.concept f) := by
  have hk := Table.lt_of_getElem? h
  have hok := c.wf.nodes k hk
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    obtain ⟨_, rr, cf, hr, hf, rfl⟩ := hok
    rw [c.concept_eq_of_getElem? hc, c.role_eq_of_getElem? hr, c.concept_eq_of_getElem? hf]

theorem concept_of_node_bottom (c : CoreTBox p) {k : Nat}
    (h : c.table.nodes[k]? = some .bottom) : c.concept k = .bottom := by
  have hok := c.wf.nodes k (Table.lt_of_getElem? h)
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    rw [c.concept_eq_of_getElem? hc, hok]

theorem concept_of_node_lit (c : CoreTBox p) {k : Nat} {a : IRI} {pos : Bool}
    (h : c.table.nodes[k]? = some (.lit a pos)) : c.concept k = .lit a pos := by
  have hok := c.wf.nodes k (Table.lt_of_getElem? h)
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    rw [c.concept_eq_of_getElem? hc, hok]

theorem concept_of_node_atom (c : CoreTBox p) {k : Nat} {d : Concept}
    (h : c.table.nodes[k]? = some (.atom d)) : c.concept k = d := by
  have hok := c.wf.nodes k (Table.lt_of_getElem? h)
  unfold Table.NodeOK at hok
  rw [h] at hok
  cases hc : c.table.concepts[k]? with
  | none => rw [hc] at hok; exact False.elim hok
  | some ck =>
    rw [hc] at hok
    rw [c.concept_eq_of_getElem? hc, hok]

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

theorem conjunctIds_holds_iff (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap}
    (i : Interpretation dm) (x : i.Object) (fuel id : Nat) :
    (∀ k ∈ (conjunctIds c.table fuel id).toList, holds i x (c.concept k)) ↔
      holds i x (c.concept id) := by
  induction fuel generalizing id with
  | zero => simp [conjunctIds]
  | succ fuel ih =>
    unfold conjunctIds
    cases hn : c.table.nodes[id]? with
    | none => simp
    | some nd =>
      cases nd with
      | conj l r =>
        rw [c.concept_of_node_conj hn]
        simp only [Array.toList_append, List.mem_append, holds]
        constructor
        · intro h
          exact ⟨(ih l).mp (fun k hk => h k (.inl hk)),
                 (ih r).mp (fun k hk => h k (.inr hk))⟩
        · rintro ⟨hl, hr⟩ k (hk | hk)
          · exact (ih l).mpr hl k hk
          · exact (ih r).mpr hr k hk
      | _ => simp

/-- Tail-recursive DFS for reflexive-transitive super-role closure. -/
def dfsSuperRoles (up : Array (Array Nat)) :
    Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, x :: rest, seen =>
    if seen.contains x then
      dfsSuperRoles up fuel rest seen
    else
      let seen' := seen.insert x
      let stack' := (up.getD x #[]).foldl (fun acc y => y :: acc) rest
      dfsSuperRoles up fuel stack' seen'

/-- Self-verifying inverse id of role `ρ`: tries `roleIds`, falls back to linear scan
    (never reached when `roleIds` is in sync, guarantees exactness from `inversesClosed`). -/
def inverseOf (t : Table) (ρ : Nat) : Nat :=
  match t.roles[ρ]? with
  | some r =>
    match t.lookupRole (r.1, !r.2) with
    | some j => j
    | none => (t.roles.findIdx? (· == (r.1, !r.2))).getD ρ
  | none => ρ

def index (c : CoreTBox p) : Index :=
  let t := c.table
  let n := t.concepts.size
  let conjuncts := (Array.range n).map fun i => conjunctIds t n i
  let told := c.tbox.foldl (init := Array.replicate n #[]) fun told (sub, sup) =>
    if (conjuncts.getD sub #[sub]).size ≤ 1 then told.modify sub (·.push sup) else told
  let trig := c.tbox.foldl (init := Array.replicate n #[]) fun trig (sub, sup) =>
    let cs := conjuncts.getD sub #[sub]
    if cs.size ≤ 1 then trig
    else cs.foldl (init := trig) fun acc k => acc.modify k (·.push (cs.filter (· != k), sup))
  let nr := t.roles.size
  let inverse := (Array.range nr).map (inverseOf t)
  -- Direct super-roles, both orientations, then reflexive-transitive closure.
  let up := c.rules.foldl (init := (Array.range nr).map fun ρ => #[ρ]) fun up (a, b) =>
    let up1 := up.modify a (·.push b)
    up1.modify (inverse.getD a a) (·.push (inverse.getD b b))
  let fuel := 1 + up.foldl (fun acc arr => acc + arr.size) 0
  let sup := (Array.range nr).map fun ρ => (dfsSuperRoles up fuel [ρ] {}).toArray
  { told, conjTriggers := trig, conjuncts, inverse, superRoles := sup }

/-! ### Soundness & closure of `CoreTBox.index` -/

private theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (d : α) :
    ((Array.range n).map f).getD i d = if i < n then f i else d := by
  by_cases hi : i < n
  · simp [Array.getD_eq_getD_getElem?, hi]
  · simp [Array.getD_eq_getD_getElem?, hi]

private theorem mem_getD_modify_push {α : Type} (arr : Array (Array α)) (k s : Nat) (v u : α) :
    u ∈ ((arr.modify k (·.push v)).getD s #[]).toList ↔
      u ∈ (arr.getD s #[]).toList ∨ (k = s ∧ u = v ∧ s < arr.size) := by
  by_cases hs : s < arr.size
  · have hs' : s < (arr.modify k (·.push v)).size := by simpa using hs
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs',
      Array.getElem?_eq_getElem hs, Option.getD_some, Array.getElem_modify]
    by_cases hks : k = s
    · subst hks
      simp [Array.toList_push, hs]
    · simp [hks]
  · simp [Array.getD_eq_getD_getElem?, hs]

theorem inverseOf_sound (c : CoreTBox p) {ρ : Nat} (hρ : ρ < c.table.roles.size) :
    inverseOf c.table ρ < c.table.roles.size ∧
    c.role (inverseOf c.table ρ) = ((c.role ρ).1, !(c.role ρ).2) := by
  have hget : c.table.roles[ρ]? = some c.table.roles[ρ] := Array.getElem?_eq_getElem hρ
  have hrc : c.role ρ = c.table.roles[ρ] := c.role_eq_of_getElem? hget
  unfold inverseOf
  simp only [hget]
  cases hl : c.table.lookupRole (c.table.roles[ρ].1, !c.table.roles[ρ].2) with
  | some j =>
    have hj := Table.lookupRole_spec hl
    exact ⟨Table.lt_of_getElem? hj, by rw [c.role_eq_of_getElem? hj, hrc]⟩
  | none =>
    have hmem : (c.table.roles[ρ].1, !c.table.roles[ρ].2) ∈ c.table.roles.toList :=
      c.inversesClosed _ (Array.getElem_mem_toList hρ)
    cases hf : c.table.roles.findIdx? (· == (c.table.roles[ρ].1, !c.table.roles[ρ].2)) with
    | none =>
      exfalso
      have hall := Array.findIdx?_eq_none_iff.mp hf
      have hfalse := hall _ (Array.mem_toList_iff.mp hmem)
      simp at hfalse
    | some j =>
      obtain ⟨hjlt, hpred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
      have hval : c.table.roles[j] = (c.table.roles[ρ].1, !c.table.roles[ρ].2) := beq_iff_eq.mp hpred
      have hjget : c.table.roles[j]? = some (c.table.roles[ρ].1, !c.table.roles[ρ].2) := by
        rw [Array.getElem?_eq_getElem hjlt, hval]
      exact ⟨hjlt, by simp [Option.getD, c.role_eq_of_getElem? hjget, hrc]⟩

theorem index_inverse_sound (c : CoreTBox p) {ρ : Nat} (hρ : ρ < c.table.roles.size) :
    c.index.inverse.getD ρ ρ < c.table.roles.size ∧
    c.role (c.index.inverse.getD ρ ρ) = ((c.role ρ).1, !(c.role ρ).2) := by
  have heq : c.index.inverse.getD ρ ρ = inverseOf c.table ρ := by
    simp [index, hρ]
  rw [heq]
  exact c.inverseOf_sound hρ

theorem holdsOriented_converse {dm : Sabrina.OWL2.DatatypeMap} (i : Interpretation dm)
    (r : Sabrina.ALC.OrientedRole) (x y : i.Object) :
    holdsOriented i (r.1, !r.2) x y ↔ holdsOriented i r y x := by
  rcases r with ⟨name, _ | _⟩ <;> rfl

/-- Directed reachability along an adjacency array `up`. -/
inductive UpReach (up : Array (Array Nat)) : Nat → Nat → Prop where
  | refl (x : Nat) : UpReach up x x
  | step {x y z : Nat} : y ∈ (up.getD x #[]).toList → UpReach up y z → UpReach up x z

theorem UpReach.trans {up : Array (Array Nat)} {x y z : Nat}
    (h1 : UpReach up x y) (h2 : UpReach up y z) : UpReach up x z := by
  induction h1 with
  | refl => exact h2
  | step hxy _ ih => exact .step hxy (ih h2)

theorem UpReach.single {up : Array (Array Nat)} {x y : Nat}
    (h : y ∈ (up.getD x #[]).toList) : UpReach up x y :=
  .step h (.refl y)

private theorem mem_foldl_cons {α : Type} (xs : Array α) (init : List α) (a : α) :
    a ∈ xs.foldl (fun acc y => y :: acc) init ↔ a ∈ xs.toList ∨ a ∈ init := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    constructor
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)

private theorem length_foldl_cons {α : Type} (xs : Array α) (init : List α) :
    (xs.foldl (fun acc y => y :: acc) init).length = xs.size + init.length := by
  rw [← Array.foldl_toList, ← Array.length_toList]
  induction xs.toList generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, List.length_cons]
    omega

theorem dfsSuperRoles_sound (up : Array (Array Nat)) (ρ : Nat) :
    ∀ (fuel : Nat) (stack : List Nat) (seen : Std.HashSet Nat),
    (∀ x ∈ seen, UpReach up ρ x) →
    (∀ x ∈ stack, UpReach up ρ x) →
    ∀ y ∈ dfsSuperRoles up fuel stack seen, UpReach up ρ y := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hseen _ y hy; exact hseen y hy
  | succ fuel ih =>
    intro stack seen hseen hstack y hy
    cases stack with
    | nil => exact hseen y hy
    | cons x rest =>
      simp only [dfsSuperRoles] at hy
      split at hy
      · exact ih rest seen hseen (fun z hz => hstack z (by simp [hz])) y hy
      · apply ih _ _ _ _ y hy
        · intro z hz
          rcases Std.HashSet.mem_insert.mp hz with hzx | hz'
          · rw [← beq_iff_eq.mp hzx]; exact hstack x (by simp)
          · exact hseen z hz'
        · intro z hz
          rcases (mem_foldl_cons (up.getD x #[]) rest z).mp hz with hz1 | hz2
          · exact (hstack x (by simp)).trans (.single hz1)
          · exact hstack z (by simp [hz2])

theorem dfsSuperRoles_mono (up : Array (Array Nat)) :
    ∀ (fuel : Nat) (stack : List Nat) (seen : Std.HashSet Nat) {x : Nat},
    x ∈ seen → x ∈ dfsSuperRoles up fuel stack seen := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; exact h
  | succ fuel ih =>
    intro stack seen x hx
    cases stack with
    | nil => exact hx
    | cons h rest =>
      simp only [dfsSuperRoles]
      split
      · exact ih rest seen hx
      · exact ih _ _ (Std.HashSet.mem_insert.mpr (.inr hx))

private def unvisitedEdges (up : Array (Array Nat)) (seen : Std.HashSet Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => if seen.contains x then acc else acc + (up.getD x #[]).size) 0

private theorem unvisitedEdges_insert_le (up : Array (Array Nat)) (seen : Std.HashSet Nat)
    (v : Nat) (hv : seen.contains v = false) :
    ∀ (xs : List Nat) (acc : Nat),
    xs.Nodup →
    (v ∈ xs →
      xs.foldl (fun a x => if (seen.insert v).contains x then a else a + (up.getD x #[]).size) acc +
        (up.getD v #[]).size =
      xs.foldl (fun a x => if seen.contains x then a else a + (up.getD x #[]).size) acc) ∧
    (v ∉ xs →
      xs.foldl (fun a x => if (seen.insert v).contains x then a else a + (up.getD x #[]).size) acc =
      xs.foldl (fun a x => if seen.contains x then a else a + (up.getD x #[]).size) acc) := by
  have hadd : ∀ (l : List Nat) (a b : Nat),
      l.foldl (fun s x => if seen.contains x then s else s + (up.getD x #[]).size) (a + b) =
      l.foldl (fun s x => if seen.contains x then s else s + (up.getD x #[]).size) a + b := by
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons z zs ihz =>
      intro a b
      simp only [List.foldl_cons]
      split
      · exact ihz a b
      · rw [show a + b + (up.getD z #[]).size = (a + (up.getD z #[]).size) + b by omega]
        exact ihz _ b
  intro xs
  induction xs with
  | nil => intro acc _; exact ⟨fun h => by simp at h, fun _ => rfl⟩
  | cons y ys ih =>
    intro acc hnd
    obtain ⟨hynot, hysnd⟩ := List.nodup_cons.mp hnd
    constructor
    · intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmemys
      · rw [List.foldl_cons, List.foldl_cons]
        have h1 : (seen.insert v).contains v = true := by simp
        rw [h1, ite_eq_left rfl, hv, ite_eq_right (by decide)]
        rw [(ih acc hysnd).2 hynot, hadd]
      · rw [List.foldl_cons, List.foldl_cons]
        have hne : (v == y) = false := beq_false_of_ne (fun h => hynot (h ▸ hmemys))
        have h1 : (seen.insert v).contains y = seen.contains y := by
          simp [Std.HashSet.contains_insert, hne]
        rw [h1]
        exact (ih (if seen.contains y then acc else acc + (up.getD y #[]).size) hysnd).1 hmemys
    · intro hnot
      rw [List.foldl_cons, List.foldl_cons]
      have hne : (v == y) = false := beq_false_of_ne (fun h => hnot (by simp [h]))
      have hnotys : v ∉ ys := fun h => hnot (by simp [h])
      have h1 : (seen.insert v).contains y = seen.contains y := by
        simp [Std.HashSet.contains_insert, hne]
      rw [h1]
      exact (ih (if seen.contains y then acc else acc + (up.getD y #[]).size) hysnd).2 hnotys

private theorem unvisitedEdges_empty (up : Array (Array Nat)) :
    unvisitedEdges up {} (List.range up.size) = up.foldl (fun acc arr => acc + arr.size) 0 := by
  unfold unvisitedEdges
  have h1 : ∀ (k : Nat),
      (List.range k).foldl (fun acc x => if ({} : Std.HashSet Nat).contains x then acc else acc + (up.getD x #[]).size) 0 =
      (List.range k).foldl (fun acc x => acc + (up.getD x #[]).size) 0 := by
    intro k
    congr 1; funext acc x; simp
  rw [h1 up.size, ← Array.foldl_toList]
  have h2 : ∀ (n : Nat), n ≤ up.size →
      (List.range n).foldl (fun acc x => acc + (up.getD x #[]).size) 0 =
      (up.toList.take n).foldl (fun acc arr => acc + arr.size) 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < up.size := hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_lt hlt)]
      have htake : up.toList.take (n + 1) = up.toList.take n ++ [up[n]] := by
        have hltL : n < up.toList.length := by simpa using hlt
        rw [List.take_succ_eq_append_getElem hltL]
        rfl
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  have htakeAll : up.toList.take up.size = up.toList :=
    List.take_of_length_le (by simp)
  rw [h2 up.size (Nat.le_refl _), htakeAll]

theorem dfsSuperRoles_closed (up : Array (Array Nat)) :
    ∀ (fuel : Nat) (stack : List Nat) (seen : Std.HashSet Nat),
    stack.length + unvisitedEdges up seen (List.range up.size) ≤ fuel →
    (∀ x ∈ seen, ∀ y ∈ (up.getD x #[]).toList, y ∈ seen ∨ y ∈ stack) →
    (∀ x ∈ stack, x ∈ dfsSuperRoles up fuel stack seen) ∧
    (∀ x ∈ dfsSuperRoles up fuel stack seen, ∀ y ∈ (up.getD x #[]).toList,
      y ∈ dfsSuperRoles up fuel stack seen) := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack seen hfuel hinv
    cases stack with
    | nil =>
      refine ⟨fun _ h => by simp at h, fun x hx y hy => ?_⟩
      rcases hinv x hx y hy with h1 | h2
      · exact h1
      · simp at h2
    | cons _ _ => simp at hfuel
  | succ fuel ih =>
    intro stack seen hfuel hinv
    cases stack with
    | nil =>
      refine ⟨fun _ h => by simp at h, fun x hx y hy => ?_⟩
      rcases hinv x hx y hy with h1 | h2
      · exact h1
      · simp at h2
    | cons x rest =>
      simp only [dfsSuperRoles]
      by_cases hx : seen.contains x = true
      · simp only [hx, ↓reduceIte]
        have hfuel' : rest.length + unvisitedEdges up seen (List.range up.size) ≤ fuel := by
          simp only [List.length_cons] at hfuel; omega
        have hinv' : ∀ a ∈ seen, ∀ b ∈ (up.getD a #[]).toList, b ∈ seen ∨ b ∈ rest := by
          intro a ha b hb
          rcases hinv a ha b hb with h1 | h2
          · exact .inl h1
          · rcases List.mem_cons.mp h2 with rfl | hrest
            · exact .inl (Std.HashSet.contains_iff_mem.mp hx)
            · exact .inr hrest
        obtain ⟨hstk, hcl⟩ := ih rest seen hfuel' hinv'
        refine ⟨fun z hz => ?_, hcl⟩
        rcases List.mem_cons.mp hz with rfl | hrest
        · exact dfsSuperRoles_mono up fuel rest seen (Std.HashSet.contains_iff_mem.mp hx)
        · exact hstk z hrest
      · have hxf : seen.contains x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        let seen' := seen.insert x
        let stack' := (up.getD x #[]).foldl (fun acc y => y :: acc) rest
        have hfuel' : stack'.length + unvisitedEdges up seen' (List.range up.size) ≤ fuel := by
          have hlen : stack'.length = (up.getD x #[]).size + rest.length :=
            length_foldl_cons (up.getD x #[]) rest
          by_cases hxlt : x < up.size
          · have hmem : x ∈ List.range up.size := List.mem_range.mpr hxlt
            have heq := (unvisitedEdges_insert_le up seen x hxf (List.range up.size) 0 List.nodup_range).1 hmem
            change unvisitedEdges up seen' (List.range up.size) + (up.getD x #[]).size =
              unvisitedEdges up seen (List.range up.size) at heq
            simp only [List.length_cons] at hfuel
            omega
          · have hnot : x ∉ List.range up.size := by simp [List.mem_range, hxlt]
            have heq := (unvisitedEdges_insert_le up seen x hxf (List.range up.size) 0 List.nodup_range).2 hnot
            change unvisitedEdges up seen' (List.range up.size) =
              unvisitedEdges up seen (List.range up.size) at heq
            have hempty : (up.getD x #[]).size = 0 := by
              have hge : up.size ≤ x := Nat.le_of_not_lt hxlt
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
            simp only [List.length_cons] at hfuel
            omega
        have hinv' : ∀ a ∈ seen', ∀ b ∈ (up.getD a #[]).toList, b ∈ seen' ∨ b ∈ stack' := by
          intro a ha b hb
          rcases Std.HashSet.mem_insert.mp ha with hax | ha'
          · rw [← beq_iff_eq.mp hax] at hb
            exact .inr ((mem_foldl_cons (up.getD x #[]) rest b).mpr (.inl hb))
          · rcases hinv a ha' b hb with h1 | h2
            · exact .inl (Std.HashSet.mem_insert.mpr (.inr h1))
            · rcases List.mem_cons.mp h2 with rfl | hrest
              · exact .inl (Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true _)))
              · exact .inr ((mem_foldl_cons (up.getD x #[]) rest b).mpr (.inr hrest))
        obtain ⟨hstk, hcl⟩ := ih stack' seen' hfuel' hinv'
        refine ⟨fun z hz => ?_, hcl⟩
        rcases List.mem_cons.mp hz with rfl | hrest
        · exact dfsSuperRoles_mono up fuel stack' seen' (Std.HashSet.mem_insert.mpr (.inl (beq_self_eq_true _)))
        · exact hstk z ((mem_foldl_cons (up.getD x #[]) rest z).mpr (.inr hrest))

theorem index_told_sound (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {sub sup : Nat}
    (h : sup ∈ (c.index.told.getD sub #[]).toList) :
    ∀ x, holds i x (c.concept sub) → holds i x (c.concept sup) := by
  let t := c.table
  let n := t.concepts.size
  let conjuncts := (Array.range n).map fun k => conjunctIds t n k
  have hfold : ∀ (qs : List (Nat × Nat)) (told : Array (Array Nat)),
      (∀ s u, u ∈ (told.getD s #[]).toList → ∀ x, holds i x (c.concept s) → holds i x (c.concept u)) →
      (∀ e ∈ qs, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2)) →
      ∀ s u, u ∈ ((qs.foldl (init := told) fun tl (a, b) =>
        if (conjuncts.getD a #[a]).size ≤ 1 then tl.modify a (·.push b) else tl).getD s #[]).toList →
      ∀ x, holds i x (c.concept s) → holds i x (c.concept u) := by
    intro qs
    induction qs with
    | nil => intro told htl _ s u hu; exact htl s u hu
    | cons e rest ih =>
      intro told htl hqs
      simp only [List.foldl_cons]
      split
      · apply ih _ _ (fun q hq => hqs q (by simp [hq]))
        intro s u hu
        rcases (mem_getD_modify_push told e.1 s e.2 u).mp hu with hu1 | ⟨rfl, rfl, _⟩
        · exact htl s u hu1
        · exact hqs e (by simp)
      · exact ih told htl (fun q hq => hqs q (by simp [hq]))
  have hinit : ∀ s u, u ∈ ((Array.replicate n (#[] : Array Nat)).getD s #[]).toList →
      ∀ x, holds i x (c.concept s) → holds i x (c.concept u) := by
    intro s u hu
    by_cases hs : s < n
    · simp [Array.getD_eq_getD_getElem?, hs] at hu
    · simp [Array.getD_eq_getD_getElem?, hs] at hu
  have htbox : ∀ e ∈ c.tbox.toList, ∀ x, holds i x (c.concept e.1) → holds i x (c.concept e.2) :=
    (c.tbox_iff i).mpr hm.tbox
  have hres := hfold c.tbox.toList (Array.replicate n #[]) hinit htbox sub sup
  simp only [index] at h
  rw [← Array.foldl_toList] at h
  exact hres h

private theorem upStep_sound (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) :
    let nr := c.table.roles.size
    let inverse := (Array.range nr).map (inverseOf c.table)
    let up := c.rules.foldl (init := (Array.range nr).map fun ρ => #[ρ]) fun up (a, b) =>
      let up1 := up.modify a (·.push b)
      up1.modify (inverse.getD a a) (·.push (inverse.getD b b))
    ∀ a b, b ∈ (up.getD a #[]).toList →
      ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y := by
  intro nr inverse up
  have hrules : ∀ e ∈ c.rules.toList, ∀ x y,
      holdsOriented i (c.role e.1) x y → holdsOriented i (c.role e.2) x y :=
    (c.rules_iff i).mpr hm.rules
  have hfold : ∀ (rs : List (Nat × Nat)) (acc : Array (Array Nat)),
      (∀ a b, b ∈ (acc.getD a #[]).toList → ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y) →
      (∀ e ∈ rs, e.1 < nr ∧ e.2 < nr ∧ ∀ x y, holdsOriented i (c.role e.1) x y → holdsOriented i (c.role e.2) x y) →
      ∀ a b, b ∈ ((rs.foldl (init := acc) fun u (r1, r2) =>
        (u.modify r1 (·.push r2)).modify (inverse.getD r1 r1) (·.push (inverse.getD r2 r2))).getD a #[]).toList →
      ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y := by
    intro rs
    induction rs with
    | nil => intro acc hacc _ a b hab; exact hacc a b hab
    | cons e rest ih =>
      intro acc hacc hrs
      simp only [List.foldl_cons]
      have he := hrs e (by simp)
      have h1 : ∀ a b, b ∈ ((acc.modify e.1 (·.push e.2)).getD a #[]).toList →
          ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y := by
        intro a b hab
        rcases (mem_getD_modify_push acc e.1 a e.2 b).mp hab with hab1 | ⟨rfl, rfl, _⟩
        · exact hacc a b hab1
        · exact he.2.2
      have h2 : ∀ a b, b ∈ (((acc.modify e.1 (·.push e.2)).modify (inverse.getD e.1 e.1) (·.push (inverse.getD e.2 e.2))).getD a #[]).toList →
          ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y := by
        intro a b hab
        rcases (mem_getD_modify_push (acc.modify e.1 (·.push e.2)) (inverse.getD e.1 e.1) a (inverse.getD e.2 e.2) b).mp hab with hab1 | ⟨rfl, rfl, _⟩
        · exact h1 a b hab1
        · intro x y hxy
          have hinv1 : inverse.getD e.1 e.1 = inverseOf c.table e.1 := by
            simp [inverse, he.1]
          have hinv2 : inverse.getD e.2 e.2 = inverseOf c.table e.2 := by
            simp [inverse, he.2.1]
          rw [hinv1, (c.inverseOf_sound he.1).2, holdsOriented_converse] at hxy
          rw [hinv2, (c.inverseOf_sound he.2.1).2, holdsOriented_converse]
          exact he.2.2 y x hxy
      exact ih _ h2 (fun r hr => hrs r (by simp [hr]))
  have hinit : ∀ a b, b ∈ (((Array.range nr).map fun ρ => #[ρ]).getD a #[]).toList →
      ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y := by
    intro a b hab
    rw [getD_map_range] at hab
    split at hab
    · simp only [List.mem_singleton] at hab
      subst hab
      exact fun _ _ h => h
    · simp at hab
  have hrs : ∀ e ∈ c.rules.toList, e.1 < nr ∧ e.2 < nr ∧
      ∀ x y, holdsOriented i (c.role e.1) x y → holdsOriented i (c.role e.2) x y := by
    intro e he
    obtain ⟨rs, _, hr1, hr2⟩ := c.rulesSound e he
    exact ⟨Table.lt_of_getElem? hr1, Table.lt_of_getElem? hr2, hrules e he⟩
  have hres := hfold c.rules.toList ((Array.range nr).map fun ρ => #[ρ]) hinit hrs
  simpa [up, ← Array.foldl_toList] using hres

private def indexUp (c : CoreTBox p) : Array (Array Nat) :=
  let nr := c.table.roles.size
  let inverse := (Array.range nr).map (inverseOf c.table)
  c.rules.foldl (init := (Array.range nr).map fun ρ => #[ρ]) fun up (a, b) =>
    let up1 := up.modify a (·.push b)
    up1.modify (inverse.getD a a) (·.push (inverse.getD b b))

private theorem index_superRoles_eq (c : CoreTBox p) (ρ : Nat) :
    c.index.superRoles.getD ρ #[] =
      if ρ < c.table.roles.size then
        (dfsSuperRoles (indexUp c) (1 + (indexUp c).foldl (fun acc arr => acc + arr.size) 0) [ρ] {}).toArray
      else #[] := by
  by_cases hρ : ρ < c.table.roles.size <;> simp [index, indexUp, hρ]

theorem index_superRoles_sound (c : CoreTBox p) {dm : Sabrina.OWL2.DatatypeMap}
    (i : Interpretation dm) (hm : p.Models i) {ρ s : Nat}
    (h : s ∈ (c.index.superRoles.getD ρ #[]).toList) :
    ∀ x y, holdsOriented i (c.role ρ) x y → holdsOriented i (c.role s) x y := by
  rw [index_superRoles_eq] at h
  split at h
  · rw [Std.HashSet.toList_toArray, Std.HashSet.mem_toList] at h
    have hreach := dfsSuperRoles_sound (indexUp c) ρ _ [ρ] {} (fun _ hx => by simp at hx)
      (fun x hx => by simp at hx; subst hx; exact .refl _) s h
    have hstep : ∀ a b, b ∈ ((indexUp c).getD a #[]).toList →
        ∀ x y, holdsOriented i (c.role a) x y → holdsOriented i (c.role b) x y :=
      c.upStep_sound i hm
    clear h; rename_i _hlt; clear _hlt
    induction hreach with
    | refl => exact fun _ _ h => h
    | step hxy _ ih => exact fun x y h0 => ih x y (hstep _ _ hxy x y h0)
  · simp at h

/-- Any reflexive-transitive relation on oriented roles containing `p.rules` and closed under
    converse rules contains `(c.role ρ, c.role s)` whenever `s ∈ c.index.superRoles[ρ]`. -/
theorem index_superRoles_rel (c : CoreTBox p)
    (R : Sabrina.ALC.OrientedRole → Sabrina.ALC.OrientedRole → Prop)
    (hrefl : ∀ r, R r r)
    (htrans : ∀ {r₁ r₂ r₃}, R r₁ r₂ → R r₂ r₃ → R r₁ r₃)
    (hrule : ∀ {r₁ r₂}, (r₁, r₂) ∈ p.rules → R r₁ r₂)
    (hconv : ∀ {r₁ r₂}, (r₁, r₂) ∈ p.rules → R (r₁.1, !r₁.2) (r₂.1, !r₂.2))
    {ρ s : Nat} (h : s ∈ (c.index.superRoles.getD ρ #[]).toList) :
    R (c.role ρ) (c.role s) := by
  have hstep : ∀ a b, b ∈ ((indexUp c).getD a #[]).toList → R (c.role a) (c.role b) := by
    let nr := c.table.roles.size
    let inverse := (Array.range nr).map (inverseOf c.table)
    have hfold : ∀ (rs : List (Nat × Nat)) (acc : Array (Array Nat)),
        (∀ a b, b ∈ (acc.getD a #[]).toList → R (c.role a) (c.role b)) →
        (∀ e ∈ rs, e.1 < nr ∧ e.2 < nr ∧ (c.role e.1, c.role e.2) ∈ p.rules) →
        ∀ a b, b ∈ ((rs.foldl (init := acc) fun u (r1, r2) =>
          (u.modify r1 (·.push r2)).modify (inverse.getD r1 r1) (·.push (inverse.getD r2 r2))).getD a #[]).toList →
        R (c.role a) (c.role b) := by
      intro rs
      induction rs with
      | nil => intro acc hacc _ a b hab; exact hacc a b hab
      | cons e rest ih =>
        intro acc hacc hrs
        simp only [List.foldl_cons]
        have he := hrs e (by simp)
        have h1 : ∀ a b, b ∈ ((acc.modify e.1 (·.push e.2)).getD a #[]).toList → R (c.role a) (c.role b) := by
          intro a b hab
          rcases (mem_getD_modify_push acc e.1 a e.2 b).mp hab with hab1 | ⟨rfl, rfl, _⟩
          · exact hacc a b hab1
          · exact hrule he.2.2
        have h2 : ∀ a b, b ∈ (((acc.modify e.1 (·.push e.2)).modify (inverse.getD e.1 e.1) (·.push (inverse.getD e.2 e.2))).getD a #[]).toList →
            R (c.role a) (c.role b) := by
          intro a b hab
          rcases (mem_getD_modify_push (acc.modify e.1 (·.push e.2)) (inverse.getD e.1 e.1) a (inverse.getD e.2 e.2) b).mp hab with hab1 | ⟨rfl, rfl, _⟩
          · exact h1 a b hab1
          · have hinv1 : inverse.getD e.1 e.1 = inverseOf c.table e.1 := by simp [inverse, he.1]
            have hinv2 : inverse.getD e.2 e.2 = inverseOf c.table e.2 := by simp [inverse, he.2.1]
            rw [hinv1, hinv2, (c.inverseOf_sound he.1).2, (c.inverseOf_sound he.2.1).2]
            exact hconv he.2.2
        exact ih _ h2 (fun r hr => hrs r (by simp [hr]))
    have hinit : ∀ a b, b ∈ (((Array.range nr).map fun ρ => #[ρ]).getD a #[]).toList → R (c.role a) (c.role b) := by
      intro a b hab
      rw [getD_map_range] at hab
      split at hab
      · simp only [List.mem_singleton] at hab; subst hab; exact hrefl _
      · simp at hab
    have hrs : ∀ e ∈ c.rules.toList, e.1 < nr ∧ e.2 < nr ∧ (c.role e.1, c.role e.2) ∈ p.rules := by
      intro e he
      obtain ⟨rs, hrsMem, hr1, hr2⟩ := c.rulesSound e he
      refine ⟨Table.lt_of_getElem? hr1, Table.lt_of_getElem? hr2, ?_⟩
      rw [c.role_eq_of_getElem? hr1, c.role_eq_of_getElem? hr2]
      exact hrsMem
    have hres := hfold c.rules.toList ((Array.range nr).map fun ρ => #[ρ]) hinit hrs
    simpa [indexUp, nr, inverse, ← Array.foldl_toList] using hres
  rw [index_superRoles_eq] at h
  split at h
  · rw [Std.HashSet.toList_toArray, Std.HashSet.mem_toList] at h
    have hreach := dfsSuperRoles_sound (indexUp c) ρ _ [ρ] {} (fun _ hx => by simp at hx)
      (fun x hx => by simp at hx; subst hx; exact .refl _) s h
    clear h; rename_i _hlt; clear _hlt
    induction hreach with
    | refl => exact hrefl _
    | step hxy _ ih => exact htrans (hstep _ _ hxy) ih
  · simp at h

theorem index_superRoles_refl (c : CoreTBox p) {ρ : Nat} (hρ : ρ < c.table.roles.size) :
    ρ ∈ (c.index.superRoles.getD ρ #[]).toList := by
  rw [index_superRoles_eq, ite_eq_left hρ, Std.HashSet.toList_toArray, Std.HashSet.mem_toList]
  have hfuel : [ρ].length + unvisitedEdges (indexUp c) {} (List.range (indexUp c).size) ≤
      1 + (indexUp c).foldl (fun acc arr => acc + arr.size) 0 := by
    rw [unvisitedEdges_empty]; simp
  exact (dfsSuperRoles_closed (indexUp c) _ [ρ] {} hfuel (fun _ h => by simp at h)).1 ρ (by simp)

theorem index_superRoles_trans (c : CoreTBox p) {a b d : Nat}
    (ha : a < c.table.roles.size)
    (hab : b ∈ (c.index.superRoles.getD a #[]).toList)
    (hbd : d ∈ (c.index.superRoles.getD b #[]).toList) :
    d ∈ (c.index.superRoles.getD a #[]).toList := by
  rw [index_superRoles_eq, ite_eq_left ha, Std.HashSet.toList_toArray, Std.HashSet.mem_toList] at hab ⊢
  rw [index_superRoles_eq] at hbd
  split at hbd
  · rw [Std.HashSet.toList_toArray, Std.HashSet.mem_toList] at hbd
    have hreach : UpReach (indexUp c) b d := dfsSuperRoles_sound (indexUp c) b _ [b] {}
      (fun _ h => by simp at h) (fun x h => by simp at h; subst h; exact .refl _) d hbd
    have hfuel : [a].length + unvisitedEdges (indexUp c) {} (List.range (indexUp c).size) ≤
        1 + (indexUp c).foldl (fun acc arr => acc + arr.size) 0 := by
      rw [unvisitedEdges_empty]; simp
    have hcl := (dfsSuperRoles_closed (indexUp c) _ [a] {} hfuel (fun _ h => by simp at h)).2
    clear hbd; rename_i _hlt; clear _hlt
    induction hreach with
    | refl => exact hab
    | step hxy _ ih => exact ih (hcl _ hab _ hxy)
  · simp at hbd

theorem index_superRoles_rule (c : CoreTBox p) {e : Nat × Nat} (he : e ∈ c.rules.toList) :
    e.2 ∈ (c.index.superRoles.getD e.1 #[]).toList ∧
    c.index.inverse.getD e.2 e.2 ∈ (c.index.superRoles.getD (c.index.inverse.getD e.1 e.1) #[]).toList := by
  obtain ⟨_, _, hr1, hr2⟩ := c.rulesSound e he
  have h1 : e.1 < c.table.roles.size := Table.lt_of_getElem? hr1
  have hinv1 := c.index_inverse_sound h1
  let nr := c.table.roles.size
  let inv := (Array.range nr).map (inverseOf c.table)
  have hup_mem : ∀ (rs : List (Nat × Nat)) (acc : Array (Array Nat)),
      acc.size = nr →
      ∀ (x y : Nat),
      (y ∈ (acc.getD x #[]).toList ∨ ∃ r ∈ rs,
        (r.1 = x ∧ r.2 = y ∧ x < nr) ∨ (inv.getD r.1 r.1 = x ∧ inv.getD r.2 r.2 = y ∧ x < nr)) →
      y ∈ ((rs.foldl (init := acc) fun u (a, b) =>
        (u.modify a (·.push b)).modify (inv.getD a a) (·.push (inv.getD b b))).getD x #[]).toList := by
    intro rs
    induction rs with
    | nil =>
      intro acc _ x y h
      rcases h with h1 | ⟨_, h2, _⟩
      · exact h1
      · simp at h2
    | cons r rest ih =>
      intro acc hsz x y h
      simp only [List.foldl_cons]
      apply ih _ (by simp [hsz]) x y
      rcases h with h0 | ⟨r', hr', hcase⟩
      · exact .inl ((mem_getD_modify_push _ _ _ _ _).mpr (.inl ((mem_getD_modify_push _ _ _ _ _).mpr (.inl h0))))
      · rcases List.mem_cons.mp hr' with rfl | hrest
        · rcases hcase with ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hlt⟩
          · exact .inl ((mem_getD_modify_push _ _ _ _ _).mpr (.inl ((mem_getD_modify_push _ _ _ _ _).mpr (.inr ⟨rfl, rfl, hsz ▸ hlt⟩))))
          · exact .inl ((mem_getD_modify_push _ _ _ _ _).mpr (.inr ⟨rfl, rfl, by rw [Array.size_modify, hsz]; exact hlt⟩))
        · exact .inr ⟨r', hrest, hcase⟩
  have hstep1 : e.2 ∈ ((indexUp c).getD e.1 #[]).toList := by
    have := hup_mem c.rules.toList ((Array.range nr).map fun ρ => #[ρ]) (by simp) e.1 e.2
      (.inr ⟨e, he, .inl ⟨rfl, rfl, h1⟩⟩)
    simpa [indexUp, inv, nr, ← Array.foldl_toList] using this
  have hinv1_eq : c.index.inverse.getD e.1 e.1 = inv.getD e.1 e.1 := rfl
  have hinv2_eq : c.index.inverse.getD e.2 e.2 = inv.getD e.2 e.2 := rfl
  have hinv1lt : inv.getD e.1 e.1 < nr := hinv1_eq ▸ hinv1.1
  have hstep2 : inv.getD e.2 e.2 ∈ ((indexUp c).getD (inv.getD e.1 e.1) #[]).toList := by
    have := hup_mem c.rules.toList ((Array.range nr).map fun ρ => #[ρ]) (by simp)
      (inv.getD e.1 e.1) (inv.getD e.2 e.2) (.inr ⟨e, he, .inr ⟨rfl, rfl, hinv1lt⟩⟩)
    simpa [indexUp, inv, nr, ← Array.foldl_toList] using this
  constructor
  · rw [index_superRoles_eq, ite_eq_left h1, Std.HashSet.toList_toArray, Std.HashSet.mem_toList]
    have hfuel : [e.1].length + unvisitedEdges (indexUp c) {} (List.range (indexUp c).size) ≤
        1 + (indexUp c).foldl (fun acc arr => acc + arr.size) 0 := by
      rw [unvisitedEdges_empty]; simp
    have ⟨hstk, hcl⟩ := dfsSuperRoles_closed (indexUp c) _ [e.1] {} hfuel (fun _ h => by simp at h)
    exact hcl e.1 (hstk e.1 (by simp)) e.2 hstep1
  · rw [hinv1_eq, hinv2_eq, index_superRoles_eq, ite_eq_left hinv1lt,
      Std.HashSet.toList_toArray, Std.HashSet.mem_toList]
    have hfuel : [inv.getD e.1 e.1].length + unvisitedEdges (indexUp c) {} (List.range (indexUp c).size) ≤
        1 + (indexUp c).foldl (fun acc arr => acc + arr.size) 0 := by
      rw [unvisitedEdges_empty]; simp
    have ⟨hstk, hcl⟩ := dfsSuperRoles_closed (indexUp c) _ [inv.getD e.1 e.1] {} hfuel (fun _ h => by simp at h)
    exact hcl _ (hstk _ (by simp)) _ hstep2

end CoreTBox

end Sabrina.OWL2.Interned
