import Sabrina.Semantics.SROIQD.Semantics
import Sabrina.Semantics.SROIQD.ConceptHash
import Std.Data.HashSet.Lemmas

/-!
# Interned core representation

One integer representation of a normalized problem, shared by the v2 engines. Every concept
and subconcept of the TBox gets an id whose `Node` records its shape with the ids of its
children and roles, so saturation and search walk integers instead of strings or concept
trees. Roles get ids as well.

Interning is self-verifying (as `HornCB.internExprRaw`): a hash-map hit is used only when the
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

def addConcepts : List Concept → Table → Table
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

/-- Directed reachability along an adjacency array `up`. -/
inductive UpReach (up : Array (Array Nat)) : Nat → Nat → Prop where
  | refl (x : Nat) : UpReach up x x
  | step {x y z : Nat} : y ∈ (up.getD x #[]).toList → UpReach up y z → UpReach up x z

theorem UpReach.trans {up : Array (Array Nat)} {x y z : Nat}
    (h1 : UpReach up x y) (h2 : UpReach up y z) : UpReach up x z := by
  induction h1 with
  | refl => exact h2
  | step hxy _ ih => exact .step hxy (ih h2)

def unvisitedEdges (up : Array (Array Nat)) (seen : Std.HashSet Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => if seen.contains x then acc else acc + (up.getD x #[]).size) 0

def indexUp (c : CoreTBox p) : Array (Array Nat) :=
  let nr := c.table.roles.size
  let inverse := (Array.range nr).map (inverseOf c.table)
  c.rules.foldl (init := (Array.range nr).map fun ρ => #[ρ]) fun up (a, b) =>
    let up1 := up.modify a (·.push b)
    up1.modify (inverse.getD a a) (·.push (inverse.getD b b))

end CoreTBox

end Sabrina.OWL2.Interned
