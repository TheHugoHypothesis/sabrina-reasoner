import Sabrina.Calculi.Saturation.Horn.Normalize
import Proofs.Semantics.OWL2.DirectSemantics

/-! Proofs about `Sabrina.Calculi.Saturation.Horn.Normalize`. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2

attribute [local instance] instHashableIndividual

attribute [local instance] instHashableObjectProperty_Normalize

attribute [local instance] instHashableLiteral

attribute [local instance] instHashableFacet

attribute [local instance] instHashableDataRange

attribute [local instance] instHashableClassExpr

theorem rolePath_append {dm : DatatypeMap} (i : Interpretation dm)
    (p1 p2 : List ObjectProperty) (x z : i.Object) :
    rolePath i (p1 ++ p2) x z ↔ ∃ y, rolePath i p1 x y ∧ rolePath i p2 y z := by
  induction p1 generalizing x with
  | nil =>
    simp only [List.nil_append, rolePath]
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons r rs ih =>
    simp only [List.cons_append, rolePath, ih]
    constructor
    · rintro ⟨w, hr, y, hrs, hp2⟩
      exact ⟨y, ⟨w, hr, hrs⟩, hp2⟩
    · rintro ⟨y, ⟨w, hr, hrs⟩, hp2⟩
      exact ⟨w, hr, y, hrs, hp2⟩

theorem rolePath_singleton {dm : DatatypeMap} (i : Interpretation dm)
    (r : ObjectProperty) (x y : i.Object) :
    rolePath i [r] x y ↔ objectHolds i r x y := by
  simp only [rolePath]
  exact ⟨fun ⟨_, hr, h⟩ => h ▸ hr, fun hr => ⟨y, hr, rfl⟩⟩

theorem rolePath_conversePath {dm : DatatypeMap} (i : Interpretation dm)
    (ps : List ObjectProperty) (x y : i.Object) :
    rolePath i (conversePath ps) x y ↔ rolePath i ps y x := by
  induction ps generalizing x y with
  | nil =>
    simp only [conversePath, List.map_nil, List.reverse_nil, rolePath, eq_comm]
  | cons r rs ih =>
    simp only [conversePath, List.map_cons, List.reverse_cons, rolePath_append, rolePath]
    constructor
    · rintro ⟨w, hrev, z, hr, rfl⟩
      have h1 : rolePath i rs w x := (ih x w).mp hrev
      have h2 : objectHolds i r z w := (objectHolds_converse i r w z).mp hr
      exact ⟨w, h2, h1⟩
    · rintro ⟨w, hr, hrs⟩
      have h1 : rolePath i (conversePath rs) x w := (ih x w).mpr hrs
      have h2 : objectHolds i r.converse w y := (objectHolds_converse i r w y).mpr hr
      exact ⟨w, h1, y, h2, rfl⟩

theorem invRole_even (k : Nat) : invRole (2 * k) = 2 * k + 1 := by
  unfold invRole; simp

theorem invRole_odd (k : Nat) : invRole (2 * k + 1) = 2 * k := by
  unfold invRole; simp

theorem invRole_involutive (r : Nat) : invRole (invRole r) = r := by
  unfold invRole
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (r - 1) % 2 = 0 := by omega
    simp [h, h1]; omega

theorem CBTable.exprOf_zero {t : CBTable} (hwf : t.WF) :
    t.exprOf 0 = .named thing := by
  simp [CBTable.exprOf, hwf.1]

theorem CBTable.exprOf_one {t : CBTable} (hwf : t.WF) :
    t.exprOf 1 = .named nothing := by
  simp [CBTable.exprOf, hwf.2.1]

theorem CBTable.roleOf_invRole {dm : DatatypeMap} {t : CBTable} (hwf : t.WF)
    (i : Interpretation dm) (r : Nat) (x y : i.Object) :
    rolePath i (t.roleOf (invRole r)) x y ↔ rolePath i (t.roleOf r) y x := by
  by_cases hpar : r % 2 = 0
  · let k := r / 2
    have hr : r = 2 * k := by omega
    rw [hr, invRole_even]
    by_cases hlt : 2 * k + 1 < t.roles.size
    · have hpair := hwf.2.2.2 k hlt
      have hlt0 : 2 * k < t.roles.size := by omega
      simp only [CBTable.roleOf, hpair, Array.getElem?_eq_getElem hlt0, Option.map_some,
        Option.getD_some]
      exact rolePath_conversePath i _ x y
    · have hge0 : t.roles.size ≤ 2 * k := by have := hwf.2.2.1; omega
      have hge1 : t.roles.size ≤ 2 * k + 1 := by omega
      simp only [CBTable.roleOf, Array.getElem?_eq_none hge0, Array.getElem?_eq_none hge1,
        Option.getD_none, rolePath_singleton, objectHolds]
      exact ⟨fun h => absurd h (i.bottomObjectExt x y),
             fun h => absurd h (i.bottomObjectExt y x)⟩
  · let k := r / 2
    have hr : r = 2 * k + 1 := by omega
    rw [hr, invRole_odd]
    by_cases hlt : 2 * k + 1 < t.roles.size
    · have hpair := hwf.2.2.2 k hlt
      have hlt0 : 2 * k < t.roles.size := by omega
      simp only [CBTable.roleOf, hpair, Array.getElem?_eq_getElem hlt0, Option.map_some,
        Option.getD_some]
      exact (rolePath_conversePath i _ y x).symm
    · have hge0 : t.roles.size ≤ 2 * k := by have := hwf.2.2.1; omega
      have hge1 : t.roles.size ≤ 2 * k + 1 := by omega
      simp only [CBTable.roleOf, Array.getElem?_eq_none hge0, Array.getElem?_eq_none hge1,
        Option.getD_none, rolePath_singleton, objectHolds]
      exact ⟨fun h => absurd h (i.bottomObjectExt x y),
             fun h => absurd h (i.bottomObjectExt y x)⟩

private theorem CBTable.Extends.refl (t : CBTable) : t.Extends t :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem CBTable.Extends.trans {t1 t2 t3 : CBTable}
    (h12 : t1.Extends t2) (h23 : t2.Extends t3) : t1.Extends t3 :=
  ⟨Nat.le_trans h12.1 h23.1, Nat.le_trans h12.2.1 h23.2.1,
   fun k hk => by rw [h23.2.2.1 k (Nat.lt_of_lt_of_le hk h12.1), h12.2.2.1 k hk],
   fun k hk => by rw [h23.2.2.2 k (Nat.lt_of_lt_of_le hk h12.2.1), h12.2.2.2 k hk]⟩

private theorem CBTable.Extends.exprOf_eq {t1 t2 : CBTable} (hext : t1.Extends t2)
    {c : Nat} (hc : c < t1.classes.size) : t2.exprOf c = t1.exprOf c := by
  simp [CBTable.exprOf, hext.2.2.1 c hc]

private theorem CBTable.Extends.roleOf_eq {t1 t2 : CBTable} (hext : t1.Extends t2)
    {r : Nat} (hr : r < t1.roles.size) : t2.roleOf r = t1.roleOf r := by
  simp [CBTable.roleOf, hext.2.2.2 r hr]

private theorem HornAxiom.inBounds_mono {t1 t2 : CBTable} (hext : t1.Extends t2)
    {ax : HornAxiom} (hb : ax.inBounds t1) : ax.inBounds t2 := by
  cases ax with
  | sub lhs rhs =>
    exact ⟨fun c hc => Nat.lt_of_lt_of_le (hb.1 c hc) hext.1, Nat.lt_of_lt_of_le hb.2 hext.1⟩
  | existR a r b =>
    exact ⟨Nat.lt_of_lt_of_le hb.1 hext.1, Nat.lt_of_lt_of_le hb.2.1 hext.2.1,
           Nat.lt_of_lt_of_le hb.2.2 hext.1⟩
  | existL r a b =>
    exact ⟨Nat.lt_of_lt_of_le hb.1 hext.2.1, Nat.lt_of_lt_of_le hb.2.1 hext.1,
           Nat.lt_of_lt_of_le hb.2.2 hext.1⟩
  | allR a r b =>
    exact ⟨Nat.lt_of_lt_of_le hb.1 hext.1, Nat.lt_of_lt_of_le hb.2.1 hext.2.1,
           Nat.lt_of_lt_of_le hb.2.2 hext.1⟩
  | maxOne a r b =>
    exact ⟨Nat.lt_of_lt_of_le hb.1 hext.1, Nat.lt_of_lt_of_le hb.2.1 hext.2.1,
           Nat.lt_of_lt_of_le hb.2.2 hext.1⟩
  | roleSub r s =>
    exact ⟨Nat.lt_of_lt_of_le hb.1 hext.2.1, Nat.lt_of_lt_of_le hb.2 hext.2.1⟩
  | roleChain r1 r2 s =>
    exact ⟨Nat.lt_of_lt_of_le hb.1 hext.2.1, Nat.lt_of_lt_of_le hb.2.1 hext.2.1,
           Nat.lt_of_lt_of_le hb.2.2 hext.2.1⟩
  | roleRefl r =>
    exact Nat.lt_of_lt_of_le hb hext.2.1

private theorem HornAxiom.holds_mono {dm : DatatypeMap} {t1 t2 : CBTable}
    (hext : t1.Extends t2) {i : Interpretation dm} {ax : HornAxiom}
    (hb : ax.inBounds t1) (hh : ax.holds t1 i) : ax.holds t2 i := by
  cases ax with
  | sub lhs rhs =>
    intro x hpre
    rw [hext.exprOf_eq hb.2]
    exact hh x (fun c hc => by rw [← hext.exprOf_eq (hb.1 c hc)]; exact hpre c hc)
  | existR a r b =>
    intro x ha
    rw [hext.exprOf_eq hb.1] at ha
    obtain ⟨y, hry, hyb⟩ := hh x ha
    exact ⟨y, by rw [hext.roleOf_eq hb.2.1]; exact hry, by rw [hext.exprOf_eq hb.2.2]; exact hyb⟩
  | existL r a b =>
    intro x y hry hya
    rw [hext.roleOf_eq hb.1] at hry; rw [hext.exprOf_eq hb.2.1] at hya; rw [hext.exprOf_eq hb.2.2]
    exact hh x y hry hya
  | allR a r b =>
    intro x ha y hry
    rw [hext.exprOf_eq hb.1] at ha; rw [hext.roleOf_eq hb.2.1] at hry; rw [hext.exprOf_eq hb.2.2]
    exact hh x ha y hry
  | maxOne a r b =>
    intro x ha y z hry hyb hrz hzb
    rw [hext.exprOf_eq hb.1] at ha; rw [hext.roleOf_eq hb.2.1] at hry hrz
    rw [hext.exprOf_eq hb.2.2] at hyb hzb
    exact hh x ha y z hry hyb hrz hzb
  | roleSub r s =>
    intro x y hry
    rw [hext.roleOf_eq hb.1] at hry; rw [hext.roleOf_eq hb.2]
    exact hh x y hry
  | roleChain r1 r2 s =>
    intro x y z h1 h2
    rw [hext.roleOf_eq hb.1] at h1; rw [hext.roleOf_eq hb.2.1] at h2; rw [hext.roleOf_eq hb.2.2]
    exact hh x y z h1 h2
  | roleRefl r =>
    intro x
    rw [hext.roleOf_eq hb]
    exact hh x

private theorem ExtState.valid_empty {dm : DatatypeMap} (i : Interpretation dm) :
    ExtState.empty.Valid i := by
  refine ⟨⟨rfl, rfl, by decide, ?_⟩, ?_, ?_⟩
  · intro k hk
    change 2 * k + 1 < 4 at hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> rfl
  · intro ax hax; simp [ExtState.empty] at hax
  · intro p hp
    simp only [ExtState.empty, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, rfl⟩

private theorem getElem?_push_lt {α : Type} (xs : Array α) (v : α) {k : Nat} (hk : k < xs.size) :
    (xs.push v)[k]? = xs[k]? := by
  rw [Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]

private theorem getElem?_push_eq {α : Type} (xs : Array α) (v : α) :
    (xs.push v)[xs.size]? = some v := by
  rw [Array.getElem?_push_size]

private theorem pushClass_extends (t : CBTable) (e : ClassExpr) :
    t.Extends { t with classes := t.classes.push e } := by
  refine ⟨by simp, Nat.le_refl _, ?_, fun _ _ => rfl⟩
  intro k hk
  exact getElem?_push_lt t.classes e hk

private theorem wf_zero_lt {t : CBTable} (hwf : t.WF) : 0 < t.classes.size :=
  Classical.byContradiction fun h => by
    have hle : t.classes.size ≤ 0 := Nat.le_of_not_lt h
    have h0 := hwf.1
    rw [Array.getElem?_eq_none hle] at h0
    cases h0

private theorem wf_one_lt {t : CBTable} (hwf : t.WF) : 1 < t.classes.size :=
  Classical.byContradiction fun h => by
    have hle : t.classes.size ≤ 1 := Nat.le_of_not_lt h
    have h1 := hwf.2.1
    rw [Array.getElem?_eq_none hle] at h1
    cases h1

private theorem pushClass_wf {t : CBTable} (hwf : t.WF) (e : ClassExpr) :
    ({ t with classes := t.classes.push e } : CBTable).WF := by
  have hext := pushClass_extends t e
  exact ⟨by rw [hext.2.2.1 0 (wf_zero_lt hwf), hwf.1],
         by rw [hext.2.2.1 1 (wf_one_lt hwf), hwf.2.1],
         hwf.2.2.1, hwf.2.2.2⟩

private theorem internExprRaw_spec {dm : DatatypeMap} {i : Interpretation dm}
    (e : ClassExpr) {st : ExtState} (hv : st.Valid i) :
    let res := internExprRaw e st
    res.2.Valid i ∧ st.table.Extends res.2.table ∧
    res.1 < res.2.table.classes.size ∧ res.2.table.classes[res.1]? = some e := by
  have hpush :
      let st' : ExtState := { st with
        table := { st.table with classes := st.table.classes.push e }
        exprMap := st.exprMap.insert e st.table.classes.size }
      st'.Valid i ∧ st.table.Extends st'.table ∧
      st.table.classes.size < st'.table.classes.size ∧
      st'.table.classes[st.table.classes.size]? = some e := by
    have hext := pushClass_extends st.table e
    refine ⟨⟨pushClass_wf hv.1 e, ?_, ?_⟩, hext, by simp, getElem?_push_eq st.table.classes e⟩
    · intro ax hax
      obtain ⟨hb, hh⟩ := hv.2.1 ax hax
      exact ⟨HornAxiom.inBounds_mono hext hb, HornAxiom.holds_mono hext hb hh⟩
    · intro p hp
      obtain ⟨hlt, heq⟩ := hv.2.2 p hp
      exact ⟨Nat.lt_of_lt_of_le hlt hext.1, by rw [hext.2.2.1 p.2 hlt, heq]⟩
  unfold internExprRaw
  cases hm : st.exprMap[e]? with
  | none => exact hpush
  | some id =>
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨hv, CBTable.Extends.refl _, hc.1, hc.2⟩
    · exact hpush

private theorem internExpr_spec {dm : DatatypeMap} {i : Interpretation dm}
    (e : ClassExpr) {st : ExtState} (hv : st.Valid i) :
    let res := internExpr e st
    res.2.Valid i ∧ st.table.Extends res.2.table ∧
    res.1 < res.2.table.classes.size ∧ res.2.table.classes[res.1]? = some e := by
  unfold internExpr
  have hsp := internExprRaw_spec e hv
  rcases h1 : internExprRaw e st with ⟨id, st1⟩
  rw [h1] at hsp
  dsimp only
  obtain ⟨hv1, hext1, hlt1, heq1⟩ := hsp
  cases e with
  | named iri =>
    dsimp only
    split
    · exact ⟨hv1, hext1, hlt1, heq1⟩
    · refine ⟨⟨hv1.1, hv1.2.1, ?_⟩, hext1, hlt1, heq1⟩
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hv1.2.2 p hp
      · exact ⟨hlt1, heq1⟩
  | _ => exact ⟨hv1, hext1, hlt1, heq1⟩

private theorem pushRolePair_extends (t : CBTable) (ps : List ObjectProperty) :
    t.Extends { t with roles := (t.roles.push ps).push (conversePath ps) } := by
  refine ⟨Nat.le_refl _, by simp; omega, fun _ _ => rfl, ?_⟩
  intro k hk
  have hk1 : k < (t.roles.push ps).size := by simp; omega
  rw [getElem?_push_lt _ _ hk1, getElem?_push_lt _ _ hk]

private theorem pushRolePair_wf {t : CBTable} (hwf : t.WF) (ps : List ObjectProperty) :
    ({ t with roles := (t.roles.push ps).push (conversePath ps) } : CBTable).WF := by
  have hext := pushRolePair_extends t ps
  refine ⟨hwf.1, hwf.2.1, ?_, ?_⟩
  · simp [Array.size_push]; have := hwf.2.2.1; omega
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hlt : 2 * k + 1 < t.roles.size
    · have hlt0 : 2 * k < t.roles.size := by omega
      rw [hext.2.2.2 (2 * k + 1) hlt, hext.2.2.2 (2 * k) hlt0]
      exact hwf.2.2.2 k hlt
    · have hev := hwf.2.2.1
      have h2k : 2 * k = t.roles.size := by omega
      have h2k1 : 2 * k + 1 = (t.roles.push ps).size := by simp; omega
      have hlt_p : 2 * k < (t.roles.push ps).size := by simp; omega
      rw [h2k1, getElem?_push_eq]
      rw [getElem?_push_lt _ _ hlt_p, h2k, getElem?_push_eq]
      rfl

private theorem internRolePath_spec {dm : DatatypeMap} {i : Interpretation dm}
    (ps : List ObjectProperty) {st : ExtState} (hv : st.Valid i) :
    let res := internRolePath ps st
    res.2.Valid i ∧ st.table.Extends res.2.table ∧
    res.1 < res.2.table.roles.size ∧ res.2.table.roles[res.1]? = some ps := by
  have hpush :
      let newId := st.table.roles.size
      let rev := conversePath ps
      let roles' := (st.table.roles.push ps).push rev
      let st' : ExtState :=
        { st with table := { st.table with roles := roles' },
                  roleMap := (st.roleMap.insert ps newId).insert rev (newId + 1) }
      st'.Valid i ∧ st.table.Extends st'.table ∧
      newId < st'.table.roles.size ∧ st'.table.roles[newId]? = some ps := by
    have hext := pushRolePair_extends st.table ps
    refine ⟨⟨pushRolePair_wf hv.1 ps, ?_, hv.2.2⟩, hext, by simp; omega, ?_⟩
    · intro ax hax
      obtain ⟨hb, hh⟩ := hv.2.1 ax hax
      exact ⟨HornAxiom.inBounds_mono hext hb, HornAxiom.holds_mono hext hb hh⟩
    · have hlt : st.table.roles.size < (st.table.roles.push ps).size := by simp
      rw [getElem?_push_lt _ _ hlt, getElem?_push_eq]
  unfold internRolePath
  cases hm : st.roleMap[ps]? with
  | none => exact hpush
  | some id =>
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨hv, CBTable.Extends.refl _, hc.1, hc.2⟩
    · exact hpush

private theorem internRole_spec {dm : DatatypeMap} {i : Interpretation dm}
    (r : ObjectProperty) {st : ExtState} (hv : st.Valid i) :
    let res := internRole r st
    res.2.Valid i ∧ st.table.Extends res.2.table ∧
    res.1 < res.2.table.roles.size ∧ res.2.table.roles[res.1]? = some [r] :=
  internRolePath_spec [r] hv

private theorem emitAxiom_valid {dm : DatatypeMap} {i : Interpretation dm}
    {st : ExtState} (hv : st.Valid i) {ax : HornAxiom}
    (hb : ax.inBounds st.table) (hh : ax.holds st.table i) :
    (emitAxiom ax st).Valid i := by
  refine ⟨hv.1, ?_, hv.2.2⟩
  intro ax' hax'
  simp only [emitAxiom, Array.toList_push, List.mem_append, List.mem_singleton] at hax'
  rcases hax' with h | rfl
  · exact hv.2.1 ax' h
  · exact ⟨hb, hh⟩

private theorem markNonHorn_valid {dm : DatatypeMap} {i : Interpretation dm}
    {st : ExtState} (hv : st.Valid i) : (markNonHorn st).Valid i := hv

private theorem exprOf_of_getElem? {t : CBTable} {c : Nat} {e : ClassExpr}
    (h : t.classes[c]? = some e) : t.exprOf c = e := by
  simp [CBTable.exprOf, h]

private theorem roleOf_of_getElem? {t : CBTable} {r : Nat} {ps : List ObjectProperty}
    (h : t.roles[r]? = some ps) : t.roleOf r = ps := by
  simp [CBTable.roleOf, h]

private theorem atLeast_zero {α : Type} (p : α → Prop) : AtLeast 0 p :=
  ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩

private theorem atLeast_one_iff {α : Type} (p : α → Prop) : AtLeast 1 p ↔ ∃ y, p y := by
  constructor
  · rintro ⟨xs, hlen, _, hp⟩
    cases xs with
    | nil => simp at hlen
    | cons y _ => exact ⟨y, hp y (List.mem_cons_self ..)⟩
  · rintro ⟨y, hy⟩
    exact ⟨[y], rfl, by simp, fun z hz => (List.mem_singleton.mp hz) ▸ hy⟩

private theorem atLeast_succ_exists {α : Type} {n : Nat} {p : α → Prop}
    (h : AtLeast (n + 1) p) : ∃ y, p y := by
  obtain ⟨xs, hlen, _, hp⟩ := h
  cases xs with
  | nil => simp at hlen
  | cons y _ => exact ⟨y, hp y (List.mem_cons_self ..)⟩

private theorem invRole_lt {t : CBTable} (hwf : t.WF) {r : Nat} (hr : r < t.roles.size) :
    invRole r < t.roles.size := by
  have hev := hwf.2.2.1
  unfold invRole
  by_cases h : r % 2 = 0
  · simp [h]; omega
  · simp [h]; omega

private theorem normPosBody_spec {dm : DatatypeMap} {i : Interpretation dm} :
    ∀ (e : ClassExpr) {st : ExtState}, st.Valid i →
      let res := normPosBody e st
      res.2.Valid i ∧ st.table.Extends res.2.table ∧
      (∀ id, res.1 = some id →
        id < res.2.table.classes.size ∧ res.2.table.classes[id]? = some e)
  | .named name, st, hv => by
    unfold normPosBody
    have hsp := internExpr_spec (.named name) hv
    rcases h1 : internExpr (.named name) st with ⟨id, st1⟩
    rw [h1] at hsp; dsimp only
    exact ⟨hsp.1, hsp.2.1, fun id' hid => by cases hid; exact hsp.2.2⟩
  | .intersection a b, st, hv => by
    unfold normPosBody
    have hsp1 := normPosBody_spec a hv
    rcases h1 : normPosBody a st with ⟨oa, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    have hsp2 := normPosBody_spec b hv1
    rcases h2 : normPosBody b st1 with ⟨ob, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hpos2⟩ := hsp2
    cases oa with
    | none => exact ⟨markNonHorn_valid hv2, hext1.trans hext2, fun _ h => nomatch h⟩
    | some ca =>
      cases ob with
      | none => exact ⟨markNonHorn_valid hv2, hext1.trans hext2, fun _ h => nomatch h⟩
      | some cb =>
        dsimp only
        obtain ⟨hlta, heqa⟩ := hpos1 ca rfl
        obtain ⟨hltb, heqb⟩ := hpos2 cb rfl
        have hsp3 := internExpr_spec (.intersection a b) hv2
        rcases h3 : internExpr (.intersection a b) st2 with ⟨id, st3⟩
        rw [h3] at hsp3; dsimp only
        obtain ⟨hv3, hext3, hlt3, heq3⟩ := hsp3
        have hext13 := hext2.trans hext3
        have hlta3 : ca < st3.table.classes.size := Nat.lt_of_lt_of_le hlta hext13.1
        have hltb3 : cb < st3.table.classes.size := Nat.lt_of_lt_of_le hltb hext3.1
        have heqa3 : st3.table.classes[ca]? = some a := by rw [hext13.2.2.1 ca hlta, heqa]
        have heqb3 : st3.table.classes[cb]? = some b := by rw [hext3.2.2.1 cb hltb, heqb]
        have hv4 : (emitAxiom (.sub #[ca, cb] id) st3).Valid i := by
          apply emitAxiom_valid hv3
          · refine ⟨fun c hc => ?_, hlt3⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> assumption
          · intro x hpre
            rw [exprOf_of_getElem? heq3]
            have ha' := hpre ca (by simp)
            have hb' := hpre cb (by simp)
            rw [exprOf_of_getElem? heqa3] at ha'
            rw [exprOf_of_getElem? heqb3] at hb'
            exact ⟨ha', hb'⟩
        exact ⟨hv4, (hext1.trans hext2).trans hext3, fun id' hid => by cases hid; exact ⟨hlt3, heq3⟩⟩
  | .union a b, st, hv => by
    unfold normPosBody
    have hsp1 := normPosBody_spec a hv
    rcases h1 : normPosBody a st with ⟨oa, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    have hsp2 := normPosBody_spec b hv1
    rcases h2 : normPosBody b st1 with ⟨ob, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hpos2⟩ := hsp2
    cases oa with
    | none => exact ⟨markNonHorn_valid hv2, hext1.trans hext2, fun _ h => nomatch h⟩
    | some ca =>
      cases ob with
      | none => exact ⟨markNonHorn_valid hv2, hext1.trans hext2, fun _ h => nomatch h⟩
      | some cb =>
        dsimp only
        obtain ⟨hlta, heqa⟩ := hpos1 ca rfl
        obtain ⟨hltb, heqb⟩ := hpos2 cb rfl
        have hsp3 := internExpr_spec (.union a b) hv2
        rcases h3 : internExpr (.union a b) st2 with ⟨id, st3⟩
        rw [h3] at hsp3; dsimp only
        obtain ⟨hv3, hext3, hlt3, heq3⟩ := hsp3
        have hext13 := hext2.trans hext3
        have hlta3 : ca < st3.table.classes.size := Nat.lt_of_lt_of_le hlta hext13.1
        have hltb3 : cb < st3.table.classes.size := Nat.lt_of_lt_of_le hltb hext3.1
        have heqa3 : st3.table.classes[ca]? = some a := by rw [hext13.2.2.1 ca hlta, heqa]
        have heqb3 : st3.table.classes[cb]? = some b := by rw [hext3.2.2.1 cb hltb, heqb]
        have hv4 : (emitAxiom (.sub #[ca] id) st3).Valid i := by
          apply emitAxiom_valid hv3
          · refine ⟨fun c hc => ?_, hlt3⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hlta3
          · intro x hpre
            rw [exprOf_of_getElem? heq3]
            have ha' := hpre ca (by simp)
            rw [exprOf_of_getElem? heqa3] at ha'
            exact Or.inl ha'
        have hcoupled : (emitAxiom (.sub #[cb] id) (emitAxiom (.sub #[ca] id) st3)).Valid i := by
          apply emitAxiom_valid hv4
          · refine ⟨fun c hc => ?_, hlt3⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hltb3
          · intro x hpre
            simp only [emitAxiom] at hpre ⊢
            rw [exprOf_of_getElem? heq3]
            have hb' := hpre cb (by simp)
            rw [exprOf_of_getElem? heqb3] at hb'
            exact Or.inr hb'
        exact ⟨hcoupled, (hext1.trans hext2).trans hext3, fun id' hid => by cases hid; exact ⟨hlt3, heq3⟩⟩
  | .objectSome r f, st, hv => by
    simp only [normPosBody]
    have hsp1 := normPosBody_spec f hv
    rcases h1 : normPosBody f st with ⟨of, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    cases of with
    | none => exact ⟨markNonHorn_valid hv1, hext1, fun _ h => nomatch h⟩
    | some cf =>
      dsimp only
      obtain ⟨hltf, heqf⟩ := hpos1 cf rfl
      have hsp2 := internRole_spec r hv1
      rcases h2 : internRole r st1 with ⟨rid, st2⟩
      rw [h2] at hsp2; dsimp only
      obtain ⟨hv2, hext2, hltr, heqr⟩ := hsp2
      have hsp3 := internExpr_spec (.objectSome r f) hv2
      rcases h3 : internExpr (.objectSome r f) st2 with ⟨id, st3⟩
      rw [h3] at hsp3; dsimp only
      obtain ⟨hv3, hext3, hlt3, heq3⟩ := hsp3
      have hext13 := hext2.trans hext3
      have hltf3 : cf < st3.table.classes.size := Nat.lt_of_lt_of_le hltf hext13.1
      have hltr3 : rid < st3.table.roles.size := Nat.lt_of_lt_of_le hltr hext3.2.1
      have heqf3 : st3.table.classes[cf]? = some f := by rw [hext13.2.2.1 cf hltf, heqf]
      have heqr3 : st3.table.roles[rid]? = some [r] := by rw [hext3.2.2.2 rid hltr, heqr]
      have hv4 : (emitAxiom (.existL rid cf id) st3).Valid i := by
        apply emitAxiom_valid hv3
        · exact ⟨hltr3, hltf3, hlt3⟩
        · intro x y hry hyf
          rw [roleOf_of_getElem? heqr3, rolePath_singleton] at hry
          rw [exprOf_of_getElem? heqf3] at hyf
          rw [exprOf_of_getElem? heq3]
          exact ⟨y, hry, hyf⟩
      exact ⟨hv4, (hext1.trans hext2).trans hext3, fun id' hid => by cases hid; exact ⟨hlt3, heq3⟩⟩
  | .objectMin 0 r f, st, hv => by
    simp only [normPosBody]
    have hsp1 := internExpr_spec (.objectMin 0 r f) hv
    rcases h1 : internExpr (.objectMin 0 r f) st with ⟨id, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hlt1, heq1⟩ := hsp1
    have hv2 : (emitAxiom (.sub #[0] id) st1).Valid i := by
      apply emitAxiom_valid hv1
      · refine ⟨fun c hc => ?_, hlt1⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact wf_zero_lt hv1.1
      · intro x _
        rw [exprOf_of_getElem? heq1]
        exact atLeast_zero _
    exact ⟨hv2, hext1, fun id' hid => by cases hid; exact ⟨hlt1, heq1⟩⟩
  | .objectMin 1 r f, st, hv => by
    simp only [normPosBody]
    have hsp1 := normPosBody_spec f hv
    rcases h1 : normPosBody f st with ⟨of, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    cases of with
    | none => exact ⟨markNonHorn_valid hv1, hext1, fun _ h => nomatch h⟩
    | some cf =>
      dsimp only
      obtain ⟨hltf, heqf⟩ := hpos1 cf rfl
      have hsp2 := internRole_spec r hv1
      rcases h2 : internRole r st1 with ⟨rid, st2⟩
      rw [h2] at hsp2; dsimp only
      obtain ⟨hv2, hext2, hltr, heqr⟩ := hsp2
      have hsp3 := internExpr_spec (.objectMin 1 r f) hv2
      rcases h3 : internExpr (.objectMin 1 r f) st2 with ⟨id, st3⟩
      rw [h3] at hsp3; dsimp only
      obtain ⟨hv3, hext3, hlt3, heq3⟩ := hsp3
      have hext13 := hext2.trans hext3
      have hltf3 : cf < st3.table.classes.size := Nat.lt_of_lt_of_le hltf hext13.1
      have hltr3 : rid < st3.table.roles.size := Nat.lt_of_lt_of_le hltr hext3.2.1
      have heqf3 : st3.table.classes[cf]? = some f := by rw [hext13.2.2.1 cf hltf, heqf]
      have heqr3 : st3.table.roles[rid]? = some [r] := by rw [hext3.2.2.2 rid hltr, heqr]
      have hv4 : (emitAxiom (.existL rid cf id) st3).Valid i := by
        apply emitAxiom_valid hv3
        · exact ⟨hltr3, hltf3, hlt3⟩
        · intro x y hry hyf
          rw [roleOf_of_getElem? heqr3, rolePath_singleton] at hry
          rw [exprOf_of_getElem? heqf3] at hyf
          rw [exprOf_of_getElem? heq3]
          exact (atLeast_one_iff _).mpr ⟨y, hry, hyf⟩
      exact ⟨hv4, (hext1.trans hext2).trans hext3, fun id' hid => by cases hid; exact ⟨hlt3, heq3⟩⟩
  | .objectMin (_ + 2) _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .complement _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .oneOf _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .objectAll _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .objectValue _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .objectSelf _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .objectMax _ _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .objectExact _ _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .dataSome _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .dataAll _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .dataValue _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .dataMin _ _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .dataMax _ _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩
  | .dataExact _ _ _, _, hv => ⟨markNonHorn_valid hv, CBTable.Extends.refl _, fun _ h => nomatch h⟩

/-- Shared proof helper for `.union (.complement a') b` / `.union a (.complement b')`. -/
private theorem hornUnionNeg_helper {dm : DatatypeMap} {i : Interpretation dm}
    {lhs : Nat} {negBody other : ClassExpr} {st : ExtState}
    (hv : st.Valid i) (hlhs : lhs < st.table.classes.size)
    (hstep : ∀ x, classHolds i x (st.table.exprOf lhs) → classHolds i x negBody → classHolds i x other)
    (ihOther : ∀ (l : Nat) {s : ExtState}, s.Valid i → l < s.table.classes.size →
      (∀ x, classHolds i x (s.table.exprOf l) → classHolds i x other) →
      (normHornHead l other s).Valid i ∧ s.table.Extends (normHornHead l other s).table) :
    let (oa, st1) := normPosBody negBody st
    let res := match oa with
      | some ca =>
        let lhsExpr := st1.table.exprOf lhs
        let (conjId, st2) := internExpr (.intersection lhsExpr negBody) st1
        let st3 := emitAxiom (.sub #[lhs, ca] conjId) st2
        normHornHead conjId other st3
      | none => markNonHorn st1
    res.Valid i ∧ st.table.Extends res.table := by
  have hsp1 := normPosBody_spec negBody hv
  rcases h1 : normPosBody negBody st with ⟨oa, st1⟩
  rw [h1] at hsp1; dsimp only
  obtain ⟨hv1, hext1, hpos1⟩ := hsp1
  cases oa with
  | none => exact ⟨markNonHorn_valid hv1, hext1⟩
  | some ca =>
    dsimp only
    obtain ⟨hlta, heqa⟩ := hpos1 ca rfl
    let lhsExpr := st1.table.exprOf lhs
    have hsp2 := internExpr_spec (.intersection lhsExpr negBody) hv1
    rcases h2 : internExpr (.intersection lhsExpr negBody) st1 with ⟨conjId, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltc, heqc⟩ := hsp2
    have hlhs1 : lhs < st1.table.classes.size := Nat.lt_of_lt_of_le hlhs hext1.1
    have hlhs2 : lhs < st2.table.classes.size := Nat.lt_of_lt_of_le hlhs1 hext2.1
    have hlta2 : ca < st2.table.classes.size := Nat.lt_of_lt_of_le hlta hext2.1
    have heqa2 : st2.table.classes[ca]? = some negBody := by rw [hext2.2.2.1 ca hlta, heqa]
    have hv3 : (emitAxiom (.sub #[lhs, ca] conjId) st2).Valid i := by
      apply emitAxiom_valid hv2
      · refine ⟨fun c hc => ?_, hltc⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> assumption
      · intro x hpre
        rw [exprOf_of_getElem? heqc]
        have h1' := hpre lhs (by simp)
        have h2' := hpre ca (by simp)
        rw [hext2.exprOf_eq hlhs1] at h1'
        rw [exprOf_of_getElem? heqa2] at h2'
        exact ⟨h1', h2'⟩
    have hentO : ∀ x, classHolds i x ((emitAxiom (.sub #[lhs, ca] conjId) st2).table.exprOf conjId) →
        classHolds i x other := by
      intro x hx
      simp only [emitAxiom, exprOf_of_getElem? heqc] at hx
      obtain ⟨hlx, hnx⟩ := hx
      have heql : lhsExpr = st.table.exprOf lhs := hext1.exprOf_eq hlhs
      rw [heql] at hlx
      exact hstep x hlx hnx
    obtain ⟨hv4, hext4⟩ := ihOther conjId hv3 hltc hentO
    exact ⟨hv4, (hext1.trans hext2).trans hext4⟩

private theorem normHornHead_spec {dm : DatatypeMap} {i : Interpretation dm} :
    ∀ (rhs : ClassExpr) (lhs : Nat) {st : ExtState},
      st.Valid i →
      lhs < st.table.classes.size →
      (∀ x, classHolds i x (st.table.exprOf lhs) → classHolds i x rhs) →
      let st' := normHornHead lhs rhs st
      st'.Valid i ∧ st.table.Extends st'.table
  | .named name, lhs, st, hv, hlhs, hent => by
    unfold normHornHead
    have hsp1 := internExpr_spec (.named name) hv
    rcases h1 : internExpr (.named name) st with ⟨rhsId, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hlt1, heq1⟩ := hsp1
    split
    · exact ⟨hv1, hext1⟩
    · have hlhs1 : lhs < st1.table.classes.size := Nat.lt_of_lt_of_le hlhs hext1.1
      have hv2 : (emitAxiom (.sub #[lhs] rhsId) st1).Valid i := by
        apply emitAxiom_valid hv1
        · refine ⟨fun c hc => ?_, hlt1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hlhs1
        · intro x hpre
          rw [exprOf_of_getElem? heq1]
          have h1' := hpre lhs (by simp)
          rw [hext1.exprOf_eq hlhs] at h1'
          exact hent x h1'
      exact ⟨hv2, hext1⟩
  | .intersection a b, lhs, st, hv, hlhs, hent => by
    unfold normHornHead
    obtain ⟨hv1, hext1⟩ := normHornHead_spec a lhs hv hlhs (fun x hx => (hent x hx).1)
    have hlhs1 : lhs < (normHornHead lhs a st).table.classes.size := Nat.lt_of_lt_of_le hlhs hext1.1
    obtain ⟨hv2, hext2⟩ := normHornHead_spec b lhs hv1 hlhs1 (fun x hx => by
      rw [hext1.exprOf_eq hlhs] at hx; exact (hent x hx).2)
    exact ⟨hv2, hext1.trans hext2⟩
  | .objectSome r f, lhs, st, hv, hlhs, hent => by
    unfold normHornHead
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hltr, heqr⟩ := hsp1
    have hsp2 := internExpr_spec f hv1
    rcases h2 : internExpr f st1 with ⟨cf, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltf, heqf⟩ := hsp2
    have hext12 := hext1.trans hext2
    have hlhs2 : lhs < st2.table.classes.size := Nat.lt_of_lt_of_le hlhs hext12.1
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (emitAxiom (.existR lhs rid cf) st2).Valid i := by
      apply emitAxiom_valid hv2
      · exact ⟨hlhs2, hltr2, hltf⟩
      · intro x hx
        rw [hext12.exprOf_eq hlhs] at hx
        obtain ⟨y, hry, hyf⟩ := hent x hx
        exact ⟨y, by rw [roleOf_of_getElem? heqr2, rolePath_singleton]; exact hry,
                  by rw [exprOf_of_getElem? heqf]; exact hyf⟩
    obtain ⟨hv4, hext4⟩ := normHornHead_spec f cf hv3 hltf (fun x hx => by
      simpa [emitAxiom, exprOf_of_getElem? heqf] using hx)
    exact ⟨hv4, hext12.trans hext4⟩
  | .objectMin 0 _ _, _, _, hv, _, _ => ⟨hv, CBTable.Extends.refl _⟩
  | .objectMin (k + 1) r f, lhs, st, hv, hlhs, hent => by
    simp only [normHornHead]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hltr, heqr⟩ := hsp1
    have hsp2 := internExpr_spec f hv1
    rcases h2 : internExpr f st1 with ⟨cf, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltf, heqf⟩ := hsp2
    have hext12 := hext1.trans hext2
    have hlhs2 : lhs < st2.table.classes.size := Nat.lt_of_lt_of_le hlhs hext12.1
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (emitAxiom (.existR lhs rid cf) st2).Valid i := by
      apply emitAxiom_valid hv2
      · exact ⟨hlhs2, hltr2, hltf⟩
      · intro x hx
        rw [hext12.exprOf_eq hlhs] at hx
        obtain ⟨y, hry, hyf⟩ := atLeast_succ_exists (hent x hx)
        exact ⟨y, by rw [roleOf_of_getElem? heqr2, rolePath_singleton]; exact hry,
                  by rw [exprOf_of_getElem? heqf]; exact hyf⟩
    let st3 := emitAxiom (.existR lhs rid cf) st2
    let st4 := if k == 0 then st3 else markNonHorn st3
    have hv4 : st4.Valid i := by
      dsimp only [st4]
      split
      · exact hv3
      · exact markNonHorn_valid hv3
    have htbl4 : st4.table = st2.table := by
      dsimp only [st4, st3]
      split <;> rfl
    obtain ⟨hcoupled, hext5⟩ := normHornHead_spec f cf hv4 (htbl4 ▸ hltf) (fun x hx => by
      rw [htbl4, exprOf_of_getElem? heqf] at hx; exact hx)
    rw [htbl4] at hext5
    exact ⟨hcoupled, hext12.trans hext5⟩
  | .objectAll r f, lhs, st, hv, hlhs, hent => by
    simp only [normHornHead]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hltr, heqr⟩ := hsp1
    have hsp2 := internExpr_spec f hv1
    rcases h2 : internExpr f st1 with ⟨cf, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltf, heqf⟩ := hsp2
    have hext12 := hext1.trans hext2
    have hlhs2 : lhs < st2.table.classes.size := Nat.lt_of_lt_of_le hlhs hext12.1
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (emitAxiom (.allR lhs rid cf) st2).Valid i := by
      apply emitAxiom_valid hv2
      · exact ⟨hlhs2, hltr2, hltf⟩
      · intro x hx y hry
        rw [hext12.exprOf_eq hlhs] at hx
        rw [roleOf_of_getElem? heqr2, rolePath_singleton] at hry
        rw [exprOf_of_getElem? heqf]
        exact hent x hx y hry
    obtain ⟨hv4, hext4⟩ := normHornHead_spec f cf hv3 hltf (fun x hx => by
      simpa [emitAxiom, exprOf_of_getElem? heqf] using hx)
    exact ⟨hv4, hext12.trans hext4⟩
  | .complement body, lhs, st, hv, hlhs, hent => by
    simp only [normHornHead]
    have hsp1 := normPosBody_spec body hv
    rcases h1 : normPosBody body st with ⟨ob, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    cases ob with
    | none => exact ⟨markNonHorn_valid hv1, hext1⟩
    | some cb =>
      dsimp only
      obtain ⟨hltb, heqb⟩ := hpos1 cb rfl
      have hlhs1 : lhs < st1.table.classes.size := Nat.lt_of_lt_of_le hlhs hext1.1
      have hv2 : (emitAxiom (.sub #[lhs, cb] 1) st1).Valid i := by
        apply emitAxiom_valid hv1
        · refine ⟨fun c hc => ?_, wf_one_lt hv1.1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption
        · intro x hpre
          have h1' := hpre lhs (by simp)
          have h2' := hpre cb (by simp)
          rw [hext1.exprOf_eq hlhs] at h1'
          rw [exprOf_of_getElem? heqb] at h2'
          exact absurd h2' (hent x h1')
      exact ⟨hv2, hext1⟩
  | .objectMax 0 r f, lhs, st, hv, hlhs, hent => by
    simp only [normHornHead]
    have hsp1 := normPosBody_spec f hv
    rcases h1 : normPosBody f st with ⟨ob, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    cases ob with
    | none => exact ⟨markNonHorn_valid hv1, hext1⟩
    | some cf =>
      dsimp only
      obtain ⟨hltf, heqf⟩ := hpos1 cf rfl
      have hsp2 := internRole_spec r hv1
      rcases h2 : internRole r st1 with ⟨rid, st2⟩
      rw [h2] at hsp2; dsimp only
      obtain ⟨hv2, hext2, hltr, heqr⟩ := hsp2
      have hsp3 := internExpr_spec (.complement f) hv2
      rcases h3 : internExpr (.complement f) st2 with ⟨cNotF, st3⟩
      rw [h3] at hsp3; dsimp only
      obtain ⟨hv3, hext3, hltc, heqc⟩ := hsp3
      have hext13 := (hext1.trans hext2).trans hext3
      have hext23 := hext2.trans hext3
      have hlhs3 : lhs < st3.table.classes.size := Nat.lt_of_lt_of_le hlhs hext13.1
      have hltf3 : cf < st3.table.classes.size := Nat.lt_of_lt_of_le hltf hext23.1
      have hltr3 : rid < st3.table.roles.size := Nat.lt_of_lt_of_le hltr hext3.2.1
      have heqr3 : st3.table.roles[rid]? = some [r] := by rw [hext3.2.2.2 rid hltr, heqr]
      have heqf3 : st3.table.classes[cf]? = some f := by rw [hext23.2.2.1 cf hltf, heqf]
      have hv4 : (emitAxiom (.allR lhs rid cNotF) st3).Valid i := by
        apply emitAxiom_valid hv3
        · exact ⟨hlhs3, hltr3, hltc⟩
        · intro x hx y hry
          rw [hext13.exprOf_eq hlhs] at hx
          rw [roleOf_of_getElem? heqr3, rolePath_singleton] at hry
          rw [exprOf_of_getElem? heqc]
          intro hyf
          exact hent x hx ((atLeast_one_iff _).mpr ⟨y, hry, hyf⟩)
      have hcoupled : (emitAxiom (.sub #[cNotF, cf] 1) (emitAxiom (.allR lhs rid cNotF) st3)).Valid i := by
        apply emitAxiom_valid hv4
        · refine ⟨fun c hc => ?_, wf_one_lt hv3.1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> assumption
        · intro x hpre
          have h1' := hpre cNotF (by simp)
          have h2' := hpre cf (by simp)
          simp only [emitAxiom] at h1' h2' ⊢
          rw [exprOf_of_getElem? heqc] at h1'
          rw [exprOf_of_getElem? heqf3] at h2'
          exact absurd h2' h1'
      exact ⟨hcoupled, hext13⟩
  | .objectMax 1 r f, lhs, st, hv, hlhs, hent => by
    simp only [normHornHead]
    have hsp1 := normPosBody_spec f hv
    rcases h1 : normPosBody f st with ⟨ob, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hpos1⟩ := hsp1
    cases ob with
    | none => exact ⟨markNonHorn_valid hv1, hext1⟩
    | some cf =>
      dsimp only
      obtain ⟨hltf, heqf⟩ := hpos1 cf rfl
      have hsp2 := internRole_spec r hv1
      rcases h2 : internRole r st1 with ⟨rid, st2⟩
      rw [h2] at hsp2; dsimp only
      obtain ⟨hv2, hext2, hltr, heqr⟩ := hsp2
      have hext12 := hext1.trans hext2
      have hlhs2 : lhs < st2.table.classes.size := Nat.lt_of_lt_of_le hlhs hext12.1
      have hltf2 : cf < st2.table.classes.size := Nat.lt_of_lt_of_le hltf hext2.1
      have heqf2 : st2.table.classes[cf]? = some f := by rw [hext2.2.2.1 cf hltf, heqf]
      have hv3 : (emitAxiom (.maxOne lhs rid cf) st2).Valid i := by
        apply emitAxiom_valid hv2
        · exact ⟨hlhs2, hltr, hltf2⟩
        · intro x hx y z hry hyf hrz hzf
          rw [hext12.exprOf_eq hlhs] at hx
          rw [roleOf_of_getElem? heqr, rolePath_singleton] at hry hrz
          rw [exprOf_of_getElem? heqf2] at hyf hzf
          exact (atMostOne_iff _).mp (hent x hx) y z ⟨hry, hyf⟩ ⟨hrz, hzf⟩
      exact ⟨hv3, hext12⟩
  | .objectMax (_ + 2) _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .objectExact 1 r f, lhs, st, hv, hlhs, hent => by
    simp only [normHornHead]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hltr, heqr⟩ := hsp1
    have hsp2 := internExpr_spec f hv1
    rcases h2 : internExpr f st1 with ⟨cf, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltf, heqf⟩ := hsp2
    have hext12 := hext1.trans hext2
    have hlhs2 : lhs < st2.table.classes.size := Nat.lt_of_lt_of_le hlhs hext12.1
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (emitAxiom (.existR lhs rid cf) st2).Valid i := by
      apply emitAxiom_valid hv2
      · exact ⟨hlhs2, hltr2, hltf⟩
      · intro x hx
        rw [hext12.exprOf_eq hlhs] at hx
        obtain ⟨y, hry, hyf⟩ := (atLeast_one_iff _).mp (hent x hx).1
        exact ⟨y, by rw [roleOf_of_getElem? heqr2, rolePath_singleton]; exact hry,
                  by rw [exprOf_of_getElem? heqf]; exact hyf⟩
    obtain ⟨hv4, hext4⟩ := normHornHead_spec f cf hv3 hltf (fun x hx => by
      simpa [emitAxiom, exprOf_of_getElem? heqf] using hx)
    have hsp5 := normPosBody_spec f hv4
    rcases h5 : normPosBody f (normHornHead cf f (emitAxiom (.existR lhs rid cf) st2)) with ⟨ob, st5⟩
    rw [h5] at hsp5; dsimp only
    obtain ⟨hcoupled, hext5, hpos5⟩ := hsp5
    have hext15 := (hext12.trans hext4).trans hext5
    cases ob with
    | none => exact ⟨markNonHorn_valid hcoupled, hext15⟩
    | some cfPos =>
      dsimp only
      obtain ⟨hltp, heqp⟩ := hpos5 cfPos rfl
      have hext25 := (hext2.trans hext4).trans hext5
      have hlhs5 : lhs < st5.table.classes.size := Nat.lt_of_lt_of_le hlhs hext15.1
      have hltr5 : rid < st5.table.roles.size := Nat.lt_of_lt_of_le hltr hext25.2.1
      have heqr5 : st5.table.roles[rid]? = some [r] := by rw [hext25.2.2.2 rid hltr, heqr]
      have hv6 : (emitAxiom (.maxOne lhs rid cfPos) st5).Valid i := by
        apply emitAxiom_valid hcoupled
        · exact ⟨hlhs5, hltr5, hltp⟩
        · intro x hx y z hry hyf hrz hzf
          rw [hext15.exprOf_eq hlhs] at hx
          rw [roleOf_of_getElem? heqr5, rolePath_singleton] at hry hrz
          rw [exprOf_of_getElem? heqp] at hyf hzf
          exact (atMostOne_iff _).mp (hent x hx).2 y z ⟨hry, hyf⟩ ⟨hrz, hzf⟩
      exact ⟨hv6, hext15⟩
  | .objectExact 0 _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .objectExact (_ + 2) _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .union a b, lhs, st, hv, hlhs, hent => by
    cases a with
    | complement a' =>
      exact hornUnionNeg_helper hv hlhs
        (fun x hl ha => (hent x hl).elim (fun hna => absurd ha hna) id)
        (fun l {s} hvs hls h => normHornHead_spec b l hvs hls h)
    | _ =>
      cases b with
      | complement b' =>
        exact hornUnionNeg_helper hv hlhs
          (fun x hl hb => (hent x hl).elim id (fun hnb => absurd hb hnb))
          (fun l {s} hvs hls h => normHornHead_spec _ l hvs hls h)
      | _ => exact ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .oneOf _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .objectValue _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .objectSelf _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .dataSome _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .dataAll _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .dataValue _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .dataMin _ _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .dataMax _ _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩
  | .dataExact _ _ _, _, _, hv, _, _ => ⟨markNonHorn_valid hv, CBTable.Extends.refl _⟩

private theorem addSubClass_valid {dm : DatatypeMap} {i : Interpretation dm}
    {a b : ClassExpr} {st : ExtState} (hv : st.Valid i)
    (hsub : ∀ x, classHolds i x a → classHolds i x b) :
    (addSubClass a b st).Valid i := by
  unfold addSubClass
  have hsp1 := normPosBody_spec a hv
  rcases h1 : normPosBody a st with ⟨oa, st1⟩
  rw [h1] at hsp1; dsimp only
  obtain ⟨hv1, _, hpos1⟩ := hsp1
  cases oa with
  | none => exact markNonHorn_valid hv1
  | some ca =>
    dsimp only
    obtain ⟨hlta, heqa⟩ := hpos1 ca rfl
    refine (normHornHead_spec b ca hv1 hlta ?_).1
    intro x hx
    rw [exprOf_of_getElem? heqa] at hx
    exact hsub x hx

private theorem addDisjointPair_valid {dm : DatatypeMap} {i : Interpretation dm}
    {a b : ClassExpr} {st : ExtState} (hv : st.Valid i)
    (hdisj : ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) :
    (addDisjointPair a b st).Valid i := by
  unfold addDisjointPair
  have hsp1 := normPosBody_spec a hv
  rcases h1 : normPosBody a st with ⟨oa, st1⟩
  rw [h1] at hsp1; dsimp only
  obtain ⟨hv1, _, hpos1⟩ := hsp1
  have hsp2 := normPosBody_spec b hv1
  rcases h2 : normPosBody b st1 with ⟨ob, st2⟩
  rw [h2] at hsp2; dsimp only
  obtain ⟨hv2, hext2, hpos2⟩ := hsp2
  cases oa with
  | none => exact markNonHorn_valid hv2
  | some ca =>
    cases ob with
    | none => exact markNonHorn_valid hv2
    | some cb =>
      dsimp only
      obtain ⟨hlta, heqa⟩ := hpos1 ca rfl
      obtain ⟨hltb, heqb⟩ := hpos2 cb rfl
      have hlta2 : ca < st2.table.classes.size := Nat.lt_of_lt_of_le hlta hext2.1
      have heqa2 : st2.table.classes[ca]? = some a := by rw [hext2.2.2.1 ca hlta, heqa]
      apply emitAxiom_valid hv2
      · refine ⟨fun c hc => ?_, wf_one_lt hv2.1⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> assumption
      · intro x hpre
        have h1' := hpre ca (by simp)
        have h2' := hpre cb (by simp)
        rw [exprOf_of_getElem? heqa2] at h1'
        rw [exprOf_of_getElem? heqb] at h2'
        exact absurd ⟨h1', h2'⟩ (hdisj x)

private theorem addDisjointList_valid {dm : DatatypeMap} {i : Interpretation dm} :
    ∀ {cs : List ClassExpr} {st : ExtState}, st.Valid i →
      cs.Pairwise (fun a b => ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) →
      (addDisjointList cs st).Valid i
  | [], _, hv, _ => hv
  | a :: rest, st, hv, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hfold : ∀ (bs : List ClassExpr) (s : ExtState), s.Valid i →
        (∀ b ∈ bs, ∀ x, ¬ (classHolds i x a ∧ classHolds i x b)) →
        (bs.foldl (fun acc b => addDisjointPair a b acc) s).Valid i := by
      intro bs
      induction bs with
      | nil => intro s hs _; exact hs
      | cons b bs' ih =>
        intro s hs hdisj
        exact ih _ (addDisjointPair_valid hs (hdisj b (List.mem_cons_self ..)))
          (fun b' hb' => hdisj b' (List.mem_cons_of_mem _ hb'))
    exact addDisjointList_valid (cs := rest) (st := rest.foldl (fun acc b => addDisjointPair a b acc) st)
      (hfold rest st hv hhead) htail

private theorem addRoleSubWithInv_valid {dm : DatatypeMap} {i : Interpretation dm}
    {r s : Nat} {st : ExtState} (hv : st.Valid i)
    (hr : r < st.table.roles.size) (hs : s < st.table.roles.size)
    (hsub : ∀ x y, rolePath i (st.table.roleOf r) x y → rolePath i (st.table.roleOf s) x y) :
    (addRoleSubWithInv r s st).Valid i := by
  have hv1 : (emitAxiom (.roleSub r s) st).Valid i :=
    emitAxiom_valid hv ⟨hr, hs⟩ hsub
  apply emitAxiom_valid hv1
  · exact ⟨invRole_lt hv.1 hr, invRole_lt hv.1 hs⟩
  · intro x y hxy
    have h1 := (CBTable.roleOf_invRole hv.1 i r x y).mp hxy
    exact (CBTable.roleOf_invRole hv.1 i s x y).mpr (hsub y x h1)

private theorem addRoleChainWithInv_valid {dm : DatatypeMap} {i : Interpretation dm}
    {r1 r2 s : Nat} {st : ExtState} (hv : st.Valid i)
    (h1 : r1 < st.table.roles.size) (h2 : r2 < st.table.roles.size) (hs : s < st.table.roles.size)
    (hch : ∀ x y z, rolePath i (st.table.roleOf r1) x y → rolePath i (st.table.roleOf r2) y z →
      rolePath i (st.table.roleOf s) x z) :
    (addRoleChainWithInv r1 r2 s st).Valid i := by
  have hv1 : (emitAxiom (.roleChain r1 r2 s) st).Valid i :=
    emitAxiom_valid hv ⟨h1, h2, hs⟩ hch
  apply emitAxiom_valid hv1
  · exact ⟨invRole_lt hv.1 h2, invRole_lt hv.1 h1, invRole_lt hv.1 hs⟩
  · intro x y z hxy hyz
    have hxy' := (CBTable.roleOf_invRole hv.1 i r2 x y).mp hxy
    have hyz' := (CBTable.roleOf_invRole hv.1 i r1 y z).mp hyz
    exact (CBTable.roleOf_invRole hv.1 i s x z).mpr (hch z y x hyz' hxy')

private theorem binarizeChain_spec {dm : DatatypeMap} {i : Interpretation dm} :
    ∀ (rest : List ObjectProperty) (curId : Nat) (curPath : List ObjectProperty) {st : ExtState},
      st.Valid i →
      curId < st.table.roles.size →
      st.table.roles[curId]? = some curPath →
      let res := binarizeChain curId curPath rest st
      res.2.Valid i ∧ st.table.Extends res.2.table ∧
      res.1 < res.2.table.roles.size ∧ res.2.table.roles[res.1]? = some (curPath ++ rest)
  | [], curId, curPath, st, hv, hlt, heq => by
    simp only [binarizeChain, List.append_nil]
    exact ⟨hv, CBTable.Extends.refl _, hlt, heq⟩
  | r :: rest, curId, curPath, st, hv, hlt, heq => by
    unfold binarizeChain
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, hext1, hltr, heqr⟩ := hsp1
    have hsp2 := internRolePath_spec (curPath ++ [r]) hv1
    rcases h2 : internRolePath (curPath ++ [r]) st1 with ⟨nextId, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltn, heqn⟩ := hsp2
    have hext12 := hext1.trans hext2
    have hcur2 : curId < st2.table.roles.size := Nat.lt_of_lt_of_le hlt hext12.2.1
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have hcurEq2 : st2.table.roles[curId]? = some curPath := by rw [hext12.2.2.2 curId hlt, heq]
    have hrEq2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (addRoleChainWithInv curId rid nextId st2).Valid i := by
      apply addRoleChainWithInv_valid hv2 hcur2 hltr2 hltn
      intro x y z h1' h2'
      rw [roleOf_of_getElem? hcurEq2] at h1'
      rw [roleOf_of_getElem? hrEq2] at h2'
      rw [roleOf_of_getElem? heqn, rolePath_append]
      exact ⟨y, h1', h2'⟩
    have hsp4 := binarizeChain_spec rest nextId (curPath ++ [r]) hv3 hltn heqn
    have hpath : curPath ++ [r] ++ rest = curPath ++ (r :: rest) := by simp
    rw [hpath] at hsp4
    exact ⟨hsp4.1, hext12.trans hsp4.2.1, hsp4.2.2⟩

private theorem addEquivClassesCycle_valid {dm : DatatypeMap} {i : Interpretation dm}
    {cs : List ClassExpr} {st : ExtState} (hv : st.Valid i)
    (heq : ∀ a ∈ cs, ∀ b ∈ cs, ∀ x, classHolds i x a ↔ classHolds i x b) :
    (addEquivClassesCycle cs st).Valid i := by
  cases cs with
  | nil => exact hv
  | cons c0 rest =>
    cases rest with
    | nil => exact hv
    | cons c1 tl =>
      unfold addEquivClassesCycle
      have hgo : ∀ (ls : List ClassExpr) (prev : ClassExpr) (s : ExtState),
          s.Valid i → prev ∈ c0 :: c1 :: tl → (∀ c ∈ ls, c ∈ c0 :: c1 :: tl) →
          (addEquivClassesCycle.go c0 prev ls s).Valid i := by
        intro ls
        induction ls with
        | nil =>
          intro prev s hs hprev _
          exact addSubClass_valid hs (fun x hx => (heq prev hprev c0 (List.mem_cons_self ..) x).mp hx)
        | cons nxt ls' ih =>
          intro prev s hs hprev hls
          have hnxt : nxt ∈ c0 :: c1 :: tl := hls nxt (List.mem_cons_self ..)
          have hs' := addSubClass_valid hs (fun x hx => (heq prev hprev nxt hnxt x).mp hx)
          exact ih nxt (addSubClass prev nxt s) hs' hnxt (fun c hc => hls c (List.mem_cons_of_mem _ hc))
      exact hgo (c1 :: tl) c0 st hv (List.mem_cons_self ..) (fun c hc => List.mem_cons_of_mem _ hc)

private theorem addRolePair_valid {dm : DatatypeMap} {i : Interpretation dm}
    {p q : ObjectProperty} {st : ExtState} (hv : st.Valid i)
    (hpq : ∀ x y, objectHolds i p x y → objectHolds i q x y) :
    (addRolePair p q st).Valid i := by
  unfold addRolePair
  have hsp1 := internRole_spec p hv
  rcases h1 : internRole p st with ⟨pId, s1⟩
  rw [h1] at hsp1; dsimp only
  obtain ⟨hv1, _, hlt1, heq1⟩ := hsp1
  have hsp2 := internRole_spec q hv1
  rcases h2 : internRole q s1 with ⟨qId, s2⟩
  rw [h2] at hsp2; dsimp only
  obtain ⟨hv2, hext2, hlt2, heq2⟩ := hsp2
  have hlt12 : pId < s2.table.roles.size := Nat.lt_of_lt_of_le hlt1 hext2.2.1
  have heq12 : s2.table.roles[pId]? = some [p] := by rw [hext2.2.2.2 pId hlt1, heq1]
  apply addRoleSubWithInv_valid hv2 hlt12 hlt2
  intro x y hxy
  rw [roleOf_of_getElem? heq12, rolePath_singleton] at hxy
  rw [roleOf_of_getElem? heq2, rolePath_singleton]
  exact hpq x y hxy

private theorem addEquivRolesCycle_valid {dm : DatatypeMap} {i : Interpretation dm}
    {rs : List ObjectProperty} {st : ExtState} (hv : st.Valid i)
    (heq : ∀ r ∈ rs, ∀ s ∈ rs, ∀ x y, objectHolds i r x y ↔ objectHolds i s x y) :
    (addEquivRolesCycle rs st).Valid i := by
  cases rs with
  | nil => exact hv
  | cons r0 rest =>
    cases rest with
    | nil => exact hv
    | cons r1 tl =>
      unfold addEquivRolesCycle
      have hgo : ∀ (ls : List ObjectProperty) (prev : ObjectProperty) (s : ExtState),
          s.Valid i → prev ∈ r0 :: r1 :: tl → (∀ r ∈ ls, r ∈ r0 :: r1 :: tl) →
          (addEquivRolesCycle.go r0 prev ls s).Valid i := by
        intro ls
        induction ls with
        | nil =>
          intro prev s hs hprev _
          exact addRolePair_valid hs (fun x y h => (heq prev hprev r0 (List.mem_cons_self ..) x y).mp h)
        | cons nxt ls' ih =>
          intro prev s hs hprev hls
          have hnxt : nxt ∈ r0 :: r1 :: tl := hls nxt (List.mem_cons_self ..)
          have hs' := addRolePair_valid hs (fun x y h => (heq prev hprev nxt hnxt x y).mp h)
          exact ih nxt (addRolePair prev nxt s) hs' hnxt (fun r hr => hls r (List.mem_cons_of_mem _ hr))
      exact hgo (r1 :: tl) r0 st hv (List.mem_cons_self ..) (fun r hr => List.mem_cons_of_mem _ hr)

private theorem extractAxiom_valid {dm : DatatypeMap} {i : Interpretation dm}
    {ax : Axiom} {st : ExtState} (hv : st.Valid i) (hax : axiomHolds i ax) :
    (extractAxiom ax st).Valid i := by
  cases ax with
  | subClassOf a b => exact addSubClass_valid hv hax
  | equivalentClasses cs => exact addEquivClassesCycle_valid hv hax
  | disjointClasses cs => exact addDisjointList_valid hv hax
  | disjointUnion h cs =>
    obtain ⟨hequiv, hpw⟩ := hax
    have hfold : ∀ (ls : List ClassExpr) (s : ExtState), s.Valid i →
        (∀ c ∈ ls, ∀ x, classHolds i x c → classHolds i x (.named h)) →
        (ls.foldl (fun acc c => addSubClass c (.named h) acc) s).Valid i := by
      intro ls
      induction ls with
      | nil => intro s hs _; exact hs
      | cons c ls' ih =>
        intro s hs hsub
        exact ih _ (addSubClass_valid hs (hsub c (List.mem_cons_self ..)))
          (fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc'))
    have hv1 := hfold cs st hv (fun c hc x hcx => (hequiv x).mpr ⟨c, hc, hcx⟩)
    have hv2 := addDisjointList_valid hv1 hpw
    unfold extractAxiom
    cases cs with
    | nil =>
      exact addSubClass_valid hv2 (fun x hx => by
        obtain ⟨_, hmem, _⟩ := (hequiv x).mp hx; cases hmem)
    | cons c rest =>
      cases rest with
      | nil =>
        exact addSubClass_valid hv2 (fun x hx => by
          obtain ⟨c', hmem, hc'⟩ := (hequiv x).mp hx
          have := List.mem_singleton.mp hmem; subst this; exact hc')
      | cons _ _ => exact markNonHorn_valid hv2
  | subObjectProperty r s => exact addRolePair_valid hv hax
  | equivalentObjectProperties rs => exact addEquivRolesCycle_valid hv hax
  | inverseObjectProperties r s =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    have hsp2 := internRole_spec s hv1
    rcases h2 : internRole s st1 with ⟨sid, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hlts, heqs⟩ := hsp2
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (addRoleSubWithInv rid (invRole sid) st2).Valid i := by
      apply addRoleSubWithInv_valid hv2 hltr2 (invRole_lt hv2.1 hlts)
      intro x y hxy
      rw [roleOf_of_getElem? heqr2, rolePath_singleton] at hxy
      rw [CBTable.roleOf_invRole hv2.1 i sid x y, roleOf_of_getElem? heqs, rolePath_singleton]
      exact (hax x y).mp hxy
    apply addRoleSubWithInv_valid hv3 hlts (invRole_lt hv2.1 hltr2)
    intro x y hxy
    simp only [addRoleSubWithInv, emitAxiom] at hxy ⊢
    rw [roleOf_of_getElem? heqs, rolePath_singleton] at hxy
    rw [CBTable.roleOf_invRole hv2.1 i rid x y, roleOf_of_getElem? heqr2, rolePath_singleton]
    exact (hax y x).mpr hxy
  | symmetricObjectProperty r =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    apply addRoleSubWithInv_valid hv1 hltr (invRole_lt hv1.1 hltr)
    intro x y hxy
    rw [roleOf_of_getElem? heqr, rolePath_singleton] at hxy
    rw [CBTable.roleOf_invRole hv1.1 i rid x y, roleOf_of_getElem? heqr, rolePath_singleton]
    exact hax x y hxy
  | transitiveObjectProperty r =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    apply addRoleChainWithInv_valid hv1 hltr hltr hltr
    intro x y z h1' h2'
    rw [roleOf_of_getElem? heqr, rolePath_singleton] at h1' h2' ⊢
    exact hax x y z h1' h2'
  | subObjectPropertyChain rs s =>
    simp only [extractAxiom]
    cases rs with
    | nil =>
      dsimp only
      have hsp1 := internRole_spec s hv
      rcases h1 : internRole s st with ⟨sid, st1⟩
      rw [h1] at hsp1; dsimp only
      obtain ⟨hv1, _, hlts, heqs⟩ := hsp1
      have hv2 : (emitAxiom (.roleRefl sid) st1).Valid i := by
        apply emitAxiom_valid hv1
        · exact hlts
        · intro x
          rw [roleOf_of_getElem? heqs, rolePath_singleton]
          exact hax x x rfl
      apply emitAxiom_valid hv2
      · exact invRole_lt hv1.1 hlts
      · intro x
        simp only [emitAxiom]
        rw [CBTable.roleOf_invRole hv1.1 i sid x x, roleOf_of_getElem? heqs, rolePath_singleton]
        exact hax x x rfl
    | cons r0 rest =>
      cases rest with
      | nil =>
        exact addRolePair_valid hv (fun x y hxy => hax x y ((rolePath_singleton i r0 x y).mpr hxy))
      | cons r1 tl =>
        dsimp only
        have hsp1 := internRole_spec r0 hv
        rcases h1 : internRole r0 st with ⟨r0Id, st1⟩
        rw [h1] at hsp1; dsimp only
        obtain ⟨hv1, _, hltr0, heqr0⟩ := hsp1
        have hsp2 := binarizeChain_spec (r1 :: tl) r0Id [r0] hv1 hltr0 heqr0
        rcases h2 : binarizeChain r0Id [r0] (r1 :: tl) st1 with ⟨fullId, st2⟩
        rw [h2] at hsp2; dsimp only
        obtain ⟨hv2, _, hltf, heqf⟩ := hsp2
        have hsp3 := internRole_spec s hv2
        rcases h3 : internRole s st2 with ⟨sid, st3⟩
        rw [h3] at hsp3; dsimp only
        obtain ⟨hv3, hext3, hlts, heqs⟩ := hsp3
        have hltf3 : fullId < st3.table.roles.size := Nat.lt_of_lt_of_le hltf hext3.2.1
        have heqf3 : st3.table.roles[fullId]? = some (r0 :: r1 :: tl) := by
          rw [hext3.2.2.2 fullId hltf, heqf]; rfl
        apply addRoleSubWithInv_valid hv3 hltf3 hlts
        intro x y hxy
        rw [roleOf_of_getElem? heqf3] at hxy
        rw [roleOf_of_getElem? heqs, rolePath_singleton]
        exact hax x y hxy
  | reflexiveObjectProperty r =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    have hv2 : (emitAxiom (.roleRefl rid) st1).Valid i := by
      apply emitAxiom_valid hv1
      · exact hltr
      · intro x
        rw [roleOf_of_getElem? heqr, rolePath_singleton]
        exact hax x
    apply emitAxiom_valid hv2
    · exact invRole_lt hv1.1 hltr
    · intro x
      simp only [emitAxiom]
      rw [CBTable.roleOf_invRole hv1.1 i rid x x, roleOf_of_getElem? heqr, rolePath_singleton]
      exact hax x
  | objectPropertyDomain r dom =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    have hsp2 := internExpr_spec (.objectSome r (.named thing)) hv1
    rcases h2 : internExpr (.objectSome r (.named thing)) st1 with ⟨domLhs, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltd, heqd⟩ := hsp2
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (emitAxiom (.existL rid 0 domLhs) st2).Valid i := by
      apply emitAxiom_valid hv2
      · exact ⟨hltr2, wf_zero_lt hv2.1, hltd⟩
      · intro x y hry _
        rw [roleOf_of_getElem? heqr2, rolePath_singleton] at hry
        rw [exprOf_of_getElem? heqd]
        exact ⟨y, hry, i.thingExt y⟩
    refine (normHornHead_spec dom domLhs hv3 hltd ?_).1
    intro x hx
    simp only [emitAxiom, exprOf_of_getElem? heqd] at hx
    obtain ⟨y, hry, _⟩ := hx
    exact hax x y hry
  | objectPropertyRange r rng =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    have hsp2 := internExpr_spec rng hv1
    rcases h2 : internExpr rng st1 with ⟨rngId, st2⟩
    rw [h2] at hsp2; dsimp only
    obtain ⟨hv2, hext2, hltrng, heqrng⟩ := hsp2
    have hltr2 : rid < st2.table.roles.size := Nat.lt_of_lt_of_le hltr hext2.2.1
    have heqr2 : st2.table.roles[rid]? = some [r] := by rw [hext2.2.2.2 rid hltr, heqr]
    have hv3 : (emitAxiom (.allR 0 rid rngId) st2).Valid i := by
      apply emitAxiom_valid hv2
      · exact ⟨wf_zero_lt hv2.1, hltr2, hltrng⟩
      · intro x _ y hry
        rw [roleOf_of_getElem? heqr2, rolePath_singleton] at hry
        rw [exprOf_of_getElem? heqrng]
        exact hax x y hry
    obtain ⟨hv4, hext4⟩ := normHornHead_spec rng rngId hv3 hltrng (fun x hx => by
      simpa [emitAxiom, exprOf_of_getElem? heqrng] using hx)
    have hsp5 := internExpr_spec (.objectSome r.converse (.named thing)) hv4
    rcases h5 : internExpr (.objectSome r.converse (.named thing))
        (normHornHead rngId rng (emitAxiom (.allR 0 rid rngId) st2)) with ⟨rngLhs, st5⟩
    rw [h5] at hsp5; dsimp only
    obtain ⟨hcoupled, hext5, hltl, heql⟩ := hsp5
    have hext25 := hext4.trans hext5
    have hltr5 : rid < st5.table.roles.size := Nat.lt_of_lt_of_le hltr2 hext25.2.1
    have heqr5 : st5.table.roles[rid]? = some [r] := by rw [hext25.2.2.2 rid hltr2]; exact heqr2
    have hv6 : (emitAxiom (.existL (invRole rid) 0 rngLhs) st5).Valid i := by
      apply emitAxiom_valid hcoupled
      · exact ⟨invRole_lt hcoupled.1 hltr5, wf_zero_lt hcoupled.1, hltl⟩
      · intro x y hry _
        rw [CBTable.roleOf_invRole hcoupled.1 i rid x y, roleOf_of_getElem? heqr5,
          rolePath_singleton] at hry
        rw [exprOf_of_getElem? heql]
        exact ⟨y, (objectHolds_converse i r x y).mpr hry, i.thingExt y⟩
    refine (normHornHead_spec rng rngLhs hv6 hltl ?_).1
    intro x hx
    simp only [emitAxiom, exprOf_of_getElem? heql] at hx
    obtain ⟨y, hry, _⟩ := hx
    exact hax y x ((objectHolds_converse i r x y).mp hry)
  | functionalObjectProperty r =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    apply emitAxiom_valid hv1
    · exact ⟨wf_zero_lt hv1.1, hltr, wf_zero_lt hv1.1⟩
    · intro x _ y z hry _ hrz _
      rw [roleOf_of_getElem? heqr, rolePath_singleton] at hry hrz
      exact hax x y z hry hrz
  | inverseFunctionalObjectProperty r =>
    simp only [extractAxiom]
    have hsp1 := internRole_spec r hv
    rcases h1 : internRole r st with ⟨rid, st1⟩
    rw [h1] at hsp1; dsimp only
    obtain ⟨hv1, _, hltr, heqr⟩ := hsp1
    apply emitAxiom_valid hv1
    · exact ⟨wf_zero_lt hv1.1, invRole_lt hv1.1 hltr, wf_zero_lt hv1.1⟩
    · intro x _ y z hry _ hrz _
      rw [CBTable.roleOf_invRole hv1.1 i rid x y, roleOf_of_getElem? heqr, rolePath_singleton] at hry
      rw [CBTable.roleOf_invRole hv1.1 i rid x z, roleOf_of_getElem? heqr, rolePath_singleton] at hrz
      exact hax x y z hry hrz
  | _ => exact markNonHorn_valid hv

private theorem extractAxioms_valid {dm : DatatypeMap} {i : Interpretation dm} :
    ∀ {o : Ontology} {st : ExtState}, st.Valid i → satisfies i o →
      (extractAxioms o st).Valid i
  | [], _, hv, _ => hv
  | ax :: rest, st, hv, hsat =>
    extractAxioms_valid (o := rest) (st := extractAxiom ax st)
      (extractAxiom_valid hv (hsat ax (List.mem_cons_self ..)))
      (fun a ha => hsat a (List.mem_cons_of_mem _ ha))

private theorem mem_collectTransRoles :
    ∀ {axs : List HornAxiom} {r : Nat}, r ∈ collectTransRoles axs →
      HornAxiom.roleChain r r r ∈ axs
  | [], _, h => nomatch h
  | .roleChain r1 r2 s :: rest, r, h => by
    unfold collectTransRoles at h
    split at h
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases List.mem_cons.mp h with rfl | hmem
      · rw [heq.1, heq.2]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_collectTransRoles hmem)
    · exact List.mem_cons_of_mem _ (mem_collectTransRoles h)
  | .sub .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)
  | .existR .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)
  | .existL .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)
  | .allR .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)
  | .maxOne .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)
  | .roleSub .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)
  | .roleRefl .. :: rest, r, h => List.mem_cons_of_mem _ (mem_collectTransRoles (axs := rest) h)

private theorem expandDualExistL_valid {dm : DatatypeMap} {i : Interpretation dm}
    {active : Array Bool} {t0 : CBTable} :
    ∀ (axs : List HornAxiom) (st : ExtState),
      st.Valid i → t0.Extends st.table →
      (∀ ax ∈ axs, ax.inBounds t0 ∧ ax.holds t0 i) →
      (expandDualExistL active axs st).Valid i
  | [], st, hv, _, _ => hv
  | .existL r cf id :: rest, st, hv, hext, haxs => by
    simp only [expandDualExistL]
    have hrest : ∀ ax ∈ rest, ax.inBounds t0 ∧ ax.holds t0 i :=
      fun ax hax => haxs ax (List.mem_cons_of_mem _ hax)
    by_cases hcond : (invRole r < st.table.roles.size && active.getD (invRole r) false) = true
    · simp only [hcond, ↓reduceIte]
      have hinvLt : invRole r < st.table.roles.size := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
      obtain ⟨hbEx, hEx⟩ := haxs (.existL r cf id) (List.mem_cons_self ..)
      have hbEx' := HornAxiom.inBounds_mono hext hbEx
      have hEx' := HornAxiom.holds_mono hext hbEx hEx
      have hv' : (emitAxiom (.allR cf (invRole r) id) st).Valid i := by
        apply emitAxiom_valid hv
        · exact ⟨hbEx'.2.1, hinvLt, hbEx'.2.2⟩
        · intro x hx y hry
          rw [CBTable.roleOf_invRole hv.1 i r x y] at hry
          exact hEx' y x hry hx
      exact expandDualExistL_valid rest _ hv' hext hrest
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact expandDualExistL_valid rest st hv hext hrest
  | .sub .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .existR .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .allR .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .maxOne .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleSub .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleChain .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleRefl .. :: rest, st, hv, hext, haxs =>
    expandDualExistL_valid rest st hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))

private theorem verifyRoleSubChain_sound {dm : DatatypeMap} {i : Interpretation dm}
    {t0 : CBTable} {axs : Array HornAxiom}
    (haxs : ∀ ax ∈ axs.toList, ax.inBounds t0 ∧ ax.holds t0 i) :
    ∀ (cur target : Nat) (chain : List Nat),
      verifyRoleSubChain axs cur target chain = true →
      ∀ x y, rolePath i (t0.roleOf cur) x y → rolePath i (t0.roleOf target) x y
  | cur, target, [], hchk, x, y, hxy => by
    simp only [verifyRoleSubChain, beq_iff_eq] at hchk
    rwa [← hchk]
  | cur, target, axIdx :: rest, hchk, x, y, hxy => by
    unfold verifyRoleSubChain at hchk
    cases hget : axs[axIdx]? with
    | none => simp [hget] at hchk
    | some ax =>
      rw [hget] at hchk
      cases ax with
      | roleSub r s =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨hrc, hrest⟩ := hchk
        have hlt : axIdx < axs.size := by
          apply Classical.byContradiction; intro hge
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        rw [Array.getElem?_eq_getElem hlt] at hget
        have hmem : HornAxiom.roleSub r s ∈ axs.toList := by
          rw [← Option.some.inj hget]; exact Array.getElem_mem_toList hlt
        have hsub := (haxs _ hmem).2 x y (hrc.symm ▸ hxy)
        exact verifyRoleSubChain_sound haxs s target rest hrest x y hsub
      | _ => cases hchk

private theorem expandTransAllForRole_valid {dm : DatatypeMap} {i : Interpretation dm}
    {axs0 : Array HornAxiom} {t0 : CBTable}
    (haxs0 : ∀ ax ∈ axs0.toList, ax.inBounds t0 ∧ ax.holds t0 i)
    {a S d : Nat}
    (hbAll : (HornAxiom.allR a S d).inBounds t0)
    (hAll : (HornAxiom.allR a S d).holds t0 i) :
    ∀ (ts : List (Nat × Nat × List Nat)) (st : ExtState) (seen : Std.HashSet (Nat × Nat)),
      st.Valid i → t0.Extends st.table →
      (expandTransAllForRole axs0 a S d ts st seen).1.Valid i ∧
      t0.Extends (expandTransAllForRole axs0 a S d ts st seen).1.table
  | [], st, _, hv, hext => ⟨hv, hext⟩
  | (t, transAxIdx, chain) :: rest, st, seen, hv, hext => by
    simp only [expandTransAllForRole]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hTrans, hChainChk⟩ := hcond
      have hSubHolds := verifyRoleSubChain_sound haxs0 t S chain hChainChk
      have hTransPair : (HornAxiom.roleChain t t t).inBounds t0 ∧ (HornAxiom.roleChain t t t).holds t0 i := by
        unfold checkTransAt at hTrans
        cases hget : axs0[transAxIdx]? with
        | none => rw [hget] at hTrans; cases hTrans
        | some ax =>
          rw [hget] at hTrans
          cases ax with
          | roleChain r1 r2 s =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hTrans
            obtain ⟨⟨h1, h2⟩, h3⟩ := hTrans
            rw [h1, h2, h3] at hget
            have hlt : transAxIdx < axs0.size := by
              apply Classical.byContradiction; intro hge
              rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
            rw [Array.getElem?_eq_getElem hlt] at hget
            have hmem : HornAxiom.roleChain t t t ∈ axs0.toList := by
              rw [← Option.some.inj hget]; exact Array.getElem_mem_toList hlt
            exact haxs0 _ hmem
          | _ => cases hTrans
      obtain ⟨hbChain, hChain⟩ := hTransPair
      cases hr : st.table.roles[t]? with
      | none => exact expandTransAllForRole_valid haxs0 hbAll hAll rest st seen hv hext
      | some rp =>
        cases rp with
        | nil => exact expandTransAllForRole_valid haxs0 hbAll hAll rest st seen hv hext
        | cons op tl =>
          cases tl with
          | cons _ _ => exact expandTransAllForRole_valid haxs0 hbAll hAll rest st seen hv hext
          | nil =>
            cases hd : st.table.classes[d]? with
            | none => exact expandTransAllForRole_valid haxs0 hbAll hAll rest st seen hv hext
            | some dExpr =>
              dsimp only
              have hsp1 := internExpr_spec (.objectAll op dExpr) hv
              rcases h1 : internExpr (.objectAll op dExpr) st with ⟨cAll, st1⟩
              rw [h1] at hsp1; dsimp only at hsp1 ⊢
              obtain ⟨hv1, hext1, hltAll, heqAll⟩ := hsp1
              have hext01 : t0.Extends st1.table := hext.trans hext1
              have ha1 : a < st1.table.classes.size := Nat.lt_of_lt_of_le hbAll.1 hext01.1
              have ht1 : t < st1.table.roles.size := Nat.lt_of_lt_of_le hbChain.1 hext01.2.1
              have hd1 : d < st1.table.classes.size := Nat.lt_of_lt_of_le hbAll.2.2 hext01.1
              have htEq1 : st1.table.roles[t]? = some [op] := by
                rw [hext1.2.2.2 t (Nat.lt_of_lt_of_le hbChain.1 hext.2.1), hr]
              have hdEq1 : st1.table.classes[d]? = some dExpr := by
                rw [hext1.2.2.1 d (Nat.lt_of_lt_of_le hbAll.2.2 hext.1), hd]
              have hAll1 := HornAxiom.holds_mono hext01 hbAll hAll
              have hChain1 := HornAxiom.holds_mono hext01 hbChain hChain
              have hSub1 : ∀ x y, rolePath i (st1.table.roleOf t) x y → rolePath i (st1.table.roleOf S) x y := by
                intro x y hxy
                have hrt : st1.table.roleOf t = t0.roleOf t := by
                  simp [CBTable.roleOf, hext01.2.2.2 t hbChain.1]
                have hrS : st1.table.roleOf S = t0.roleOf S := by
                  simp [CBTable.roleOf, hext01.2.2.2 S hbAll.2.1]
                rw [hrt] at hxy; rw [hrS]
                exact hSubHolds x y hxy
              have hv2 : (emitAxiom (.sub #[a] cAll) st1).Valid i := by
                apply emitAxiom_valid hv1
                · exact ⟨fun c hc => by simp at hc; subst hc; exact ha1, hltAll⟩
                · intro x hx
                  have hxa : classHolds i x (st1.table.exprOf a) := hx a (by simp)
                  rw [exprOf_of_getElem? heqAll]
                  intro y hry
                  have hry' : rolePath i (st1.table.roleOf t) x y := by
                    rw [roleOf_of_getElem? htEq1, rolePath_singleton]; exact hry
                  have hyd := hAll1 x hxa y (hSub1 x y hry')
                  rwa [exprOf_of_getElem? hdEq1] at hyd
              split
              · exact expandTransAllForRole_valid haxs0 hbAll hAll rest _ seen hv2 hext01
              · have hv3 : (emitAxiom (.allR cAll t cAll) (emitAxiom (.sub #[a] cAll) st1)).Valid i := by
                  apply emitAxiom_valid hv2
                  · exact ⟨hltAll, ht1, hltAll⟩
                  · intro x hx y hry
                    simp only [emitAxiom, exprOf_of_getElem? heqAll] at hx ⊢
                    simp only [emitAxiom, roleOf_of_getElem? htEq1, rolePath_singleton] at hry
                    intro z hyz
                    have hxz := hChain1 x y z
                      (by rw [roleOf_of_getElem? htEq1, rolePath_singleton]; exact hry)
                      (by rw [roleOf_of_getElem? htEq1, rolePath_singleton]; exact hyz)
                    rw [roleOf_of_getElem? htEq1, rolePath_singleton] at hxz
                    exact hx z hxz
                have hv4 : (emitAxiom (.allR cAll t d) (emitAxiom (.allR cAll t cAll) (emitAxiom (.sub #[a] cAll) st1))).Valid i := by
                  apply emitAxiom_valid hv3
                  · exact ⟨hltAll, ht1, hd1⟩
                  · intro x hx y hry
                    simp only [emitAxiom, exprOf_of_getElem? heqAll] at hx
                    simp only [emitAxiom, roleOf_of_getElem? htEq1, rolePath_singleton] at hry
                    simp only [emitAxiom, exprOf_of_getElem? hdEq1]
                    exact hx y hry
                exact expandTransAllForRole_valid haxs0 hbAll hAll rest _ (seen.insert (t, d)) hv4 hext01
    · exact expandTransAllForRole_valid haxs0 hbAll hAll rest st seen hv hext

private theorem expandTransAll_valid {dm : DatatypeMap} {i : Interpretation dm}
    {axs0 : Array HornAxiom} {transMap : Std.HashMap Nat (List (Nat × Nat × List Nat))} {t0 : CBTable}
    (haxs0 : ∀ ax ∈ axs0.toList, ax.inBounds t0 ∧ ax.holds t0 i) :
    ∀ (axs : List HornAxiom) (st : ExtState) (seen : Std.HashSet (Nat × Nat)),
      st.Valid i → t0.Extends st.table →
      (∀ ax ∈ axs, ax.inBounds t0 ∧ ax.holds t0 i) →
      (expandTransAll axs0 transMap axs st seen).Valid i
  | [], st, _, hv, _, _ => hv
  | .allR a S d :: rest, st, seen, hv, hext, haxs => by
    simp only [expandTransAll]
    have hrest : ∀ ax ∈ rest, ax.inBounds t0 ∧ ax.holds t0 i :=
      fun ax hax => haxs ax (List.mem_cons_of_mem _ hax)
    cases hts : transMap[S]? with
    | none => exact expandTransAll_valid haxs0 rest st seen hv hext hrest
    | some ts =>
      obtain ⟨hbAll, hAll⟩ := haxs (.allR a S d) (List.mem_cons_self ..)
      have ⟨hv', hext'⟩ := expandTransAllForRole_valid haxs0 hbAll hAll ts st seen hv hext
      exact expandTransAll_valid haxs0 rest _ _ hv' hext' hrest
  | .sub .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .existR .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .existL .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .maxOne .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleSub .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleChain .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleRefl .. :: rest, st, seen, hv, hext, haxs =>
    expandTransAll_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))

private theorem expandTransExistLForRole_valid {dm : DatatypeMap} {i : Interpretation dm}
    {axs0 : Array HornAxiom} {t0 : CBTable}
    (haxs0 : ∀ ax ∈ axs0.toList, ax.inBounds t0 ∧ ax.holds t0 i)
    {S cf id : Nat}
    (hbEx : (HornAxiom.existL S cf id).inBounds t0)
    (hEx : (HornAxiom.existL S cf id).holds t0 i) :
    ∀ (ts : List (Nat × Nat × List Nat)) (st : ExtState) (seen : Std.HashSet (Nat × Nat)),
      st.Valid i → t0.Extends st.table →
      (expandTransExistLForRole axs0 S cf id ts st seen).1.Valid i ∧
      t0.Extends (expandTransExistLForRole axs0 S cf id ts st seen).1.table
  | [], st, _, hv, hext => ⟨hv, hext⟩
  | (t, transAxIdx, chain) :: rest, st, seen, hv, hext => by
    simp only [expandTransExistLForRole]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hTrans, hChainChk⟩ := hcond
      have hSubHolds := verifyRoleSubChain_sound haxs0 t S chain hChainChk
      have hTransPair : (HornAxiom.roleChain t t t).inBounds t0 ∧ (HornAxiom.roleChain t t t).holds t0 i := by
        unfold checkTransAt at hTrans
        cases hget : axs0[transAxIdx]? with
        | none => rw [hget] at hTrans; cases hTrans
        | some ax =>
          rw [hget] at hTrans
          cases ax with
          | roleChain r1 r2 s =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hTrans
            obtain ⟨⟨h1, h2⟩, h3⟩ := hTrans
            rw [h1, h2, h3] at hget
            have hlt : transAxIdx < axs0.size := by
              apply Classical.byContradiction; intro hge
              rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
            rw [Array.getElem?_eq_getElem hlt] at hget
            have hmem : HornAxiom.roleChain t t t ∈ axs0.toList := by
              rw [← Option.some.inj hget]; exact Array.getElem_mem_toList hlt
            exact haxs0 _ hmem
          | _ => cases hTrans
      obtain ⟨hbChain, hChain⟩ := hTransPair
      cases hr : st.table.roles[t]? with
      | none => exact expandTransExistLForRole_valid haxs0 hbEx hEx rest st seen hv hext
      | some rp =>
        cases rp with
        | nil => exact expandTransExistLForRole_valid haxs0 hbEx hEx rest st seen hv hext
        | cons op tl =>
          cases tl with
          | cons _ _ => exact expandTransExistLForRole_valid haxs0 hbEx hEx rest st seen hv hext
          | nil =>
            cases hcf : st.table.classes[cf]? with
            | none => exact expandTransExistLForRole_valid haxs0 hbEx hEx rest st seen hv hext
            | some cfExpr =>
              dsimp only
              have hsp1 := internExpr_spec (.objectSome op cfExpr) hv
              rcases h1 : internExpr (.objectSome op cfExpr) st with ⟨cEx, st1⟩
              rw [h1] at hsp1; dsimp only at hsp1 ⊢
              obtain ⟨hv1, hext1, hltEx, heqEx⟩ := hsp1
              have hext01 : t0.Extends st1.table := hext.trans hext1
              have ht1 : t < st1.table.roles.size := Nat.lt_of_lt_of_le hbChain.1 hext01.2.1
              have hcf1 : cf < st1.table.classes.size := Nat.lt_of_lt_of_le hbEx.2.1 hext01.1
              have hid1 : id < st1.table.classes.size := Nat.lt_of_lt_of_le hbEx.2.2 hext01.1
              have htEq1 : st1.table.roles[t]? = some [op] := by
                rw [hext1.2.2.2 t (Nat.lt_of_lt_of_le hbChain.1 hext.2.1), hr]
              have hcfEq1 : st1.table.classes[cf]? = some cfExpr := by
                rw [hext1.2.2.1 cf (Nat.lt_of_lt_of_le hbEx.2.1 hext.1), hcf]
              have hEx1 := HornAxiom.holds_mono hext01 hbEx hEx
              have hChain1 := HornAxiom.holds_mono hext01 hbChain hChain
              have hSub1 : ∀ x y, rolePath i (st1.table.roleOf t) x y → rolePath i (st1.table.roleOf S) x y := by
                intro x y hxy
                have hrt : st1.table.roleOf t = t0.roleOf t := by
                  simp [CBTable.roleOf, hext01.2.2.2 t hbChain.1]
                have hrS : st1.table.roleOf S = t0.roleOf S := by
                  simp [CBTable.roleOf, hext01.2.2.2 S hbEx.1]
                rw [hrt] at hxy; rw [hrS]
                exact hSubHolds x y hxy
              have hv2 : (if cEx == id then st1 else emitAxiom (.sub #[cEx] id) st1).Valid i := by
                split
                · exact hv1
                · apply emitAxiom_valid hv1
                  · exact ⟨fun c hc => by simp at hc; subst hc; exact hltEx, hid1⟩
                  · intro x hx
                    have hxc : classHolds i x (st1.table.exprOf cEx) := hx cEx (by simp)
                    rw [exprOf_of_getElem? heqEx] at hxc
                    obtain ⟨y, hry, hyf⟩ := hxc
                    have hry' : rolePath i (st1.table.roleOf t) x y := by
                      rw [roleOf_of_getElem? htEq1, rolePath_singleton]; exact hry
                    have hyf' : classHolds i y (st1.table.exprOf cf) := by
                      rwa [exprOf_of_getElem? hcfEq1]
                    exact hEx1 x y (hSub1 x y hry') hyf'
              have htEq2 : (if cEx == id then st1 else emitAxiom (.sub #[cEx] id) st1).table = st1.table := by
                split <;> rfl
              have hext02 : t0.Extends (if cEx == id then st1 else emitAxiom (.sub #[cEx] id) st1).table := by
                rw [htEq2]; exact hext01
              split
              · exact expandTransExistLForRole_valid haxs0 hbEx hEx rest _ seen hv2 hext02
              · let st2 := if cEx == id then st1 else emitAxiom (.sub #[cEx] id) st1
                have hv3 : (if cEx == id && t == S then st2 else emitAxiom (.existL t cf cEx) st2).Valid i := by
                  split
                  · exact hv2
                  · apply emitAxiom_valid hv2
                    · rw [htEq2]; exact ⟨ht1, hcf1, hltEx⟩
                    · intro x y hry hyf
                      rw [htEq2] at hry hyf ⊢
                      rw [roleOf_of_getElem? htEq1, rolePath_singleton] at hry
                      rw [exprOf_of_getElem? hcfEq1] at hyf
                      rw [exprOf_of_getElem? heqEx]
                      exact ⟨y, hry, hyf⟩
                let st3 := if cEx == id && t == S then st2 else emitAxiom (.existL t cf cEx) st2
                have htEq3 : st3.table = st1.table := by
                  dsimp only [st3]; split <;> exact htEq2
                have hv4 : (emitAxiom (.existL t cEx cEx) st3).Valid i := by
                  apply emitAxiom_valid hv3
                  · rw [htEq3]; exact ⟨ht1, hltEx, hltEx⟩
                  · intro x y hry hyex
                    rw [htEq3] at hry hyex ⊢
                    rw [roleOf_of_getElem? htEq1, rolePath_singleton] at hry
                    rw [exprOf_of_getElem? heqEx] at hyex ⊢
                    obtain ⟨z, hyz, hzf⟩ := hyex
                    have hxz := hChain1 x y z
                      (by rw [roleOf_of_getElem? htEq1, rolePath_singleton]; exact hry)
                      (by rw [roleOf_of_getElem? htEq1, rolePath_singleton]; exact hyz)
                    rw [roleOf_of_getElem? htEq1, rolePath_singleton] at hxz
                    exact ⟨z, hxz, hzf⟩
                have hext04 : t0.Extends (emitAxiom (.existL t cEx cEx) st3).table := by
                  simpa [emitAxiom, htEq3] using hext01
                exact expandTransExistLForRole_valid haxs0 hbEx hEx rest _ (seen.insert (t, cf)) hv4 hext04
    · exact expandTransExistLForRole_valid haxs0 hbEx hEx rest st seen hv hext

private theorem expandTransExistL_valid {dm : DatatypeMap} {i : Interpretation dm}
    {axs0 : Array HornAxiom} {transMap : Std.HashMap Nat (List (Nat × Nat × List Nat))} {t0 : CBTable}
    (haxs0 : ∀ ax ∈ axs0.toList, ax.inBounds t0 ∧ ax.holds t0 i) :
    ∀ (axs : List HornAxiom) (st : ExtState) (seen : Std.HashSet (Nat × Nat)),
      st.Valid i → t0.Extends st.table →
      (∀ ax ∈ axs, ax.inBounds t0 ∧ ax.holds t0 i) →
      (expandTransExistL axs0 transMap axs st seen).Valid i
  | [], st, _, hv, _, _ => hv
  | .existL S cf id :: rest, st, seen, hv, hext, haxs => by
    simp only [expandTransExistL]
    have hrest : ∀ ax ∈ rest, ax.inBounds t0 ∧ ax.holds t0 i :=
      fun ax hax => haxs ax (List.mem_cons_of_mem _ hax)
    cases hts : transMap[S]? with
    | none => exact expandTransExistL_valid haxs0 rest st seen hv hext hrest
    | some ts =>
      obtain ⟨hbEx, hEx⟩ := haxs (.existL S cf id) (List.mem_cons_self ..)
      have ⟨hv', hext'⟩ := expandTransExistLForRole_valid haxs0 hbEx hEx ts st seen hv hext
      exact expandTransExistL_valid haxs0 rest _ _ hv' hext' hrest
  | .sub .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .existR .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .allR .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .maxOne .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleSub .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleChain .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))
  | .roleRefl .. :: rest, st, seen, hv, hext, haxs =>
    expandTransExistL_valid haxs0 rest st seen hv hext (fun ax hax => haxs ax (List.mem_cons_of_mem _ hax))

private theorem expandTransAll_extends {dm : DatatypeMap} {i : Interpretation dm}
    {axs0 : Array HornAxiom}
    {transMap : Std.HashMap Nat (List (Nat × Nat × List Nat))} {t0 : CBTable} :
    ∀ (axs : List HornAxiom) (st : ExtState) (seen : Std.HashSet (Nat × Nat)),
      st.Valid i → t0.Extends st.table →
      (∀ ax ∈ axs0.toList, ax.inBounds t0 ∧ ax.holds t0 i) →
      (∀ ax ∈ axs, ax.inBounds t0 ∧ ax.holds t0 i) →
      t0.Extends (expandTransAll axs0 transMap axs st seen).table := by
  intro axs
  induction axs with
  | nil => intro st _ _ hext _ _; exact hext
  | cons ax rest ih =>
    intro st seen hv hext haxs0 haxs
    have hrest : ∀ a ∈ rest, a.inBounds t0 ∧ a.holds t0 i :=
      fun a ha => haxs a (List.mem_cons_of_mem _ ha)
    cases ax with
    | allR a S d =>
      simp only [expandTransAll]
      cases hts : transMap[S]? with
      | none => exact ih st seen hv hext haxs0 hrest
      | some ts =>
        obtain ⟨hbAll, hAll⟩ := haxs (.allR a S d) (List.mem_cons_self ..)
        have ⟨hv', hext'⟩ := expandTransAllForRole_valid haxs0 hbAll hAll ts st seen hv hext
        exact ih _ _ hv' hext' haxs0 hrest
    | _ => exact ih st seen hv hext haxs0 hrest

/-- Soundness of Horn-$\mathcal{SHIQ}$ extraction:
    1. The output `CBTable` is well-formed (`0 = Thing`, `1 = Nothing`, converse-paired roles).
    2. Every extracted `HornAxiom` holds in every model of `o`.
    3. Every `(iri, id)` in `namedClassIds` maps to `ClassExpr.named iri`. -/
theorem extractHornSHIQ_sound {dm : DatatypeMap} {o : Ontology} {i : Interpretation dm}
    (hsat : satisfies i o) :
    let res := extractHornSHIQ o
    res.table.WF ∧
    (∀ ax ∈ res.axioms.toList, ax.holds res.table i) ∧
    (∀ p ∈ res.namedClassIds.toList, res.table.exprOf p.2 = .named p.1) := by
  have hv0 := extractAxioms_valid (ExtState.valid_empty i) hsat
  let st0 := extractAxioms o ExtState.empty
  let transMap := computeTransSubMap st0.table.roles.size st0.axioms
  have hv1 : (if transMap.isEmpty then st0 else expandTransAll st0.axioms transMap st0.axioms.toList st0 {}).Valid i := by
    split
    · exact hv0
    · exact expandTransAll_valid hv0.2.1 st0.axioms.toList st0 {} hv0 (CBTable.Extends.refl _) hv0.2.1
  have hext1 : st0.table.Extends (if transMap.isEmpty then st0 else expandTransAll st0.axioms transMap st0.axioms.toList st0 {}).table := by
    split
    · exact CBTable.Extends.refl _
    · exact expandTransAll_extends st0.axioms.toList st0 {} hv0 (CBTable.Extends.refl _) hv0.2.1 hv0.2.1
  let st1 := if transMap.isEmpty then st0 else expandTransAll st0.axioms transMap st0.axioms.toList st0 {}
  have hv2 : (if transMap.isEmpty then st1 else expandTransExistL st0.axioms transMap st0.axioms.toList st1 {}).Valid i := by
    split
    · exact hv1
    · exact expandTransExistL_valid hv0.2.1 st0.axioms.toList st1 {} hv1 hext1 hv0.2.1
  let st2 := if transMap.isEmpty then st1 else expandTransExistL st0.axioms transMap st0.axioms.toList st1 {}
  let active := computeForwardActiveRoles st2.table.roles.size st2.axioms
  have hv : (expandDualExistL active st2.axioms.toList st2).Valid i :=
    expandDualExistL_valid st2.axioms.toList st2 hv2 (CBTable.Extends.refl _) hv2.2.1
  refine ⟨hv.1, fun ax hax => (hv.2.1 ax hax).2, fun p hp => exprOf_of_getElem? (hv.2.2 p hp).2⟩

end Sabrina.OWL2.HornCB
