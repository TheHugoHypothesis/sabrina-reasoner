import Sabrina.Calculi.Saturation.EL

/-! # `normalizeEL` preserves satisfiability

`normalizeEL o = some axs` implies `Satisfiable d (elOntology axs) ↔ Satisfiable d o` for every
datatype map `d` (`normalizeEL_sat_iff`).

* A model of `axs` is a model of `o`: every auxiliary name created by `normExpr` comes with
  axioms that make it equivalent to its definition, and the caches only return names whose
  defining axioms were already emitted (`CacheAx`).
* A model `J` of `o` gives a model of `axs` by interpreting each auxiliary class as the input
  subexpression it abbreviates (`NormState.clsDefs`) and each auxiliary role as the composition
  of input roles it stands for (`NormState.roleDefs`). This is well defined because the
  auxiliary names are pairwise distinct and disjoint from the input's names
  (`auxNamesFresh`, checked by `normalizeEL`). -/

namespace Sabrina.OWL2.EL

open Sabrina.OWL2

variable {d : DatatypeMap}

/-! ## 1. Semantics of normalized axioms -/

def ELHolds (i : Interpretation d) (ea : ELAxiom) : Prop := axiomHolds i ea.toAxiom

def AllHold (i : Interpretation d) (axs : List ELAxiom) : Prop := ∀ ea ∈ axs, ELHolds i ea

theorem elHolds_sub1 (i : Interpretation d) (a b : IRI) :
    ELHolds i (.sub1 a b) ↔ ∀ x, i.classes a x → i.classes b x := Iff.rfl

theorem elHolds_sub2 (i : Interpretation d) (a1 a2 b : IRI) :
    ELHolds i (.sub2 a1 a2 b) ↔ ∀ x, i.classes a1 x → i.classes a2 x → i.classes b x :=
  ⟨fun h x h1 h2 => h x ⟨h1, h2⟩, fun h x hx => h x hx.1 hx.2⟩

theorem elHolds_existR (i : Interpretation d) (a r b : IRI) :
    ELHolds i (.existR a r b) ↔ ∀ x, i.classes a x → ∃ y, i.objectProperties r x y ∧ i.classes b y :=
  Iff.rfl

theorem elHolds_existL (i : Interpretation d) (r a b : IRI) :
    ELHolds i (.existL r a b) ↔ ∀ x y, i.objectProperties r x y → i.classes a y → i.classes b x :=
  ⟨fun h x y hr ha => h x ⟨y, hr, ha⟩, fun h x ⟨y, hr, ha⟩ => h x y hr ha⟩

theorem elHolds_roleSub (i : Interpretation d) (r s : IRI) :
    ELHolds i (.roleSub r s) ↔ ∀ x y, i.objectProperties r x y → i.objectProperties s x y := Iff.rfl

theorem elHolds_roleChain (i : Interpretation d) (r1 r2 s : IRI) :
    ELHolds i (.roleChain r1 r2 s) ↔
      ∀ x z y, i.objectProperties r1 x z → i.objectProperties r2 z y → i.objectProperties s x y := by
  constructor
  · intro h x z y h1 h2; exact h x y ⟨z, h1, y, h2, rfl⟩
  · rintro h x y ⟨z, h1, w, h2, rfl⟩; exact h x z w h1 h2

theorem elHolds_roleRefl (i : Interpretation d) (r : IRI) :
    ELHolds i (.roleRefl r) ↔ ∀ x, i.objectProperties r x x := Iff.rfl

/-! ## 2. From a model of the normalized axioms to a model of the input -/

/-- Cache entries name auxiliaries whose defining axioms are already in `st.axs`. -/
def CacheAx (st : NormState) : Prop :=
  (∀ a b v : IRI, st.interCache[(a, b)]? = some v →
    ELAxiom.sub2 a b v ∈ st.axs ∧ ELAxiom.sub1 v a ∈ st.axs ∧ ELAxiom.sub1 v b ∈ st.axs) ∧
  (∀ r f v : IRI, st.someCache[(r, f)]? = some v →
    ELAxiom.existL r f v ∈ st.axs ∧ ELAxiom.existR v r f ∈ st.axs)

/-- The normalizer only adds axioms and definitions. -/
structure Grows (st st' : NormState) : Prop where
  axs : st.axs ⊆ st'.axs
  cls : st.clsDefs <:+ st'.clsDefs
  roles : st.roleDefs <:+ st'.roleDefs

theorem Grows.refl (st : NormState) : Grows st st := ⟨fun _ h => h, List.suffix_refl _, List.suffix_refl _⟩

theorem Grows.trans {a b c : NormState} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨fun _ h => h2.axs (h1.axs h), h1.cls.trans h2.cls, h1.roles.trans h2.roles⟩

theorem Grows.clsSub {a b : NormState} (h : Grows a b) {D : List (IRI × ClassExpr)}
    (hD : b.clsDefs ⊆ D) : a.clsDefs ⊆ D := fun _ hx => hD (h.cls.subset hx)

theorem Grows.roleSub {a b : NormState} (h : Grows a b) {R : List (IRI × List IRI)}
    (hR : b.roleDefs ⊆ R) : a.roleDefs ⊆ R := fun _ hx => hR (h.roles.subset hx)

theorem AllHold.mono {i : Interpretation d} {a b : List ELAxiom} (hs : a ⊆ b) (h : AllHold i b) :
    AllHold i a := fun ea hm => h ea (hs hm)

theorem normExpr_bwd : ∀ (c : ClassExpr) (st : NormState) (n : IRI) (st' : NormState),
    normExpr c st = some (n, st') → CacheAx st →
    CacheAx st' ∧ Grows st st' ∧
      ∀ (i : Interpretation d), AllHold i st'.axs → ∀ x, i.classes n x ↔ classHolds i x c
  | .named iri, st, n, st', h, hc => by
    simp only [normExpr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, Grows.refl _, fun _ _ _ => Iff.rfl⟩
  | .intersection a b, st, n, st', h, hc => by
    simp only [normExpr] at h
    obtain ⟨⟨na, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd a st na st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd b st1 nb st2 h2 hc1
    split at h
    · rename_i aux hcache
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hc2, hg1.trans hg2, fun i hi x => ?_⟩
      obtain ⟨m1, m2, m3⟩ := hc2.1 na nb _ hcache
      have ha := hs1 i (hi.mono hg2.axs) x
      have hb := hs2 i hi x
      simp only [classHolds]
      rw [← ha, ← hb]
      exact ⟨fun hn => ⟨hi _ m2 x hn, hi _ m3 x hn⟩,
        fun ⟨h1, h2⟩ => (elHolds_sub2 i _ _ _).mp (hi _ m1) x h1 h2⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨fun a' b' v hv => ?_, fun r f v hv => ?_⟩,
        (hg1.trans hg2).trans ⟨fun _ h => List.mem_append_right _ h, List.suffix_cons _ _,
          List.suffix_refl _⟩, fun i hi x => ?_⟩
      · simp only [Std.HashMap.getElem?_insert] at hv
        split at hv
        · rename_i heq
          simp only [beq_iff_eq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simp only [Option.some.injEq] at hv; subst hv; simp
        · obtain ⟨m1, m2, m3⟩ := hc2.1 a' b' v hv
          simp [m1, m2, m3]
      · obtain ⟨m1, m2⟩ := hc2.2 r f v hv
        simp [m1, m2]
      · have hi2 : AllHold i st2.axs := hi.mono fun _ h => List.mem_append_right _ h
        have ha := hs1 i (hi2.mono hg2.axs) x
        have hb := hs2 i hi2 x
        simp only [classHolds]
        rw [← ha, ← hb]
        have m1 := hi _ (List.mem_append_left _ (List.mem_cons_self ..))
        have m2 := hi _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have m3 := hi _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        exact ⟨fun hn => ⟨m2 x hn, m3 x hn⟩, fun ⟨h1, h2⟩ => (elHolds_sub2 i _ _ _).mp m1 x h1 h2⟩
  | .objectSome (.inverse _) _, _, _, _, h, _ => by simp [normExpr] at h
  | .objectSome (.named r) fill, st, n, st', h, hc => by
    simp only [normExpr] at h
    split at h
    · cases h
    obtain ⟨⟨nf, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd fill st nf st1 h1 hc
    split at h
    · rename_i aux hcache
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hc1, hg1, fun i hi x => ?_⟩
      obtain ⟨m1, m2⟩ := hc1.2 r nf _ hcache
      simp only [classHolds, objectHolds]
      constructor
      · intro hn
        obtain ⟨y, hr, hy⟩ := (elHolds_existR i _ _ _).mp (hi _ m2) x hn
        exact ⟨y, hr, (hs1 i hi y).mp hy⟩
      · rintro ⟨y, hr, hy⟩
        exact (elHolds_existL i _ _ _).mp (hi _ m1) x y hr ((hs1 i hi y).mpr hy)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨fun a' b' v hv => ?_, fun r' f v hv => ?_⟩,
        hg1.trans ⟨fun _ h => List.mem_append_right _ h, List.suffix_cons _ _,
          List.suffix_refl _⟩, fun i hi x => ?_⟩
      · obtain ⟨m1, m2, m3⟩ := hc1.1 a' b' v hv
        simp [m1, m2, m3]
      · simp only [Std.HashMap.getElem?_insert] at hv
        split at hv
        · rename_i heq
          simp only [beq_iff_eq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          simp only [Option.some.injEq] at hv; subst hv; simp
        · obtain ⟨m1, m2⟩ := hc1.2 r' f v hv
          simp [m1, m2]
      · have hi1 : AllHold i st1.axs := hi.mono fun _ h => List.mem_append_right _ h
        have m1 := hi _ (List.mem_append_left _ (List.mem_cons_self ..))
        have m2 := hi _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simp only [classHolds, objectHolds]
        constructor
        · intro hn
          obtain ⟨y, hr, hy⟩ := (elHolds_existR i _ _ _).mp m2 x hn
          exact ⟨y, hr, (hs1 i hi1 y).mp hy⟩
        · rintro ⟨y, hr, hy⟩
          exact (elHolds_existL i _ _ _).mp m1 x y hr ((hs1 i hi1 y).mpr hy)
  | .complement _, _, _, _, h, _ | .union _ _, _, _, _, h, _ | .oneOf _, _, _, _, h, _
  | .objectAll _ _, _, _, _, h, _ | .objectValue _ _, _, _, _, h, _ | .objectSelf _, _, _, _, h, _
  | .objectMin _ _ _, _, _, _, h, _ | .objectMax _ _ _, _, _, _, h, _
  | .objectExact _ _ _, _, _, _, h, _ | .dataSome _ _, _, _, _, h, _ | .dataAll _ _, _, _, _, h, _
  | .dataValue _ _, _, _, _, h, _ | .dataMin _ _ _, _, _, _, h, _ | .dataMax _ _ _, _, _, _, h, _
  | .dataExact _ _ _, _, _, _, h, _ => by simp [normExpr] at h

theorem CacheAx.push {st : NormState} (ax : ELAxiom) (h : CacheAx st) :
    CacheAx { st with axs := ax :: st.axs } :=
  ⟨fun a b v hv => let ⟨m1, m2, m3⟩ := h.1 a b v hv; ⟨.tail _ m1, .tail _ m2, .tail _ m3⟩,
   fun r f v hv => let ⟨m1, m2⟩ := h.2 r f v hv; ⟨.tail _ m1, .tail _ m2⟩⟩

theorem Grows.push (st : NormState) (ax : ELAxiom) : Grows st { st with axs := ax :: st.axs } :=
  ⟨fun _ h => .tail _ h, List.suffix_refl _, List.suffix_refl _⟩

theorem normSubClassOf_bwd (c1 c2 : ClassExpr) (st st' : NormState) :
    normSubClassOf c1 c2 st = some st' → CacheAx st →
    CacheAx st' ∧ Grows st st' ∧
      ∀ i : Interpretation d, AllHold i st'.axs → ∀ x, classHolds i x c1 → classHolds i x c2 := by
  fun_induction normSubClassOf c1 c2 st generalizing st'
  case case1 c1 st a b ih2 ih1 =>
    intro h hc
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := ih2 n1 st1 st2 h2 hc1
    obtain ⟨hc3, hg3, hs3⟩ := ih1 n1 st2 st' h3 hc2
    refine ⟨hc3, hg1.trans (hg2.trans hg3), fun i hi x hx => ?_⟩
    have hn := (hs1 i (hi.mono (hg2.trans hg3).axs) x).mpr hx
    exact ⟨hs2 i (hi.mono hg3.axs) x hn, hs3 i hi x hn⟩
  case case2 | case4 => intro h; cases h
  case case3 st c1 r fill _ =>
    intro h hc
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nf, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) fill st1 nf st2 h2 hc1
    refine ⟨hc2.push _, (hg1.trans hg2).trans (Grows.push _ _), fun i hi x hx => ?_⟩
    have hi2 : AllHold i st2.axs := hi.mono fun _ h => .tail _ h
    have hn := (hs1 i (hi2.mono hg2.axs) x).mpr hx
    obtain ⟨y, hr, hy⟩ := (elHolds_existR i _ _ _).mp (hi _ (List.mem_cons_self ..)) x hn
    exact ⟨y, hr, (hs2 i hi2 y).mp hy⟩
  case case5 st r fill c2 _ _ _ =>
    intro h hc
    obtain ⟨⟨nf, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) fill st nf st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) c2 st1 n2 st2 h2 hc1
    refine ⟨hc2.push _, (hg1.trans hg2).trans (Grows.push _ _), fun i hi x hx => ?_⟩
    have hi2 : AllHold i st2.axs := hi.mono fun _ h => .tail _ h
    obtain ⟨y, hr, hy⟩ := hx
    have hf := (hs1 i (hi2.mono hg2.axs) y).mpr hy
    exact (hs2 i hi2 x).mp ((elHolds_existL i _ _ _).mp (hi _ (List.mem_cons_self ..)) x y hr hf)
  case case6 st a b c2 _ _ =>
    intro h hc
    obtain ⟨⟨na, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) a st na st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) b st1 nb st2 h2 hc1
    obtain ⟨hc3, hg3, hs3⟩ := normExpr_bwd (d := d) c2 st2 n2 st3 h3 hc2
    refine ⟨hc3.push _, ((hg1.trans hg2).trans hg3).trans (Grows.push _ _), fun i hi x hx => ?_⟩
    have hi3 : AllHold i st3.axs := hi.mono fun _ h => .tail _ h
    have ha := (hs1 i (hi3.mono (hg2.trans hg3).axs) x).mpr hx.1
    have hb := (hs2 i (hi3.mono hg3.axs) x).mpr hx.2
    exact (hs3 i hi3 x).mp ((elHolds_sub2 i _ _ _).mp (hi _ (List.mem_cons_self ..)) x ha hb)
  case case7 st c1 c2 _ _ _ _ =>
    intro h hc
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) c2 st1 n2 st2 h2 hc1
    refine ⟨hc2.push _, (hg1.trans hg2).trans (Grows.push _ _), fun i hi x hx => ?_⟩
    have hi2 : AllHold i st2.axs := hi.mono fun _ h => .tail _ h
    have hn := (hs1 i (hi2.mono hg2.axs) x).mpr hx
    exact (hs2 i hi2 x).mp ((elHolds_sub1 i _ _).mp (hi _ (List.mem_cons_self ..)) x hn)

theorem CacheAx.mono {st st' : NormState} (h : CacheAx st) (hi : st'.interCache = st.interCache)
    (hs : st'.someCache = st.someCache) (hax : st.axs ⊆ st'.axs) : CacheAx st' := by
  refine ⟨fun a b v hv => ?_, fun r f v hv => ?_⟩
  · rw [hi] at hv; obtain ⟨m1, m2, m3⟩ := h.1 a b v hv; exact ⟨hax m1, hax m2, hax m3⟩
  · rw [hs] at hv; obtain ⟨m1, m2⟩ := h.2 r f v hv; exact ⟨hax m1, hax m2⟩

theorem cacheAx_empty : CacheAx {} :=
  ⟨fun a b v hv => by simp at hv, fun r f v hv => by simp at hv⟩

theorem foldlM_bwd {α : Type} (f : NormState → α → Option NormState) (S : α → NormState → Prop)
    (hmono : ∀ a st st', Grows st st' → S a st → S a st')
    (hf : ∀ a st st', f st a = some st' → CacheAx st → CacheAx st' ∧ Grows st st' ∧ S a st') :
    ∀ (xs : List α) (st st' : NormState), xs.foldlM f st = some st' → CacheAx st →
      CacheAx st' ∧ Grows st st' ∧ ∀ a ∈ xs, S a st'
  | [], st, st', h, hc => by
    simp only [List.foldlM, pure] at h; cases h
    exact ⟨hc, Grows.refl _, by simp⟩
  | a :: xs, st, st', h, hc => by
    simp only [List.foldlM] at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := hf a st s1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := foldlM_bwd f S hmono hf xs s1 st' h2 hc1
    refine ⟨hc2, hg1.trans hg2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono _ _ _ hg2 hs1
    · exact hs2 b hb

theorem checkNamedObjProp_some {r : ObjectProperty} {rn : IRI} (h : checkNamedObjProp r = some rn) :
    r = .named rn ∧ rn ≠ topObjectProperty ∧ rn ≠ bottomObjectProperty := by
  cases r with
  | inverse _ => cases h
  | named r =>
    simp only [checkNamedObjProp] at h
    split at h
    · cases h
    · rename_i hb
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hb
      exact ⟨rfl, hb⟩

theorem mapM_checkNamedObjProp : ∀ (rs : List ObjectProperty) (rns : List IRI),
    rs.mapM checkNamedObjProp = some rns → rs = rns.map .named
  | [], rns, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | r :: rs, rns, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨rn, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rns', h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq] at h; subst h
    rw [(checkNamedObjProp_some h1).1, mapM_checkNamedObjProp rs rns' h2]; rfl

theorem normChain_bwd (pre rs : List IRI) (sup : IRI) (st st' : NormState) :
    normChain pre rs sup st = some st' → CacheAx st →
    CacheAx st' ∧ Grows st st' ∧
      ∀ i : Interpretation d, AllHold i st'.axs →
        ∀ x y, rolePath i (rs.map .named) x y → i.objectProperties sup x y := by
  fun_induction normChain pre rs sup st generalizing st'
  case case1 pre st r1 r2 =>
    intro h hc
    simp only [Option.some.injEq] at h; subst h
    refine ⟨hc.push _, Grows.push _ _, fun i hi x y hp => ?_⟩
    obtain ⟨z, h1, w, h2, rfl⟩ := hp
    exact (elHolds_roleChain i _ _ _).mp (hi _ (List.mem_cons_self ..)) x z w h1 h2
  case case2 pre st r1 r2 r3 rest aux st1 ih =>
    intro h hc
    have hc1 : CacheAx st1 := hc.mono rfl rfl fun _ h => .tail _ h
    have hg1 : Grows st st1 := ⟨fun _ h => .tail _ h, List.suffix_refl _, List.suffix_cons _ _⟩
    obtain ⟨hc2, hg2, hs2⟩ := ih st' h hc1
    refine ⟨hc2, hg1.trans hg2, fun i hi x y hp => ?_⟩
    obtain ⟨z, h1, w, h2, hrest⟩ := hp
    have hch : ELHolds i (.roleChain r1 r2 aux) := hi _ (hg2.axs (List.mem_cons_self ..))
    exact hs2 i hi x y ⟨w, (elHolds_roleChain i _ _ _).mp hch x z w h1 h2, hrest⟩
  case case3 => intro h; cases h

theorem normPairs_bwd : ∀ (names : List IRI) (st st' : NormState),
    normPairs (fun a b s => some { s with axs := ELAxiom.sub2 a b nothing :: s.axs }) names st =
      some st' →
    CacheAx st → CacheAx st' ∧ Grows st st' ∧
      names.Pairwise (fun a b => ELAxiom.sub2 a b nothing ∈ st'.axs)
  | [], st, st', h, hc => by
    simp only [normPairs, Option.some.injEq] at h; subst h; exact ⟨hc, Grows.refl _, .nil⟩
  | x :: xs, st, st', h, hc => by
    simp only [normPairs] at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := foldlM_bwd
      (fun acc y => some { acc with axs := ELAxiom.sub2 x y nothing :: acc.axs })
      (fun y st => ELAxiom.sub2 x y nothing ∈ st.axs) (fun _ _ _ hg h => hg.axs h)
      (fun y st st' h hc => by
        simp only [Option.some.injEq] at h; subst h
        exact ⟨hc.push _, Grows.push _ _, List.mem_cons_self ..⟩) xs st s1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normPairs_bwd xs s1 st' h2 hc1
    exact ⟨hc2, hg1.trans hg2, List.pairwise_cons.mpr ⟨fun y hy => hg2.axs (hs1 y hy), hs2⟩⟩

/-- Elementwise relation between two lists of the same length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b l₁ l₂} : R a b → ListRel R l₁ l₂ → ListRel R (a :: l₁) (b :: l₂)

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hrest, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := forall₂_mem hrest a h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem pairwise_of_forall₂ {α β : Type} {R : α → β → Prop} {P : β → β → Prop} {Q : α → α → Prop}
    (hq : ∀ a b na nb, R a na → R b nb → P na nb → Q a b) :
    ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ → l₂.Pairwise P → l₁.Pairwise Q
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hrest, hp => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, pairwise_of_forall₂ hq hrest htail⟩
    obtain ⟨nb, hnb, hr⟩ := forall₂_mem hrest b hb
    exact hq _ _ _ _ hab hr (hhead nb hnb)

/-- The name-collecting fold of `normAxiom (.disjointClasses cs)`. -/
theorem namesFold_bwd : ∀ (cs : List ClassExpr) (acc : List IRI) (st : NormState)
    (names : List IRI) (st' : NormState),
    cs.foldlM (fun (accNames, accSt) c => do
      let (nc, accSt1) ← normExpr c accSt
      some (nc :: accNames, accSt1)) (acc, st) = some (names, st') → CacheAx st →
    CacheAx st' ∧ Grows st st' ∧ ∃ ns, names = ns.reverse ++ acc ∧
      ListRel (fun c n => ∀ i : Interpretation d, AllHold i st'.axs →
        ∀ x, i.classes n x ↔ classHolds i x c) cs ns
  | [], acc, st, names, st', h, hc => by
    simp only [List.foldlM, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, Grows.refl _, [], rfl, .nil⟩
  | c :: rest, acc, st, names, st', h, hc => by
    simp only [List.foldlM] at h
    obtain ⟨⟨acc1, s1'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nc, s1⟩, hn, h1⟩ := Option.bind_eq_some_iff.mp h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c st nc s1 hn hc
    obtain ⟨hc2, hg2, ns, hnames, hfa⟩ := namesFold_bwd rest (nc :: acc) s1 names st' h2 hc1
    refine ⟨hc2, hg1.trans hg2, nc :: ns, by simp [hnames], .cons ?_ hfa⟩
    exact fun i hi x => hs1 i (hi.mono hg2.axs) x

theorem normAxiom_bwd (a : Axiom) (st st' : NormState) :
    normAxiom a st = some st' → CacheAx st →
    CacheAx st' ∧ Grows st st' ∧ ∀ i : Interpretation d, AllHold i st'.axs → axiomHolds i a := by
  cases a
  case subClassOf c1 c2 =>
    intro h hc
    cases c2 with
    | complement c2' =>
      simp only [normAxiom] at h
      obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨n2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
      obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) c2' st1 n2 st2 h2 hc1
      refine ⟨hc2.push _, hg1.trans (hg2.trans (Grows.push _ _)), fun i hi x hx1 hx2 => ?_⟩
      have hsub := hi _ (List.mem_cons_self ..)
      have hi2 := hi.mono (List.subset_cons_self _ _)
      have hn1 := (hs1 i (hi2.mono hg2.axs) x).mpr hx1
      have hn2 := (hs2 i hi2 x).mpr hx2
      exact i.nothingExt x ((elHolds_sub2 i n1 n2 nothing).mp hsub x hn1 hn2)
    | _ =>
      exact normSubClassOf_bwd c1 _ st st' h hc
  case equivalentClasses cs =>
    intro h hc
    rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp only [normAxiom, Option.some.injEq] at h; subst h
      exact ⟨hc, Grows.refl _, fun _ _ => by simp [axiomHolds]⟩
    · simp only [normAxiom, Option.some.injEq] at h; subst h
      refine ⟨hc, Grows.refl _, fun i _ => ?_⟩
      simp only [axiomHolds, List.mem_singleton]
      rintro a rfl b rfl x; exact Iff.rfl
    · simp only [normAxiom] at h
      obtain ⟨⟨n0, st0⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hc0, hg0, hs0⟩ := normExpr_bwd (d := d) c0 st n0 st0 h0 hc
      obtain ⟨hc1, hg1, hs1⟩ := foldlM_bwd
        (fun acc c => do
          let st1 ← normSubClassOf (.named n0) c acc
          normSubClassOf c (.named n0) st1)
        (fun c st => ∀ i : Interpretation d, AllHold i st.axs → ∀ x, i.classes n0 x ↔ classHolds i x c)
        (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
        (fun c st st' h hc => by
          obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hc1, hg1, hs1⟩ := normSubClassOf_bwd (d := d) _ _ st s1 h1 hc
          obtain ⟨hc2, hg2, hs2⟩ := normSubClassOf_bwd (d := d) _ _ s1 st' h2 hc1
          exact ⟨hc2, hg1.trans hg2, fun i hi x =>
            ⟨hs1 i (hi.mono hg2.axs) x, hs2 i hi x⟩⟩)
        (c1 :: rest) st0 st' h hc0
      refine ⟨hc1, hg0.trans hg1, fun i hi => ?_⟩
      have key : ∀ c ∈ c0 :: c1 :: rest, ∀ x, i.classes n0 x ↔ classHolds i x c := by
        intro c hc x
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hs0 i (hi.mono hg1.axs) x
        · exact hs1 c hc i hi x
      intro a ha b hb x
      exact (key a ha x).symm.trans (key b hb x)
  case disjointClasses cs =>
    intro h hc
    simp only [normAxiom] at h
    obtain ⟨⟨names, st1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, ns, hnames, hrel⟩ := namesFold_bwd (d := d) cs [] st names st1 h1 hc
    simp only [List.append_nil] at hnames; subst hnames
    rw [List.reverse_reverse] at h2
    obtain ⟨hc2, hg2, hp⟩ := normPairs_bwd ns st1 st' h2 hc1
    refine ⟨hc2, hg1.trans hg2, fun i hi => ?_⟩
    refine pairwise_of_forall₂ (fun a b na nb ha hb hab x ⟨hxa, hxb⟩ => ?_) hrel hp
    have hd := (elHolds_sub2 i _ _ _).mp (hi _ hab) x
      ((ha i (hi.mono hg2.axs) x).mpr hxa) ((hb i (hi.mono hg2.axs) x).mpr hxb)
    exact i.nothingExt x hd
  case subObjectProperty r s =>
    intro h hc
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sn, hs, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨rfl, -⟩ := checkNamedObjProp_some hr
    obtain ⟨rfl, -⟩ := checkNamedObjProp_some hs
    exact ⟨hc.push _, Grows.push _ _, fun i hi => hi _ (List.mem_cons_self ..)⟩
  case equivalentObjectProperties rs =>
    intro h hc
    rcases rs with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
    · simp only [normAxiom, Option.some.injEq] at h; subst h
      exact ⟨hc, Grows.refl _, fun _ _ => by simp [axiomHolds]⟩
    · simp only [normAxiom, Option.some.injEq] at h; subst h
      refine ⟨hc, Grows.refl _, fun i _ => ?_⟩
      simp only [axiomHolds, List.mem_singleton]
      rintro a rfl b rfl x y; exact Iff.rfl
    · simp only [normAxiom] at h
      obtain ⟨n0, hn0, hfold⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, -⟩ := checkNamedObjProp_some hn0
      obtain ⟨hc1, hg1, hs1⟩ := foldlM_bwd
        (fun acc r => do
          let nr ← checkNamedObjProp r
          some { acc with axs := ELAxiom.roleSub n0 nr :: ELAxiom.roleSub nr n0 :: acc.axs })
        (fun r st => ∃ nr, r = .named nr ∧ ELAxiom.roleSub n0 nr ∈ st.axs ∧
          ELAxiom.roleSub nr n0 ∈ st.axs)
        (fun _ _ _ hg ⟨nr, he, h1, h2⟩ => ⟨nr, he, hg.axs h1, hg.axs h2⟩)
        (fun r st st' h hc => by
          obtain ⟨nr, hnr, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [Option.some.injEq] at h; subst h
          refine ⟨hc.mono rfl rfl fun _ h => .tail _ (.tail _ h),
            ⟨fun _ h => .tail _ (.tail _ h), List.suffix_refl _, List.suffix_refl _⟩,
            nr, (checkNamedObjProp_some hnr).1, List.mem_cons_self ..,
            List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
        (r1 :: rest) st st' hfold hc
      refine ⟨hc1, hg1, fun i hi => ?_⟩
      have key : ∀ r ∈ ObjectProperty.named n0 :: r1 :: rest, ∀ x y,
          i.objectProperties n0 x y ↔ objectHolds i r x y := by
        intro r hr x y
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Iff.rfl
        · obtain ⟨nr, rfl, m1, m2⟩ := hs1 r hr
          exact ⟨hi _ m1 x y, hi _ m2 x y⟩
      intro a ha b hb x y
      exact (key a ha x y).symm.trans (key b hb x y)
  case transitiveObjectProperty r =>
    intro h hc
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨rfl, -⟩ := checkNamedObjProp_some hr
    exact ⟨hc.push _, Grows.push _ _, fun i hi x y z h1 h2 =>
      (elHolds_roleChain i _ _ _).mp (hi _ (List.mem_cons_self ..)) x y z h1 h2⟩
  case subObjectPropertyChain rs s =>
    intro h hc
    simp only [normAxiom] at h
    obtain ⟨rns, hrs, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sn, hs, h2⟩ := Option.bind_eq_some_iff.mp h1
    have hs' := (checkNamedObjProp_some hs).1
    have hrs' := mapM_checkNamedObjProp rs rns hrs
    rcases rns with _ | ⟨r1, rest⟩
    · cases h2
    · obtain ⟨hc1, hg1, hs1⟩ := normChain_bwd (d := d) [r1] (r1 :: rest) sn st st' h2 hc
      refine ⟨hc1, hg1, fun i hi x y hp => ?_⟩
      rw [hs']; rw [hrs'] at hp
      exact hs1 i hi x y hp
  case objectPropertyDomain r c =>
    intro h hc
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nc, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨rfl, -⟩ := checkNamedObjProp_some hr
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c st nc st1 h1 hc
    refine ⟨hc1.push _, hg1.trans (Grows.push _ _), fun i hi x y hxy => ?_⟩
    have hi1 : AllHold i st1.axs := hi.mono fun _ h => .tail _ h
    exact (hs1 i hi1 x).mp
      ((elHolds_existL i _ _ _).mp (hi _ (List.mem_cons_self ..)) x y hxy (i.thingExt y))
  case reflexiveObjectProperty r =>
    intro h hc
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨rfl, -⟩ := checkNamedObjProp_some hr
    exact ⟨hc.push _, Grows.push _ _, fun i hi => hi _ (List.mem_cons_self ..)⟩
  all_goals intro h; simp [normAxiom] at h

/-- What `normalizeEL o = some axs` says about the fold that produced `axs`. -/
theorem normalizeEL_spec {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    ∃ st, o.foldlM (fun acc a => normAxiom a acc) {} = some st ∧ auxNamesFresh o st extra = true ∧
      axs = st.axs.reverse := by
  unfold normalizeEL at h
  split at h
  · cases h
  · obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h
      exact ⟨st, hst, hf, h.symm⟩
    · cases h

theorem allHold_of_satisfies {i : Interpretation d} {axs : List ELAxiom}
    (h : satisfies i (elOntology axs.reverse)) : AllHold i axs :=
  fun _ hea => h _ (List.mem_map_of_mem (List.mem_reverse.mpr hea))

/-- A model of the normalized axioms is a model of the input. -/
theorem normalizeEL_sat_bwd {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    Satisfiable d (elOntology axs) → Satisfiable d o := by
  obtain ⟨st, hfold, _, rfl⟩ := normalizeEL_spec h
  obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
    (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
    (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
    (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
  rintro ⟨i, assign, hsat⟩
  exact ⟨i, assign, fun a ha => hs a ha _ (allHold_of_satisfies hsat)⟩

/-! ## 3. From a model of the input to a model of the normalized axioms -/

theorem lookup_none {β : Type} : ∀ {l : List (IRI × β)} {k : IRI}, k ∉ l.map Prod.fst → l.lookup k = none
  | [], _, _ => rfl
  | (a, b) :: l, k, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (k == a) = false := by simpa using h.1
    simp only [List.lookup, hne]
    exact lookup_none h.2

theorem lookup_of_suffix {β : Type} {k : IRI} {v : β} {l : List (IRI × β)} :
    ∀ {D : List (IRI × β)}, (D.map Prod.fst).Nodup → (k, v) :: l <:+ D → D.lookup k = some v := by
  intro D hnd ⟨pre, hpre⟩
  subst hpre
  induction pre with
  | nil => simp
  | cons p pre ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    have hne : (k == a) = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl
      exact hnd.1 (by simp)
    simp only [List.cons_append, List.lookup, hne]
    exact ih hnd.2

theorem lookup_of_mem {β : Type} {k : IRI} {v : β} : ∀ {D : List (IRI × β)},
    (D.map Prod.fst).Nodup → (k, v) ∈ D → D.lookup k = some v := by
  intro D hnd h
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  exact lookup_of_suffix hnd (List.suffix_append pre _)

/-- The facts `auxNamesFresh` establishes about the final definitions. -/
structure Fresh (D : List (IRI × ClassExpr)) (R : List (IRI × List IRI)) : Prop where
  clsNodup : (D.map Prod.fst).Nodup
  roleNodup : (R.map Prod.fst).Nodup
  thing : thing ∉ D.map Prod.fst
  nothing : nothing ∉ D.map Prod.fst
  top : topObjectProperty ∉ R.map Prod.fst
  bot : bottomObjectProperty ∉ R.map Prod.fst

def auxClasses (J : Interpretation d) (D : List (IRI × ClassExpr)) (c : IRI) (x : J.Object) : Prop :=
  match D.lookup c with
  | some e => classHolds J x e
  | none => J.classes c x

def auxRoles (J : Interpretation d) (R : List (IRI × List IRI)) (r : IRI) (x y : J.Object) : Prop :=
  match R.lookup r with
  | some rs => rolePath J (rs.map .named) x y
  | none => J.objectProperties r x y

/-- `J` with each auxiliary class read as the expression it abbreviates and each auxiliary role as
    the composition of the roles it stands for. -/
def auxInterp (J : Interpretation d) {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)}
    (hF : Fresh D R) : Interpretation d :=
  { J with
    classes := auxClasses J D
    objectProperties := auxRoles J R
    thingExt := fun x => by simp only [auxClasses, lookup_none hF.thing]; exact J.thingExt x
    nothingExt := fun x => by simp only [auxClasses, lookup_none hF.nothing]; exact J.nothingExt x
    topObjectExt := fun x y => by simp only [auxRoles, lookup_none hF.top]; exact J.topObjectExt x y
    bottomObjectExt := fun x y => by
      simp only [auxRoles, lookup_none hF.bot]; exact J.bottomObjectExt x y }

section Forward

variable (J : Interpretation d) {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)}
  (hF : Fresh D R)

theorem aux_classes_key {c : IRI} {e : ClassExpr} (h : D.lookup c = some e) (x : J.Object) :
    (auxInterp J hF).classes c x ↔ classHolds J x e := by
  show auxClasses J D c x ↔ _
  unfold auxClasses; rw [h]

theorem aux_classes_input {c : IRI} (h : c ∉ D.map Prod.fst) (x : J.Object) :
    (auxInterp J hF).classes c x ↔ J.classes c x := by
  show auxClasses J D c x ↔ _
  unfold auxClasses; rw [lookup_none h]

theorem aux_roles_key {r : IRI} {rs : List IRI} (h : R.lookup r = some rs) (x y : J.Object) :
    (auxInterp J hF).objectProperties r x y ↔ rolePath J (rs.map .named) x y := by
  show auxRoles J R r x y ↔ _
  unfold auxRoles; rw [h]

theorem aux_roles_input {r : IRI} (h : r ∉ R.map Prod.fst) (x y : J.Object) :
    (auxInterp J hF).objectProperties r x y ↔ J.objectProperties r x y := by
  show auxRoles J R r x y ↔ _
  unfold auxRoles; rw [lookup_none h]

end Forward

/-- The expressions `normExpr` accepts. -/
def ELShape : ClassExpr → Prop
  | .named _ => True
  | .intersection a b => ELShape a ∧ ELShape b
  | .objectSome (.named _) c => ELShape c
  | _ => False

/-- No class or role name of `c` is an auxiliary name. -/
def InputNames (D : List (IRI × ClassExpr)) (R : List (IRI × List IRI)) (c : ClassExpr) : Prop :=
  (∀ m ∈ elClassNames c, m ∉ D.map Prod.fst) ∧ (∀ r ∈ elRoleNames c, r ∉ R.map Prod.fst)

theorem InputNames.inter {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)} {a b : ClassExpr}
    (h : InputNames D R (.intersection a b)) : InputNames D R a ∧ InputNames D R b :=
  ⟨⟨fun m hm => h.1 m (by simp [elClassNames, hm]), fun r hr => h.2 r (by simp [elRoleNames, hr])⟩,
   ⟨fun m hm => h.1 m (by simp [elClassNames, hm]), fun r hr => h.2 r (by simp [elRoleNames, hr])⟩⟩

theorem InputNames.some {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)} {r : IRI}
    {c : ClassExpr} (h : InputNames D R (.objectSome (.named r) c)) :
    r ∉ R.map Prod.fst ∧ InputNames D R c :=
  ⟨h.2 r (by simp [elRoleNames]),
   ⟨fun m hm => h.1 m (by simpa [elClassNames] using hm),
    fun r' hr => h.2 r' (by simp [elRoleNames, hr])⟩⟩

/-- Names that may be auxiliary are allowed only as a bare `.named`. -/
def FreshArgs (D : List (IRI × ClassExpr)) (R : List (IRI × List IRI)) : ClassExpr → Prop
  | .named _ => True
  | c => InputNames D R c

theorem InputNames.freshArgs {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)} {c : ClassExpr}
    (h : InputNames D R c) : FreshArgs D R c := by
  cases c <;> first | trivial | exact h

theorem aux_agree (J : Interpretation d) {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)}
    (hF : Fresh D R) : ∀ (c : ClassExpr), ELShape c → InputNames D R c →
      ∀ x, classHolds (auxInterp J hF) x c ↔ classHolds J x c := by
  intro c
  induction c
  case named m =>
    intro _ hin x
    exact aux_classes_input J hF (hin.1 m (by simp [elClassNames])) x
  case intersection a b iha ihb =>
    intro hs hin x
    obtain ⟨ha, hb⟩ := hin.inter
    simp only [classHolds]
    rw [iha hs.1 ha x, ihb hs.2 hb x]
  case objectSome r c ih =>
    cases r with
    | inverse _ => intro hs; exact hs.elim
    | named r =>
      intro hs hin x
      obtain ⟨hr, hc⟩ := hin.some
      simp only [classHolds, objectHolds]
      constructor
      · rintro ⟨y, h1, h2⟩
        exact ⟨y, (aux_roles_input J hF hr x y).mp h1, (ih hs hc y).mp h2⟩
      · rintro ⟨y, h1, h2⟩
        exact ⟨y, (aux_roles_input J hF hr x y).mpr h1, (ih hs hc y).mpr h2⟩
  all_goals intro hs; exact hs.elim

theorem normExpr_shape : ∀ (c : ClassExpr) (st : NormState) (n : IRI) (st' : NormState),
    normExpr c st = some (n, st') → ELShape c
  | .named _, _, _, _, _ => trivial
  | .intersection a b, st, n, st', h => by
    simp only [normExpr] at h
    obtain ⟨⟨na, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, st2⟩, h2, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨normExpr_shape a st na st1 h1, normExpr_shape b st1 nb st2 h2⟩
  | .objectSome (.inverse _) _, _, _, _, h => by simp [normExpr] at h
  | .objectSome (.named r) fill, st, n, st', h => by
    simp only [normExpr] at h
    split at h
    · cases h
    obtain ⟨⟨nf, st1⟩, h1, _⟩ := Option.bind_eq_some_iff.mp h
    exact normExpr_shape fill st nf st1 h1
  | .complement _, _, _, _, h | .union _ _, _, _, _, h | .oneOf _, _, _, _, h
  | .objectAll _ _, _, _, _, h | .objectValue _ _, _, _, _, h | .objectSelf _, _, _, _, h
  | .objectMin _ _ _, _, _, _, h | .objectMax _ _ _, _, _, _, h
  | .objectExact _ _ _, _, _, _, h | .dataSome _ _, _, _, _, h | .dataAll _ _, _, _, _, h
  | .dataValue _ _, _, _, _, h | .dataMin _ _ _, _, _, _, h | .dataMax _ _ _, _, _, _, h
  | .dataExact _ _ _, _, _, _, h => by simp [normExpr] at h

theorem normSubClassOf_shape (c1 c2 : ClassExpr) (st st' : NormState) :
    normSubClassOf c1 c2 st = some st' → ELShape c1 ∧ ELShape c2 := by
  fun_induction normSubClassOf c1 c2 st generalizing st'
  case case1 c1 st a b ih2 ih1 =>
    intro h
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨normExpr_shape c1 st n1 st1 h1, (ih2 n1 st1 st2 h2).2, (ih1 n1 st2 st' h3).2⟩
  case case2 | case4 => intro h; cases h
  case case3 st c1 r fill _ =>
    intro h
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nf, st2⟩, h2, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨normExpr_shape c1 st n1 st1 h1, normExpr_shape fill st1 nf st2 h2⟩
  case case5 st r fill c2 _ _ _ =>
    intro h
    obtain ⟨⟨nf, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st2⟩, h2, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨normExpr_shape fill st nf st1 h1, normExpr_shape c2 st1 n2 st2 h2⟩
  case case6 st a b c2 _ _ =>
    intro h
    obtain ⟨⟨na, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st3⟩, h3, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨⟨normExpr_shape a st na st1 h1, normExpr_shape b st1 nb st2 h2⟩,
      normExpr_shape c2 st2 n2 st3 h3⟩
  case case7 st c1 c2 _ _ _ _ =>
    intro h
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st2⟩, h2, _⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨normExpr_shape c1 st n1 st1 h1, normExpr_shape c2 st1 n2 st2 h2⟩

section Forward2

variable (J : Interpretation d) {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)}
  (hF : Fresh D R)

theorem inter_aux_iff {aux na nb : IRI} {a b : ClassExpr}
    (hlk : D.lookup aux = some (.intersection a b)) (hs : ELShape (.intersection a b))
    (hin : InputNames D R (.intersection a b))
    (hna : ∀ x, (auxInterp J hF).classes na x ↔ classHolds (auxInterp J hF) x a)
    (hnb : ∀ x, (auxInterp J hF).classes nb x ↔ classHolds (auxInterp J hF) x b) (x : J.Object) :
    (auxInterp J hF).classes aux x ↔ (auxInterp J hF).classes na x ∧ (auxInterp J hF).classes nb x := by
  rw [aux_classes_key J hF hlk x, ← aux_agree J hF _ hs hin x]
  simp only [classHolds]
  rw [hna x, hnb x]

theorem some_aux_iff {aux r nf : IRI} {fill : ClassExpr}
    (hlk : D.lookup aux = some (.objectSome (.named r) fill)) (hs : ELShape (.objectSome (.named r) fill))
    (hin : InputNames D R (.objectSome (.named r) fill))
    (hnf : ∀ y, (auxInterp J hF).classes nf y ↔ classHolds (auxInterp J hF) y fill) (x : J.Object) :
    (auxInterp J hF).classes aux x ↔
      ∃ y, (auxInterp J hF).objectProperties r x y ∧ (auxInterp J hF).classes nf y := by
  rw [aux_classes_key J hF hlk x, ← aux_agree J hF _ hs hin x]
  simp only [classHolds, objectHolds]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h1, (hnf y).mpr h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, (hnf y).mp h2⟩⟩

theorem normExpr_fwd : ∀ (c : ClassExpr) (st : NormState) (n : IRI) (st' : NormState),
    normExpr c st = some (n, st') → CacheAx st → st'.clsDefs ⊆ D → FreshArgs D R c →
    AllHold (auxInterp J hF) st.axs → AllHold (auxInterp J hF) st'.axs
  | .named _, st, n, st', h, _, _, _, hall => by
    simp only [normExpr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hall
  | .intersection a b, st, n, st', h, hc, hD, hfa, hall => by
    have hin : InputNames D R (.intersection a b) := hfa
    obtain ⟨ha, hb⟩ := hin.inter
    have hshape := normExpr_shape _ _ _ _ h
    simp only [normExpr] at h
    obtain ⟨⟨na, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) a st na st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) b st1 nb st2 h2 hc1
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact normExpr_fwd b st1 nb _ h2 hc1 hD hb.freshArgs
        (normExpr_fwd a st na st1 h1 hc (hg2.clsSub hD) ha.freshArgs hall)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hD2 : st2.clsDefs ⊆ D := fun _ hx => hD (List.mem_cons_of_mem _ hx)
      have hall1 := normExpr_fwd a st na st1 h1 hc (hg2.clsSub hD2) ha.freshArgs hall
      have hall2 := normExpr_fwd b st1 nb st2 h2 hc1 hD2 hb.freshArgs hall1
      have hiff := inter_aux_iff J hF (lookup_of_mem hF.clsNodup (hD (List.mem_cons_self ..))) hshape hin
        (hs1 _ (hall2.mono hg2.axs)) (hs2 _ hall2)
      intro ea hea
      rcases List.mem_append.mp hea with hea | hea
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hea
        rcases hea with rfl | rfl | rfl
        · exact (elHolds_sub2 _ _ _ _).mpr fun x h1 h2 => (hiff x).mpr ⟨h1, h2⟩
        · exact fun x hx => ((hiff x).mp hx).1
        · exact fun x hx => ((hiff x).mp hx).2
      · exact hall2 ea hea
  | .objectSome (.inverse _) _, _, _, _, h, _, _, _, _ => by simp [normExpr] at h
  | .objectSome (.named r) fill, st, n, st', h, hc, hD, hfa, hall => by
    have hin : InputNames D R (.objectSome (.named r) fill) := hfa
    obtain ⟨hr, hfin⟩ := hin.some
    have hshape := normExpr_shape _ _ _ _ h
    simp only [normExpr] at h
    split at h
    · cases h
    obtain ⟨⟨nf, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) fill st nf st1 h1 hc
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact normExpr_fwd fill st nf _ h1 hc hD hfin.freshArgs hall
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hD1 : st1.clsDefs ⊆ D := fun _ hx => hD (List.mem_cons_of_mem _ hx)
      have hall1 := normExpr_fwd fill st nf st1 h1 hc hD1 hfin.freshArgs hall
      have hiff := some_aux_iff J hF (lookup_of_mem hF.clsNodup (hD (List.mem_cons_self ..))) hshape hin (hs1 _ hall1)
      intro ea hea
      rcases List.mem_append.mp hea with hea | hea
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hea
        rcases hea with rfl | rfl
        · exact (elHolds_existL _ _ _ _).mpr fun x y h1 h2 => (hiff x).mpr ⟨y, h1, h2⟩
        · exact (elHolds_existR _ _ _ _).mpr fun x hx => (hiff x).mp hx
      · exact hall1 ea hea
  | .complement _, _, _, _, h, _, _, _, _ | .union _ _, _, _, _, h, _, _, _, _
  | .oneOf _, _, _, _, h, _, _, _, _ | .objectAll _ _, _, _, _, h, _, _, _, _
  | .objectValue _ _, _, _, _, h, _, _, _, _ | .objectSelf _, _, _, _, h, _, _, _, _
  | .objectMin _ _ _, _, _, _, h, _, _, _, _ | .objectMax _ _ _, _, _, _, h, _, _, _, _
  | .objectExact _ _ _, _, _, _, h, _, _, _, _ | .dataSome _ _, _, _, _, h, _, _, _, _
  | .dataAll _ _, _, _, _, h, _, _, _, _ | .dataValue _ _, _, _, _, h, _, _, _, _
  | .dataMin _ _ _, _, _, _, h, _, _, _, _ | .dataMax _ _ _, _, _, _, h, _, _, _, _
  | .dataExact _ _ _, _, _, _, h, _, _, _, _ => by simp [normExpr] at h

theorem normSubClassOf_fwd (c1 c2 : ClassExpr) (st st' : NormState) :
    normSubClassOf c1 c2 st = some st' → CacheAx st → st'.clsDefs ⊆ D →
    FreshArgs D R c1 → FreshArgs D R c2 →
    (∀ x, classHolds (auxInterp J hF) x c1 → classHolds (auxInterp J hF) x c2) →
    AllHold (auxInterp J hF) st.axs → AllHold (auxInterp J hF) st'.axs := by
  fun_induction normSubClassOf c1 c2 st generalizing st'
  case case1 c1 st a b ih2 ih1 =>
    intro h hc hD hf1 hf2 hsem hall
    have hin2 : InputNames D R (.intersection a b) := hf2
    obtain ⟨ha, hb⟩ := hin2.inter
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st2, h2, h3⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
    obtain ⟨hc2, hg2, _⟩ := normSubClassOf_bwd (d := d) _ _ st1 st2 h2 hc1
    obtain ⟨_, hg3, _⟩ := normSubClassOf_bwd (d := d) _ _ st2 st' h3 hc2
    have hall1 := normExpr_fwd J hF c1 st n1 st1 h1 hc ((hg2.trans hg3).clsSub hD) hf1 hall
    have hn : ∀ x, (auxInterp J hF).classes n1 x → classHolds (auxInterp J hF) x c1 :=
      fun x hx => (hs1 _ hall1 x).mp hx
    have hall2 := ih2 n1 st1 st2 h2 hc1 (hg3.clsSub hD) trivial ha.freshArgs
      (fun x hx => (hsem x (hn x hx)).1) hall1
    exact ih1 n1 st2 st' h3 hc2 hD trivial hb.freshArgs (fun x hx => (hsem x (hn x hx)).2) hall2
  case case2 | case4 => intro h; cases h
  case case3 st c1 r fill _ =>
    intro h hc hD hf1 hf2 hsem hall
    have hin2 : InputNames D R (.objectSome (.named r) fill) := hf2
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nf, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) fill st1 nf st2 h2 hc1
    have hall1 := normExpr_fwd J hF c1 st n1 st1 h1 hc (hg2.clsSub hD) hf1 hall
    have hall2 := normExpr_fwd J hF fill st1 nf st2 h2 hc1 hD hin2.some.2.freshArgs hall1
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · refine (elHolds_existR _ _ _ _).mpr fun x hx => ?_
      obtain ⟨y, hr, hy⟩ := hsem x ((hs1 _ hall1 x).mp hx)
      exact ⟨y, hr, (hs2 _ hall2 y).mpr hy⟩
    · exact hall2 ea hea
  case case5 st r fill c2 _ _ _ =>
    intro h hc hD hf1 hf2 hsem hall
    have hin1 : InputNames D R (.objectSome (.named r) fill) := hf1
    obtain ⟨⟨nf, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) fill st nf st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) c2 st1 n2 st2 h2 hc1
    have hall1 := normExpr_fwd J hF fill st nf st1 h1 hc (hg2.clsSub hD) hin1.some.2.freshArgs hall
    have hall2 := normExpr_fwd J hF c2 st1 n2 st2 h2 hc1 hD hf2 hall1
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · refine (elHolds_existL _ _ _ _).mpr fun x y hr hy => ?_
      exact (hs2 _ hall2 x).mpr (hsem x ⟨y, hr, (hs1 _ hall1 y).mp hy⟩)
    · exact hall2 ea hea
  case case6 st a b c2 _ _ =>
    intro h hc hD hf1 hf2 hsem hall
    have hin1 : InputNames D R (.intersection a b) := hf1
    obtain ⟨ha, hb⟩ := hin1.inter
    obtain ⟨⟨na, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nb, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) a st na st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) b st1 nb st2 h2 hc1
    obtain ⟨hc3, hg3, hs3⟩ := normExpr_bwd (d := d) c2 st2 n2 st3 h3 hc2
    have hall1 := normExpr_fwd J hF a st na st1 h1 hc ((hg2.trans hg3).clsSub hD) ha.freshArgs hall
    have hall2 := normExpr_fwd J hF b st1 nb st2 h2 hc1 (hg3.clsSub hD) hb.freshArgs hall1
    have hall3 := normExpr_fwd J hF c2 st2 n2 st3 h3 hc2 hD hf2 hall2
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · refine (elHolds_sub2 _ _ _ _).mpr fun x h1 h2 => ?_
      exact (hs3 _ hall3 x).mpr (hsem x ⟨(hs1 _ hall1 x).mp h1, (hs2 _ hall2 x).mp h2⟩)
    · exact hall3 ea hea
  case case7 st c1 c2 _ _ _ _ =>
    intro h hc hD hf1 hf2 hsem hall
    obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
    obtain ⟨hc2, hg2, hs2⟩ := normExpr_bwd (d := d) c2 st1 n2 st2 h2 hc1
    have hall1 := normExpr_fwd J hF c1 st n1 st1 h1 hc (hg2.clsSub hD) hf1 hall
    have hall2 := normExpr_fwd J hF c2 st1 n2 st2 h2 hc1 hD hf2 hall1
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · exact fun x hx => (hs2 _ hall2 x).mpr (hsem x ((hs1 _ hall1 x).mp hx))
    · exact hall2 ea hea

end Forward2

theorem rolePath_append (i : Interpretation d) : ∀ (l1 l2 : List ObjectProperty) (x y : i.Object),
    rolePath i (l1 ++ l2) x y ↔ ∃ z, rolePath i l1 x z ∧ rolePath i l2 z y
  | [], l2, x, y => ⟨fun h => ⟨x, rfl, h⟩, fun ⟨z, hz, h⟩ => hz ▸ h⟩
  | r :: l1, l2, x, y => by
    simp only [List.cons_append, rolePath]
    constructor
    · rintro ⟨z, hr, hp⟩
      obtain ⟨w, h1, h2⟩ := (rolePath_append i l1 l2 z y).mp hp
      exact ⟨w, ⟨z, hr, h1⟩, h2⟩
    · rintro ⟨w, ⟨z, hr, h1⟩, h2⟩
      exact ⟨z, hr, (rolePath_append i l1 l2 z y).mpr ⟨w, h1, h2⟩⟩

theorem rolePath_snoc (i : Interpretation d) (l : List IRI) (r : IRI) (x z y : i.Object)
    (h1 : rolePath i (l.map .named) x z) (h2 : i.objectProperties r z y) :
    rolePath i ((l ++ [r]).map .named) x y := by
  rw [List.map_append]
  exact (rolePath_append i _ _ x y).mpr ⟨z, h1, y, h2, rfl⟩

theorem foldlM_fwd {α : Type} (f : NormState → α → Option NormState) (P : α → Prop)
    (Inv : NormState → Prop) (Post : NormState → Prop)
    (hpost : ∀ st st', Grows st st' → Post st' → Post st)
    (hbwd : ∀ a st st', f st a = some st' → CacheAx st → CacheAx st' ∧ Grows st st')
    (hfwd : ∀ a st st', f st a = some st' → CacheAx st → Post st' → P a → Inv st → Inv st') :
    ∀ (xs : List α) (st st' : NormState), xs.foldlM f st = some st' → CacheAx st → Post st' →
      (∀ a ∈ xs, P a) → Inv st → Inv st'
  | [], st, st', h, _, _, _, hi => by simp only [List.foldlM, pure] at h; cases h; exact hi
  | a :: xs, st, st', h, hc, hp, hP, hi => by
    simp only [List.foldlM] at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, _⟩ := hbwd a st s1 h1 hc
    obtain ⟨_, hg2, _⟩ := foldlM_bwd f (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      (fun a st st' h hc => let ⟨c, g⟩ := hbwd a st st' h hc; ⟨c, g, trivial⟩) xs s1 st' h2 hc1
    exact foldlM_fwd f P Inv Post hpost hbwd hfwd xs s1 st' h2 hc1 hp
      (fun b hb => hP b (.tail _ hb)) (hfwd a st s1 h1 hc (hpost _ _ hg2 hp) (hP a (.head _)) hi)

theorem normPairs_fwd (I : Interpretation d) : ∀ (names : List IRI) (st st' : NormState),
    normPairs (fun a b s => some { s with axs := ELAxiom.sub2 a b nothing :: s.axs }) names st =
      some st' →
    CacheAx st → names.Pairwise (fun a b => ∀ x, I.classes a x → I.classes b x → False) →
    AllHold I st.axs → AllHold I st'.axs
  | [], st, st', h, _, _, hall => by
    simp only [normPairs, Option.some.injEq] at h; subst h; exact hall
  | x :: xs, st, st', h, hc, hp, hall => by
    simp only [normPairs] at h
    obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    have hstep : ∀ y st st', (fun acc y => some { acc with axs := ELAxiom.sub2 x y nothing :: acc.axs })
        st y = some st' → CacheAx st → CacheAx st' ∧ Grows st st' := by
      intro y st st' h hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hc.push _, Grows.push _ _⟩
    obtain ⟨hc1, _⟩ := (foldlM_bwd _ (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      (fun a st st' h hc => let ⟨c, g⟩ := hstep a st st' h hc; ⟨c, g, trivial⟩) xs st s1 h1 hc).imp
        id fun h => h.1
    have hall1 := foldlM_fwd _ (fun y => ∀ z, I.classes x z → I.classes y z → False)
      (fun st => AllHold I st.axs) (fun _ => True) (fun _ _ _ _ => trivial) hstep
      (fun y st st' h _ _ hy hall => by
        simp only [Option.some.injEq] at h; subst h
        intro ea hea
        rcases List.mem_cons.mp hea with rfl | hea
        · exact (elHolds_sub2 _ _ _ _).mpr fun z h1 h2 => (hy z h1 h2).elim
        · exact hall ea hea) xs st s1 h1 hc trivial hhead hall
    exact normPairs_fwd I xs s1 st' h2 hc1 htail hall1

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hrest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right hrest b h
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem pairwise_of_rel_right {α β : Type} {R : α → β → Prop} {P : β → β → Prop}
    {Q : α → α → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ →
      (∀ a ∈ l₁, ∀ b ∈ l₁, ∀ na nb, R a na → R b nb → Q a b → P na nb) →
      l₁.Pairwise Q → l₂.Pairwise P
  | _, _, .nil, _, _ => .nil
  | _, _, .cons hab hrest, hq, hp => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    refine List.pairwise_cons.mpr ⟨fun nb hnb => ?_, pairwise_of_rel_right hrest
      (fun a ha b hb => hq a (.tail _ ha) b (.tail _ hb)) htail⟩
    obtain ⟨b, hb, hr⟩ := forall₂_mem_right hrest nb hnb
    exact hq _ (.head _) b (.tail _ hb) _ _ hab hr (hhead b hb)

theorem namesFold_shape : ∀ (cs : List ClassExpr) (acc : List IRI) (st : NormState)
    (names : List IRI) (st' : NormState),
    cs.foldlM (fun (accNames, accSt) c => do
      let (nc, accSt1) ← normExpr c accSt
      some (nc :: accNames, accSt1)) (acc, st) = some (names, st') → ∀ c ∈ cs, ELShape c
  | [], _, _, _, _, _ => by simp
  | c :: rest, acc, st, names, st', h => by
    simp only [List.foldlM] at h
    obtain ⟨⟨acc1, s1'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nc, s1⟩, hn, h1⟩ := Option.bind_eq_some_iff.mp h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact normExpr_shape _ _ _ _ hn
    · exact namesFold_shape rest _ _ _ _ h2 c' hc'

section Forward3

variable (J : Interpretation d) {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)}
  (hF : Fresh D R)

theorem namesFold_fwd : ∀ (cs : List ClassExpr) (acc : List IRI) (st : NormState)
    (names : List IRI) (st' : NormState),
    cs.foldlM (fun (accNames, accSt) c => do
      let (nc, accSt1) ← normExpr c accSt
      some (nc :: accNames, accSt1)) (acc, st) = some (names, st') → CacheAx st →
    st'.clsDefs ⊆ D → (∀ c ∈ cs, InputNames D R c) →
    AllHold (auxInterp J hF) st.axs → AllHold (auxInterp J hF) st'.axs
  | [], acc, st, names, st', h, _, _, _, hall => by
    simp only [List.foldlM, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hall
  | c :: rest, acc, st, names, st', h, hc, hD, hin, hall => by
    simp only [List.foldlM] at h
    obtain ⟨⟨acc1, s1'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nc, s1⟩, hn, h1⟩ := Option.bind_eq_some_iff.mp h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨hc1, _, _⟩ := normExpr_bwd (d := d) c st nc s1 hn hc
    obtain ⟨_, hg2, _⟩ := namesFold_bwd (d := d) rest (nc :: acc) s1 names st' h2 hc1
    have hall1 := normExpr_fwd J hF c st nc s1 hn hc (hg2.clsSub hD)
      (hin c (.head _)).freshArgs hall
    exact namesFold_fwd rest (nc :: acc) s1 names st' h2 hc1 hD (fun c hc => hin c (.tail _ hc)) hall1

theorem normChain_fwd (pre rs : List IRI) (sup : IRI) (st st' : NormState) :
    normChain pre rs sup st = some st' → CacheAx st → st'.roleDefs ⊆ R →
    (∀ r1 rest, rs = r1 :: rest →
      (∀ x y, (auxInterp J hF).objectProperties r1 x y ↔ rolePath J (pre.map .named) x y) ∧
      ∀ r ∈ rest, r ∉ R.map Prod.fst) →
    (∀ x y, rolePath J ((pre ++ rs.tail).map .named) x y → J.objectProperties sup x y) →
    sup ∉ R.map Prod.fst →
    AllHold (auxInterp J hF) st.axs → AllHold (auxInterp J hF) st'.axs := by
  fun_induction normChain pre rs sup st generalizing st'
  case case1 pre st r1 r2 =>
    intro h _ _ hhd hJ hsup hall
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨h1, hin⟩ := hhd r1 [r2] rfl
    have hr2 := hin r2 (.head _)
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · refine (elHolds_roleChain _ _ _ _).mpr fun x z y hxz hzy => ?_
      refine (aux_roles_input J hF hsup x y).mpr (hJ x y ?_)
      exact rolePath_snoc J pre r2 x z y ((h1 x z).mp hxz) ((aux_roles_input J hF hr2 z y).mp hzy)
    · exact hall ea hea
  case case2 pre st r1 r2 r3 rest aux st1 ih =>
    intro h hc hR hhd hJ hsup hall
    obtain ⟨h1, hin⟩ := hhd r1 (r2 :: r3 :: rest) rfl
    have hr2 := hin r2 (.head _)
    have hc1 : CacheAx st1 := hc.mono rfl rfl fun _ h => .tail _ h
    obtain ⟨_, hg2, _⟩ := normChain_bwd (d := d) _ _ sup st1 st' h hc1
    have hR1 : st1.roleDefs ⊆ R := hg2.roleSub hR
    have hlk : R.lookup aux = some (pre ++ [r2]) := lookup_of_mem hF.roleNodup (hR1 (List.mem_cons_self ..))
    have haux := aux_roles_key J hF hlk
    have hall1 : AllHold (auxInterp J hF) st1.axs := by
      intro ea hea
      rcases List.mem_cons.mp hea with rfl | hea
      · refine (elHolds_roleChain _ _ _ _).mpr fun x z y hxz hzy => ?_
        exact (haux x y).mpr
          (rolePath_snoc J pre r2 x z y ((h1 x z).mp hxz) ((aux_roles_input J hF hr2 z y).mp hzy))
      · exact hall ea hea
    refine ih st' h hc1 hR ?_ ?_ hsup hall1
    · intro r1' rest' he
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨haux, fun r hr => hin r (.tail _ hr)⟩
    · intro x y hp
      apply hJ x y
      simpa [List.append_assoc] using hp
  case case3 => intro h; cases h

end Forward3

section Forward4

variable (J : Interpretation d) {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)}
  (hF : Fresh D R)

theorem inputNames_of_mem {cs : List ClassExpr} {c : ClassExpr} (hc : c ∈ cs)
    (hcn : ∀ m ∈ cs.flatMap elClassNames, m ∉ D.map Prod.fst)
    (hrn : ∀ r ∈ cs.flatMap elRoleNames, r ∉ R.map Prod.fst) : InputNames D R c :=
  ⟨fun m hm => hcn m (List.mem_flatMap.mpr ⟨c, hc, hm⟩),
   fun r hr => hrn r (List.mem_flatMap.mpr ⟨c, hc, hr⟩)⟩

theorem normAxiom_fwd (a : Axiom) (st st' : NormState) :
    normAxiom a st = some st' → CacheAx st → st'.clsDefs ⊆ D → st'.roleDefs ⊆ R →
    (∀ m ∈ axiomELClassNames a, m ∉ D.map Prod.fst) →
    (∀ r ∈ axiomELRoleNames a, r ∉ R.map Prod.fst) →
    axiomHolds J a → AllHold (auxInterp J hF) st.axs → AllHold (auxInterp J hF) st'.axs := by
  cases a
  case subClassOf c1 c2 =>
    intro h hc hD _ hcn hrn hJ hall
    by_cases hcomp : ∃ c2', c2 = .complement c2'
    · obtain ⟨c2', rfl⟩ := hcomp
      have hin1 : InputNames D R c1 := ⟨fun m hm => hcn m (by simp [axiomELClassNames, hm]),
        fun r hr => hrn r (by simp [axiomELRoleNames, hr])⟩
      have hin2 : InputNames D R c2' := ⟨fun m hm => hcn m (by simp [axiomELClassNames, elClassNames, hm]),
        fun r hr => hrn r (by simp [axiomELRoleNames, elRoleNames, hr])⟩
      simp only [normAxiom] at h
      obtain ⟨⟨n1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨n2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hc1, hg1, hs1⟩ := normExpr_bwd (d := d) c1 st n1 st1 h1 hc
      obtain ⟨_, hg2, hs2⟩ := normExpr_bwd (d := d) c2' st1 n2 st2 h2 hc1
      have hs1' := normExpr_shape c1 st n1 st1 h1
      have hs2' := normExpr_shape c2' st1 n2 st2 h2
      have hall1 := normExpr_fwd J hF c1 st n1 st1 h1 hc (hg2.clsSub hD) hin1.freshArgs hall
      have hall2 := normExpr_fwd J hF c2' st1 n2 st2 h2 hc1 hD hin2.freshArgs hall1
      intro ax hax
      rcases List.mem_cons.mp hax with rfl | hax
      · refine (elHolds_sub2 (auxInterp J hF) n1 n2 nothing).mpr fun x hx1 hx2 => ?_
        have h1J := (aux_agree J hF c1 hs1' hin1 x).mp ((hs1 (auxInterp J hF) (hall2.mono hg2.axs) x).mp hx1)
        have h2J := (aux_agree J hF c2' hs2' hin2 x).mp ((hs2 (auxInterp J hF) hall2 x).mp hx2)
        exact absurd h2J (hJ x h1J)
      · exact hall2 ax hax
    · have hna : normSubClassOf c1 c2 st = some st' := by
        cases c2 with
        | complement c2' => exact absurd ⟨c2', rfl⟩ hcomp
        | _ => exact h
      have hin1 : InputNames D R c1 := ⟨fun m hm => hcn m (by simp [axiomELClassNames, hm]),
        fun r hr => hrn r (by simp [axiomELRoleNames, hr])⟩
      have hin2 : InputNames D R c2 := ⟨fun m hm => hcn m (by simp [axiomELClassNames, hm]),
        fun r hr => hrn r (by simp [axiomELRoleNames, hr])⟩
      obtain ⟨hs1, hs2⟩ := normSubClassOf_shape c1 c2 st st' hna
      exact normSubClassOf_fwd J hF c1 c2 st st' hna hc hD hin1.freshArgs hin2.freshArgs
        (fun x hx => (aux_agree J hF c2 hs2 hin2 x).mpr (hJ x ((aux_agree J hF c1 hs1 hin1 x).mp hx)))
        hall
  case equivalentClasses cs =>
    intro h hc hD _ hcn hrn hJ hall
    have hin : ∀ c ∈ cs, InputNames D R c := fun c hc => inputNames_of_mem hc hcn hrn
    rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
    · simp only [normAxiom, Option.some.injEq] at h; subst h; exact hall
    · simp only [normAxiom, Option.some.injEq] at h; subst h; exact hall
    · simp only [normAxiom] at h
      obtain ⟨⟨n0, st0⟩, h0, hfold⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hc0, _, hs0⟩ := normExpr_bwd (d := d) c0 st n0 st0 h0 hc
      have hstep : ∀ c st st', (fun acc c => do
            let st1 ← normSubClassOf (.named n0) c acc
            normSubClassOf c (.named n0) st1) st c = some st' →
          CacheAx st → CacheAx st' ∧ Grows st st' := by
        intro c st st' h hc
        obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hc1, hg1, _⟩ := normSubClassOf_bwd (d := d) _ _ st s1 h1 hc
        obtain ⟨hc2, hg2, _⟩ := normSubClassOf_bwd (d := d) _ _ s1 st' h2 hc1
        exact ⟨hc2, hg1.trans hg2⟩
      obtain ⟨_, hg1, _⟩ := foldlM_bwd _ (fun _ _ => True) (fun _ _ _ _ _ => trivial)
        (fun a st st' h hc => let ⟨c, g⟩ := hstep a st st' h hc; ⟨c, g, trivial⟩) _ st0 st' hfold hc0
      have hall0 := normExpr_fwd J hF c0 st n0 st0 h0 hc (hg1.clsSub hD)
        (hin c0 (.head _)).freshArgs hall
      have hn0 : ∀ x, (auxInterp J hF).classes n0 x ↔ classHolds J x c0 := fun x =>
        (hs0 _ hall0 x).trans (aux_agree J hF c0 (normExpr_shape _ _ _ _ h0) (hin c0 (.head _)) x)
      refine foldlM_fwd _ (fun c => c ∈ c0 :: c1 :: rest) (fun st => AllHold (auxInterp J hF) st.axs)
        (fun st => st.clsDefs ⊆ D) (fun _ _ hg h => hg.clsSub h) hstep ?_ _ st0 st' hfold hc0 hD
        (fun c hc => .tail _ hc) hall0
      intro c st st' h hc hpost hmem hall
      obtain ⟨s1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hc1, _, _⟩ := normSubClassOf_bwd (d := d) _ _ st s1 h1 hc
      obtain ⟨_, hg2, _⟩ := normSubClassOf_bwd (d := d) _ _ s1 st' h2 hc1
      have hsc := (normSubClassOf_shape _ _ _ _ h1).2
      have hcI : ∀ x, classHolds (auxInterp J hF) x c ↔ classHolds J x c :=
        aux_agree J hF c hsc (hin c hmem)
      have heq : ∀ x, classHolds J x c0 ↔ classHolds J x c := hJ c0 (.head _) c hmem
      have hall1 := normSubClassOf_fwd J hF (.named n0) c st s1 h1 hc (hg2.clsSub hpost) trivial
        (hin c hmem).freshArgs (fun x hx => (hcI x).mpr ((heq x).mp ((hn0 x).mp hx))) hall
      exact normSubClassOf_fwd J hF c (.named n0) s1 st' h2 hc1 hpost (hin c hmem).freshArgs trivial
        (fun x hx => (hn0 x).mpr ((heq x).mpr ((hcI x).mp hx))) hall1
  case disjointClasses cs =>
    intro h hc hD _ hcn hrn hJ hall
    have hin : ∀ c ∈ cs, InputNames D R c := fun c hc => inputNames_of_mem hc hcn hrn
    simp only [normAxiom] at h
    obtain ⟨⟨names, st1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc1, _, ns, hnames, hrel⟩ := namesFold_bwd (d := d) cs [] st names st1 h1 hc
    have hshape := namesFold_shape cs [] st names st1 h1
    simp only [List.append_nil] at hnames; subst hnames
    rw [List.reverse_reverse] at h2
    obtain ⟨_, hg2, _⟩ := normPairs_bwd ns st1 st' h2 hc1
    have hall1 := namesFold_fwd J hF cs [] st ns.reverse st1 h1 hc (hg2.clsSub hD) hin hall
    refine normPairs_fwd (auxInterp J hF) ns st1 st' h2 hc1 ?_ hall1
    refine pairwise_of_rel_right hrel (fun a ha b hb na nb hra hrb hab x hxa hxb => ?_) hJ
    have hia := (hra _ hall1 x).mp hxa
    have hib := (hrb _ hall1 x).mp hxb
    exact hab x ⟨(aux_agree J hF a (hshape a ha) (hin a ha) x).mp hia,
      (aux_agree J hF b (hshape b hb) (hin b hb) x).mp hib⟩
  case subObjectProperty r s =>
    intro h _ _ _ _ hrn hJ hall
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sn, hs, h2⟩ := Option.bind_eq_some_iff.mp h1
    have er := (checkNamedObjProp_some hr).1
    have es := (checkNamedObjProp_some hs).1
    subst er es
    simp only [Option.some.injEq] at h2; subst h2
    have hri : rn ∉ R.map Prod.fst := hrn rn (by simp [axiomELRoleNames, objPropNames])
    have hsi : sn ∉ R.map Prod.fst := hrn sn (by simp [axiomELRoleNames, objPropNames])
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · exact fun x y hxy => (aux_roles_input J hF hsi x y).mpr
        (hJ x y ((aux_roles_input J hF hri x y).mp hxy))
    · exact hall ea hea
  case equivalentObjectProperties rs =>
    intro h hc _ _ _ hrn hJ hall
    rcases rs with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
    · simp only [normAxiom, Option.some.injEq] at h; subst h; exact hall
    · simp only [normAxiom, Option.some.injEq] at h; subst h; exact hall
    · simp only [normAxiom] at h
      obtain ⟨n0, hn0, hfold⟩ := Option.bind_eq_some_iff.mp h
      have e0 := (checkNamedObjProp_some hn0).1
      subst e0
      have hi0 : n0 ∉ R.map Prod.fst := hrn n0 (by simp [axiomELRoleNames, objPropNames])
      have hstep : ∀ r st st', (fun acc r => do
            let nr ← checkNamedObjProp r
            some { acc with axs := ELAxiom.roleSub n0 nr :: ELAxiom.roleSub nr n0 :: acc.axs })
            st r = some st' → CacheAx st → CacheAx st' ∧ Grows st st' := by
        intro r st st' h hc
        obtain ⟨nr, _, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.some.injEq] at h; subst h
        exact ⟨hc.mono rfl rfl fun _ h => .tail _ (.tail _ h),
          ⟨fun _ h => .tail _ (.tail _ h), List.suffix_refl _, List.suffix_refl _⟩⟩
      refine foldlM_fwd _ (fun r => r ∈ ObjectProperty.named n0 :: r1 :: rest)
        (fun st => AllHold (auxInterp J hF) st.axs) (fun _ => True) (fun _ _ _ _ => trivial) hstep
        ?_ _ st st' hfold hc trivial (fun r hr => .tail _ hr) hall
      intro r st st' h _ _ hmem hall
      obtain ⟨nr, hnr, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.some.injEq] at h; subst h
      have er := (checkNamedObjProp_some hnr).1
      subst er
      have hir : nr ∉ R.map Prod.fst :=
        hrn nr (List.mem_flatMap.mpr ⟨_, hmem, by simp [objPropNames]⟩)
      have heq := hJ (.named n0) (.head _) (.named nr) hmem
      intro ea hea
      rcases List.mem_cons.mp hea with rfl | hea
      · exact fun x y hxy => (aux_roles_input J hF hir x y).mpr
          ((heq x y).mp ((aux_roles_input J hF hi0 x y).mp hxy))
      rcases List.mem_cons.mp hea with rfl | hea
      · exact fun x y hxy => (aux_roles_input J hF hi0 x y).mpr
          ((heq x y).mpr ((aux_roles_input J hF hir x y).mp hxy))
      · exact hall ea hea
  case transitiveObjectProperty r =>
    intro h _ _ _ _ hrn hJ hall
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h1⟩ := Option.bind_eq_some_iff.mp h
    have er := (checkNamedObjProp_some hr).1
    subst er
    simp only [Option.some.injEq] at h1; subst h1
    have hri : rn ∉ R.map Prod.fst := hrn rn (by simp [axiomELRoleNames, objPropNames])
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · refine (elHolds_roleChain _ _ _ _).mpr fun x z y hxz hzy => ?_
      exact (aux_roles_input J hF hri x y).mpr
        (hJ x z y ((aux_roles_input J hF hri x z).mp hxz) ((aux_roles_input J hF hri z y).mp hzy))
    · exact hall ea hea
  case subObjectPropertyChain rs s =>
    intro h hc _ hR _ hrn hJ hall
    simp only [normAxiom] at h
    obtain ⟨rns, hrs, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨sn, hs, h2⟩ := Option.bind_eq_some_iff.mp h1
    have es := (checkNamedObjProp_some hs).1
    have ers := mapM_checkNamedObjProp rs rns hrs
    subst es ers
    have hin : ∀ r ∈ rns, r ∉ R.map Prod.fst := fun r hr =>
      hrn r (by simp only [axiomELRoleNames, List.mem_append, List.mem_flatMap, List.mem_map]
                left; exact ⟨_, ⟨r, hr, rfl⟩, by simp [objPropNames]⟩)
    have hsi : sn ∉ R.map Prod.fst := hrn sn (by simp [axiomELRoleNames, objPropNames])
    rcases rns with _ | ⟨r1, rest⟩
    · cases h2
    · refine normChain_fwd J hF [r1] (r1 :: rest) sn st st' h2 hc hR ?_ ?_ hsi hall
      · intro r1' rest' he
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨fun x y => ?_, fun r hr => hin r (.tail _ hr)⟩
        rw [aux_roles_input J hF (hin r1 (.head _)) x y]
        exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, he⟩ => he ▸ hz⟩
      · intro x y hp
        exact hJ x y hp
  case objectPropertyDomain r c =>
    intro h hc hD _ hcn hrn hJ hall
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨nc, st1⟩, hn, h2⟩ := Option.bind_eq_some_iff.mp h1
    have er := (checkNamedObjProp_some hr).1
    subst er
    simp only [Option.some.injEq] at h2; subst h2
    have hri : rn ∉ R.map Prod.fst := hrn rn (by simp [axiomELRoleNames, objPropNames])
    have hin : InputNames D R c := ⟨fun m hm => hcn m (by simpa [axiomELClassNames] using hm),
      fun r hr => hrn r (by simp [axiomELRoleNames, hr])⟩
    obtain ⟨_, _, hs1⟩ := normExpr_bwd (d := d) c st nc st1 hn hc
    have hall1 := normExpr_fwd J hF c st nc st1 hn hc hD hin.freshArgs hall
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · refine (elHolds_existL _ _ _ _).mpr fun x y hxy _ => ?_
      exact (hs1 _ hall1 x).mpr ((aux_agree J hF c (normExpr_shape _ _ _ _ hn) hin x).mpr
        (hJ x y ((aux_roles_input J hF hri x y).mp hxy)))
    · exact hall1 ea hea
  case reflexiveObjectProperty r =>
    intro h _ _ _ _ hrn hJ hall
    simp only [normAxiom] at h
    obtain ⟨rn, hr, h1⟩ := Option.bind_eq_some_iff.mp h
    have er := (checkNamedObjProp_some hr).1
    subst er
    simp only [Option.some.injEq] at h1; subst h1
    have hri : rn ∉ R.map Prod.fst := hrn rn (by simp [axiomELRoleNames, objPropNames])
    intro ea hea
    rcases List.mem_cons.mp hea with rfl | hea
    · exact fun x => (aux_roles_input J hF hri x x).mpr (hJ x)
    · exact hall ea hea
  all_goals intro h; simp [normAxiom] at h

end Forward4

/-! ## 4. Freshness and the main theorem -/

theorem insertAll_contains : ∀ (seen : Std.HashSet IRI) (xs : List IRI) (x : IRI),
    (x ∈ xs ∨ seen.contains x = true) → (insertAll seen xs).contains x = true
  | seen, [], x, h => by simpa [insertAll] using h
  | seen, y :: ys, x, h => by
    show (insertAll (seen.insert y) ys).contains x = true
    apply insertAll_contains (seen.insert y) ys x
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right; simp
      · left; exact h
    · right; simp [h]

theorem freshKeys_spec : ∀ (seen : Std.HashSet IRI) (ks : List IRI), freshKeys seen ks = true →
    ks.Nodup ∧ ∀ k ∈ ks, seen.contains k = false
  | _, [], _ => ⟨List.nodup_nil, by simp⟩
  | seen, k :: ks, h => by
    simp only [freshKeys, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hk, hrest⟩ := h
    obtain ⟨hnd, hfresh⟩ := freshKeys_spec (seen.insert k) ks hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun k' hk' => ?_⟩
    · have := hfresh k hm
      simp at this
    · rcases List.mem_cons.mp hk' with rfl | hk'
      · exact hk
      · have := hfresh k' hk'
        simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
        exact this.2

theorem fresh_of_auxNamesFresh {o : Ontology} {st : NormState} {extra : List IRI}
    (h : auxNamesFresh o st extra = true) :
    ∃ _ : Fresh st.clsDefs st.roleDefs,
      (∀ a ∈ o, ∀ m ∈ axiomELClassNames a, m ∉ st.clsDefs.map Prod.fst) ∧
      (∀ a ∈ o, ∀ r ∈ axiomELRoleNames a, r ∉ st.roleDefs.map Prod.fst) ∧
      (∀ m ∈ extra, m ∉ st.clsDefs.map Prod.fst) := by
  simp only [auxNamesFresh, Bool.and_eq_true] at h
  obtain ⟨hc, hr⟩ := h
  obtain ⟨hcnd, hcf⟩ := freshKeys_spec _ _ hc
  obtain ⟨hrnd, hrf⟩ := freshKeys_spec _ _ hr
  have notc : ∀ m, (m ∈ thing :: nothing :: (o.flatMap axiomELClassNames ++ extra)) →
      m ∉ st.clsDefs.map Prod.fst := fun m hm hk => by
    have := hcf m hk
    rw [insertAll_contains _ _ m (.inl hm)] at this
    cases this
  have notr : ∀ m, (m ∈ topObjectProperty :: bottomObjectProperty :: o.flatMap axiomELRoleNames) →
      m ∉ st.roleDefs.map Prod.fst := fun m hm hk => by
    have := hrf m hk
    rw [insertAll_contains _ _ m (.inl hm)] at this
    cases this
  exact ⟨⟨hcnd, hrnd, notc _ (.head _), notc _ (.tail _ (.head _)), notr _ (.head _),
      notr _ (.tail _ (.head _))⟩,
    fun a ha m hm => notc m (.tail _ (.tail _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩)))),
    fun a ha r hr => notr r (.tail _ (.tail _ (List.mem_flatMap.mpr ⟨a, ha, hr⟩))),
    fun m hm => notc m (.tail _ (.tail _ (List.mem_append_right _ hm)))⟩

/-- A model of the input gives a model of the normalized axioms. -/
theorem normalizeEL_sat_fwd {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    Satisfiable d o → Satisfiable d (elOntology axs) := by
  obtain ⟨st, hfold, hfresh, rfl⟩ := normalizeEL_spec h
  obtain ⟨hF, hcls, hrole, -⟩ := fresh_of_auxNamesFresh hfresh
  rintro ⟨i, assign, hsat⟩
  have hall := foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ o)
    (fun s => AllHold (auxInterp (i.withAnonymous assign) hF) s.axs)
    (fun s => s.clsDefs ⊆ st.clsDefs ∧ s.roleDefs ⊆ st.roleDefs)
    (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
    (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
    (fun a s s' h hc hp ha hall => normAxiom_fwd (i.withAnonymous assign) hF a s s' h hc hp.1 hp.2
      (hcls a ha) (hrole a ha) (hsat a ha) hall)
    o {} st hfold cacheAx_empty ⟨fun _ h => h, fun _ h => h⟩ (fun _ ha => ha)
    (fun _ h => by cases h)
  refine ⟨auxInterp (i.withAnonymous assign) hF, satisfies_models fun ax hax => ?_⟩
  obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
  exact hall ea (List.mem_reverse.mp hea)

/-- `normalizeEL` preserves satisfiability under every datatype map. -/
theorem normalizeEL_sat_iff {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) :
    Satisfiable d (elOntology axs) ↔ Satisfiable d o :=
  ⟨normalizeEL_sat_bwd h, normalizeEL_sat_fwd h⟩

/-- Subsumptions between classes the caller listed carry over through `normalizeEL`, under every
    datatype map: no auxiliary class is one of them. -/
theorem normalizeEL_entails_sub_iff {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) {a b : IRI} (ha : a ∈ extra) (hb : b ∈ extra ∨ b = nothing) :
    Entails d (elOntology axs) [.subClassOf (.named a) (.named b)] ↔
      Entails d o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨st, hfold, hfresh, rfl⟩ := normalizeEL_spec h
  obtain ⟨hF, hcls, hrole, hextra⟩ := fresh_of_auxNamesFresh hfresh
  have hbK : b ∉ st.clsDefs.map Prod.fst := by
    rcases hb with hb | rfl
    · exact hextra b hb
    · exact hF.nothing
  constructor
  · rintro he i ⟨assign, hsat⟩
    let J := i.withAnonymous assign
    have hall := foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ o)
      (fun s => AllHold (auxInterp J hF) s.axs)
      (fun s => s.clsDefs ⊆ st.clsDefs ∧ s.roleDefs ⊆ st.roleDefs)
      (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
      (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
      (fun a s s' h hc hp ha hall => normAxiom_fwd J hF a s s' h hc hp.1 hp.2
        (hcls a ha) (hrole a ha) (hsat a ha) hall)
      o {} st hfold cacheAx_empty ⟨fun _ h => h, fun _ h => h⟩ (fun _ ha => ha)
      (fun _ h => by cases h)
    have hm : models (auxInterp J hF) (elOntology st.axs.reverse) :=
      satisfies_models fun ax hax => by
        obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
        exact hall ea (List.mem_reverse.mp hea)
    obtain ⟨assign2, hq⟩ := he _ hm
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    have h1 := (aux_classes_input J hF (hextra a ha) x).mpr hx
    have h2 := hq _ (List.mem_singleton_self _) x h1
    exact (aux_classes_input J hF hbK x).mp h2
  · rintro he j ⟨assign, hsat⟩
    obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
      (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
      (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
      (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
    have hso : satisfies (j.withAnonymous assign) o :=
      fun a ha => hs a ha _ (allHold_of_satisfies hsat)
    obtain ⟨assign2, hq⟩ := he _ (satisfies_models hso)
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    exact hq _ (List.mem_singleton_self _) x hx

/-- `axs` is an EL normal form of `o`: it says the same about the classes in `extra`, and its models
    are models of `o`. -/
structure ELNormalForm (d : DatatypeMap) (o : Ontology) (extra : List IRI) (axs : List ELAxiom) :
    Prop where
  bwd : ∀ i : Interpretation d, satisfies i (elOntology axs) → satisfies i o
  sat : Satisfiable d (elOntology axs) ↔ Satisfiable d o
  sub : ∀ {a b : IRI}, a ∈ extra → (b ∈ extra ∨ b = nothing) →
    (Entails d (elOntology axs) [.subClassOf (.named a) (.named b)] ↔
      Entails d o [.subClassOf (.named a) (.named b)])

theorem ELNormalForm.of_aux {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    {D : List (IRI × ClassExpr)} {R : List (IRI × List IRI)} (hF : Fresh D R)
    (hbwd : ∀ i : Interpretation d, satisfies i (elOntology axs) → satisfies i o)
    (hfwd : ∀ J : Interpretation d, satisfies J o → satisfies (auxInterp J hF) (elOntology axs))
    (hextra : ∀ m ∈ extra, m ∉ D.map Prod.fst) : ELNormalForm d o extra axs := by
  refine ⟨hbwd, ⟨?_, ?_⟩, fun {a b} ha hb => ⟨?_, ?_⟩⟩
  · rintro ⟨i, assign, h⟩
    exact ⟨i, assign, hbwd _ h⟩
  · rintro ⟨i, assign, h⟩
    exact ⟨_, satisfies_models (hfwd _ h)⟩
  · rintro he i ⟨assign, hsat⟩
    obtain ⟨assign2, hq⟩ := he _ (satisfies_models (hfwd _ hsat))
    have hbK : b ∉ D.map Prod.fst := by
      rcases hb with hb | rfl
      · exact hextra b hb
      · exact hF.nothing
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    have h1 := (aux_classes_input (i.withAnonymous assign) hF (hextra a ha) x).mpr hx
    have h2 := hq _ (List.mem_singleton_self _) x h1
    exact (aux_classes_input (i.withAnonymous assign) hF hbK x).mp h2
  · rintro he j ⟨assign, hsat⟩
    obtain ⟨assign2, hq⟩ := he _ (satisfies_models (hbwd _ hsat))
    refine ⟨assign, fun q hq' => ?_⟩
    rw [List.mem_singleton.mp hq']
    intro x hx
    exact hq _ (List.mem_singleton_self _) x hx

theorem normalizeEL_bwd {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) {i : Interpretation d}
    (hi : satisfies i (elOntology axs)) : satisfies i o := by
  obtain ⟨st, hfold, _, rfl⟩ := normalizeEL_spec h
  obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
    (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
    (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
    (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
  exact fun a ha => hs a ha _ (allHold_of_satisfies hi)

theorem normalizeEL_normalForm {o : Ontology} {extra : List IRI} {axs : List ELAxiom}
    (h : normalizeEL o extra = some axs) : ELNormalForm d o extra axs :=
  ⟨fun _ hi => normalizeEL_bwd h hi, normalizeEL_sat_iff h, normalizeEL_entails_sub_iff h⟩

/-- The normalized axioms of `o` with the auxiliary names they define. Every model of `o` extends
    to a model of `axs` that agrees with it on assertions without an auxiliary name, so assertions
    can be added to `o` after it was normalized. -/
structure ELBase (o : Ontology) where
  axs : List ELAxiom
  clsKeys : List IRI
  roleKeys : List IRI
  bwd : ∀ {d : DatatypeMap} (i : Interpretation d), satisfies i (elOntology axs) → satisfies i o
  fwd : ∀ {d : DatatypeMap} (J : Interpretation d), satisfies J o →
    ∃ I : Interpretation d, satisfies I (elOntology axs) ∧
      (∀ c a, c ∉ clsKeys → (axiomHolds I (.classAssertion (.named c) (.named a)) ↔
        axiomHolds J (.classAssertion (.named c) (.named a)))) ∧
      (∀ r a b, r ∉ roleKeys → (axiomHolds I (.objectAssertion (.named r) (.named a) (.named b)) ↔
        axiomHolds J (.objectAssertion (.named r) (.named a) (.named b)))) ∧
      (∀ r a b, r ∉ roleKeys →
        (axiomHolds I (.negativeObjectAssertion (.named r) (.named a) (.named b)) ↔
          axiomHolds J (.negativeObjectAssertion (.named r) (.named a) (.named b))))

def ELBase.build (o : Ontology) : Option (ELBase o) :=
  match hfold : o.foldlM (fun acc a => normAxiom a acc) {} with
  | none => none
  | some st => if hfresh : auxNamesFresh o st = true then
      some {
        axs := st.axs.reverse
        clsKeys := st.clsDefs.map Prod.fst
        roleKeys := st.roleDefs.map Prod.fst
        bwd := fun {d} i hi => by
          obtain ⟨_, _, hs⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
            (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
            (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
            (fun a st st' h hc => normAxiom_bwd a st st' h hc) o {} st hfold cacheAx_empty
          exact fun a ha => hs a ha _ (allHold_of_satisfies hi)
        fwd := fun {d} J hJ => by
          obtain ⟨hF, hcls, hrole, -⟩ := fresh_of_auxNamesFresh hfresh
          have hall := foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ o)
            (fun s => AllHold (auxInterp J hF) s.axs)
            (fun s => s.clsDefs ⊆ st.clsDefs ∧ s.roleDefs ⊆ st.roleDefs)
            (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
            (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
            (fun a s s' h hc hp ha hall => normAxiom_fwd J hF a s s' h hc hp.1 hp.2
              (hcls a ha) (hrole a ha) (hJ a ha) hall)
            o {} st hfold cacheAx_empty ⟨fun _ h => h, fun _ h => h⟩ (fun _ ha => ha)
            (fun _ h => by cases h)
          refine ⟨auxInterp J hF, fun ax hax => ?_, fun c a hc => aux_classes_input J hF hc _,
            fun r a b hr => aux_roles_input J hF hr _ _,
            fun r a b hr => not_congr (aux_roles_input J hF hr _ _)⟩
          obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
          exact hall ea (List.mem_reverse.mp hea) }
    else none

/-! ## 5. Normalization in independent chunks -/

/-- Normalize one chunk, numbering its auxiliary names from `base`. -/
def normChunk (base : Nat) (chunk : List Axiom) : Option NormState :=
  if chunk.any axiomHasReservedELPrefix then none
  else chunk.foldlM (fun acc a => normAxiom a acc) { nextId := base }

/-- The auxiliary names of all chunks together are distinct and fresh, as `auxNamesFresh`. The
    five checks run in parallel. -/
def chunksFresh (chunks : List (List Axiom)) (states : List NormState) (extra : List IRI) : Bool :=
  let D := states.flatMap fun st => st.clsDefs.map Prod.fst
  let R := states.flatMap fun st => st.roleDefs.map Prod.fst
  let clsNodup := Task.spawn fun () => freshKeys (insertAll {} [thing, nothing]) D
  let roleNodup := Task.spawn fun () => freshKeys (insertAll {} [topObjectProperty, bottomObjectProperty]) R
  let defCls := insertAll {} D
  let defRoles := insertAll {} R
  let noCls := D.isEmpty
  let noRoles := R.isEmpty
  let names := chunks.map fun chunk => Task.spawn fun () => chunk.all fun a =>
    (noCls || (axiomELClassNames a).all fun m => !defCls.contains m) &&
    (noRoles || (axiomELRoleNames a).all fun r => !defRoles.contains r)
  (noCls || extra.all fun m => !defCls.contains m) &&
    clsNodup.get && roleNodup.get && names.all fun t => t.get

theorem chunksFresh_spec {chunks : List (List Axiom)} {states : List NormState} {extra : List IRI}
    (h : chunksFresh chunks states extra = true) :
    ∃ _ : Fresh (states.flatMap (·.clsDefs)) (states.flatMap (·.roleDefs)),
      (∀ c ∈ chunks, ∀ a ∈ c, ∀ m ∈ axiomELClassNames a,
        m ∉ (states.flatMap (·.clsDefs)).map Prod.fst) ∧
      (∀ c ∈ chunks, ∀ a ∈ c, ∀ r ∈ axiomELRoleNames a,
        r ∉ (states.flatMap (·.roleDefs)).map Prod.fst) ∧
      (∀ m ∈ extra, m ∉ (states.flatMap (·.clsDefs)).map Prod.fst) := by
  simp only [chunksFresh, Task.spawn, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp_apply, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨hex, hc⟩, hr⟩, hn⟩ := h
  rw [← List.map_flatMap] at hex hc hr hn
  rw [← List.map_flatMap] at hn
  generalize hDe : (states.flatMap fun st => st.clsDefs).map Prod.fst = D at hex hc hn
  generalize hRe : (states.flatMap fun st => st.roleDefs).map Prod.fst = R at hr hn
  have hD : ∀ m, (D = [] ∨ (insertAll {} D).contains m = false) → m ∉ D := by
    rintro m (h | h) hm
    · rw [h] at hm; cases hm
    · rw [insertAll_contains _ _ _ (.inl hm)] at h; cases h
  have hR : ∀ m, (R = [] ∨ (insertAll {} R).contains m = false) → m ∉ R := by
    rintro m (h | h) hm
    · rw [h] at hm; cases hm
    · rw [insertAll_contains _ _ _ (.inl hm)] at h; cases h
  obtain ⟨hcnd, hcf⟩ := freshKeys_spec _ _ hc
  obtain ⟨hrnd, hrf⟩ := freshKeys_spec _ _ hr
  have notc : ∀ m, m ∈ [thing, nothing] → m ∉ D := fun m hm hk => by
    have := hcf m hk
    rw [insertAll_contains _ _ m (.inl hm)] at this; cases this
  have notr : ∀ m, m ∈ [topObjectProperty, bottomObjectProperty] → m ∉ R := fun m hm hk => by
    have := hrf m hk
    rw [insertAll_contains _ _ m (.inl hm)] at this; cases this
  subst hDe hRe
  exact ⟨⟨hcnd, hrnd, notc _ (.head _), notc _ (.tail _ (.head _)), notr _ (.head _),
      notr _ (.tail _ (.head _))⟩,
    fun c hc a ha m hm => hD m ((hn c hc a ha).1.imp id fun h => h m hm),
    fun c hc a ha r hr => hR r ((hn c hc a ha).2.imp id fun h => h r hr),
    fun m hm => hD m (hex.imp id fun h => h m hm)⟩

/-- Normalize the chunks in parallel, each with its own range of auxiliary numbers. -/
def normalizeELChunks (chunks : List (List Axiom)) (extra : List IRI) : Option (List ELAxiom) :=
  let tasks := chunks.zipIdx.map fun (chunk, w) =>
    Task.spawn fun () => normChunk (w * 1000000000) chunk
  match tasks.mapM Task.get with
  | none => none
  | some states =>
    if chunksFresh chunks states extra then
      some (states.foldr (fun st out => st.axs.reverseAux out) [])
    else none

private theorem mapM_some_mem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys →
      (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y)
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [pure, Option.some.injEq] at h; subst h
    obtain ⟨h1, h2⟩ := mapM_some_mem hz
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨y, .head _, hy⟩
      · obtain ⟨v, hv, h⟩ := h1 u hu; exact ⟨v, .tail _ hv, h⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨x, .head _, hy⟩
      · obtain ⟨u, hu, h⟩ := h2 v hv; exact ⟨u, .tail _ hu, h⟩

private theorem mem_foldr_axs {ea : ELAxiom} : ∀ {states : List NormState},
    ea ∈ states.foldr (fun st out => st.axs.reverseAux out) [] ↔ ∃ st ∈ states, ea ∈ st.axs
  | [] => by simp
  | st :: states => by
    rw [List.foldr_cons, List.reverseAux_eq, List.mem_append, List.mem_reverse, mem_foldr_axs]
    simp

/-- **Chunked normalization is exact**: `normalizeELChunks` gives a normal form of all chunks
    together. -/
theorem normalizeELChunks_normalForm {chunks : List (List Axiom)} {extra : List IRI}
    {axs : List ELAxiom} (h : normalizeELChunks chunks extra = some axs) :
    ELNormalForm d chunks.flatten extra axs := by
  unfold normalizeELChunks at h
  dsimp only at h
  split at h; · cases h
  rename_i states hst
  split at h
  case isFalse => cases h
  rename_i hfresh
  simp only [Option.some.injEq] at h
  obtain ⟨hF, hcls, hrole, hextra⟩ := chunksFresh_spec hfresh
  obtain ⟨h1, h2⟩ := mapM_some_mem hst
  have hc0 : ∀ b : Nat, CacheAx { nextId := b } := fun b =>
    ⟨fun a b v hv => by simp at hv, fun r f v hv => by simp at hv⟩
  have hfold : ∀ {b : Nat} {c : List Axiom} {st : NormState}, normChunk b c = some st →
      c.foldlM (fun acc a => normAxiom a acc) { nextId := b } = some st := by
    intro b c st h
    unfold normChunk at h
    split at h
    · cases h
    · exact h
  have hof : ∀ c ∈ chunks, ∃ st ∈ states, ∃ b, normChunk b c = some st := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨st, hs, h⟩ := h1 (Task.spawn fun () => normChunk (k * 1000000000) chunks[k])
      (List.mem_map.mpr ⟨(chunks[k], k), List.mem_zipIdx_iff_getElem?.mpr (by simp [hk]), rfl⟩)
    exact ⟨st, hs, _, h⟩
  have hfrom : ∀ st ∈ states, ∃ c ∈ chunks, ∃ b, normChunk b c = some st := by
    intro st hs
    obtain ⟨t, ht, h⟩ := h2 st hs
    obtain ⟨⟨c, k⟩, hck, rfl⟩ := List.mem_map.mp ht
    exact ⟨c, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hck), _, h⟩
  refine .of_aux hF (fun i hi a ha => ?_) (fun J hJ ax hax => ?_) hextra
  · obtain ⟨c, hc, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨st, hs, b, hb⟩ := hof c hc
    obtain ⟨_, _, hall⟩ := foldlM_bwd (fun acc a => normAxiom a acc)
      (fun a st => ∀ i : Interpretation d, AllHold i st.axs → axiomHolds i a)
      (fun _ _ _ hg h i hi => h i (hi.mono hg.axs))
      (fun a st st' h hc => normAxiom_bwd a st st' h hc) c _ st (hfold hb) (hc0 b)
    refine hall a ha i fun ea hea => hi _ (List.mem_map_of_mem ?_)
    rw [← h]
    exact mem_foldr_axs.mpr ⟨st, hs, hea⟩
  · obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hax
    rw [← h] at hea
    obtain ⟨st, hs, hea⟩ := mem_foldr_axs.mp hea
    obtain ⟨c, hc, b, hb⟩ := hfrom st hs
    exact foldlM_fwd (fun acc a => normAxiom a acc) (fun a => a ∈ c)
      (fun s => AllHold (auxInterp J hF) s.axs)
      (fun s => (s.clsDefs ⊆ states.flatMap fun st : NormState => st.clsDefs) ∧
        s.roleDefs ⊆ states.flatMap fun st : NormState => st.roleDefs)
      (fun _ _ hg h => ⟨hg.clsSub h.1, hg.roleSub h.2⟩)
      (fun a s s' h hc => let ⟨c, g, _⟩ := normAxiom_bwd (d := d) a s s' h hc; ⟨c, g⟩)
      (fun a s s' h hca hp ha hall => normAxiom_fwd J hF a s s' h hca hp.1 hp.2
        (hcls c hc a ha) (hrole c hc a ha) (hJ a (List.mem_flatten.mpr ⟨c, hc, ha⟩)) hall)
      c _ st (hfold hb) (hc0 b)
      ⟨fun _ h => List.mem_flatMap.mpr ⟨st, hs, h⟩, fun _ h => List.mem_flatMap.mpr ⟨st, hs, h⟩⟩
      (fun _ h => h) (fun _ h => by cases h) ea hea

end Sabrina.OWL2.EL
