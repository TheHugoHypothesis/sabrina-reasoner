import Sabrina.Services.ABox.CoupledMaterialize
import Proofs.Services.ABox.Materialize
import Proofs.Procedures.Classification.CoupledClassifier

/-! Proofs about `Sabrina.Services.ABox.CoupledMaterialize`. -/

namespace Sabrina.OWL2.CoupledMaterialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery (axiomAnonDocs classAnonDocs indAnonDocs axiomHolds_withAnonymous_agree)

theorem nm_inj {j k : Nat} (h : nm j = nm k) : j = k :=
  Nat.repr_injective ((String.append_right_inj pre).mp h)

theorem nm_startsWith (k : Nat) : (nm k).startsWith pre = true := by
  simp [nm]

theorem classHolds_uniteNE {D : DatatypeMap} (J : Interpretation D) (x : J.Object) :
    ∀ cs : List ClassExpr, classHolds J x (uniteNE cs) ↔ ∃ c ∈ cs, classHolds J x c
  | [] => by simp [uniteNE, classHolds]
  | [c] => by simp [uniteNE]
  | c :: c' :: cs => by
    rw [show uniteNE (c :: c' :: cs) = .union c (uniteNE (c' :: cs)) from rfl]
    simp only [classHolds, classHolds_uniteNE J x (c' :: cs), List.mem_cons, exists_eq_or_imp]

theorem exprUsesClass_uniteNE (X : IRI) :
    ∀ cs : List ClassExpr, exprUsesClass X (uniteNE cs) = true → ∃ c ∈ cs, exprUsesClass X c = true
  | [] => by simp [uniteNE, exprUsesClass]
  | [c] => by simp [uniteNE]
  | c :: c' :: cs => by
    intro h
    rw [show uniteNE (c :: c' :: cs) = .union c (uniteNE (c' :: cs)) from rfl] at h
    simp only [exprUsesClass, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self, h⟩
    · obtain ⟨d, hd, h⟩ := exprUsesClass_uniteNE X (c' :: cs) h
      exact ⟨d, List.mem_cons_of_mem _ hd, h⟩

theorem dataHolds_dataOutRange {D : DatatypeMap} (J : Interpretation D) (y : J.Data) (ls : List Literal) :
    dataHolds J y (dataOutRange ls) ↔ ¬ ∃ l ∈ ls, J.literalValue l = y := by
  unfold dataOutRange
  cases ls with
  | nil => simp [dataHolds, J.literalDatatypeExt]
  | cons l ls => simp [dataHolds]

theorem lookupDef_nm : ∀ (ds : List Def) (s i : Nat), lookupDef ds s (nm (s + i)) = ds[i]?
  | [], _, _ => rfl
  | d :: ds, s, i => by
    unfold lookupDef
    cases i with
    | zero => simp
    | succ i =>
      have hne : (nm s == nm (s + (i + 1))) = false := by
        cases hb : (nm s == nm (s + (i + 1)))
        · rfl
        · have := nm_inj (beq_iff_eq.mp hb); omega
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
      have := lookupDef_nm ds (s + 1) i
      rw [show s + 1 + i = s + (i + 1) by omega] at this
      exact this

theorem lookupDef_some : ∀ {ds : List Def} {s : Nat} {c : IRI} {d : Def},
    lookupDef ds s c = some d → ∃ i, c = nm (s + i) ∧ ds[i]? = some d
  | [], _, _, _, h => by cases h
  | d' :: ds, s, c, d, h => by
    unfold lookupDef at h
    split at h
    · rename_i hc
      cases h
      exact ⟨0, (beq_iff_eq.mp hc).symm, by simp⟩
    · obtain ⟨i, hci, hi⟩ := lookupDef_some h
      exact ⟨i + 1, by rw [hci]; congr 1; omega, by simpa using hi⟩

theorem lookupDef_lt {ds : List Def} {s j : Nat} (hj : j < s) : lookupDef ds s (nm j) = none := by
  cases h : lookupDef ds s (nm j) with
  | none => rfl
  | some d =>
    obtain ⟨i, hci, _⟩ := lookupDef_some h
    have := nm_inj hci; omega

theorem defAx_mem : ∀ {ds : List Def} {s i : Nat} {d : Def},
    ds[i]? = some d → d.ax (s + i) ∈ defAxioms ds s
  | [], _, _, _, h => by cases h
  | d' :: ds, s, i, d, h => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [defAxioms]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := defAx_mem (s := s + 1) h
      rw [show s + 1 + i = s + (i + 1) by omega] at this
      exact List.mem_cons_of_mem _ this

theorem mem_defAxioms : ∀ {ds : List Def} {s : Nat} {ax : Axiom},
    ax ∈ defAxioms ds s → ∃ i, ∃ d : Def, ds[i]? = some d ∧ ax = d.ax (s + i)
  | [], _, _, h => by simp [defAxioms] at h
  | d :: ds, s, ax, h => by
    simp only [defAxioms, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, d, by simp, by simp⟩
    · obtain ⟨i, d', hi, rfl⟩ := mem_defAxioms h
      exact ⟨i + 1, d', by simpa using hi, by congr 1; omega⟩

section Transfer

variable {D : DatatypeMap}

variable (j : Interpretation D) (P : IRI → Option ClassExpr)

theorem dataHolds_withDefs (y : j.Data) (r : DataRange) :
    dataHolds (withDefs j P) y r = dataHolds j y r := by
  induction r with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement a ih => exact congrArg Not ih
  | intersection a b iha ihb => exact propext (and_congr (iff_of_eq iha) (iff_of_eq ihb))
  | union a b iha ihb => exact propext (or_congr (iff_of_eq iha) (iff_of_eq ihb))

theorem objectHolds_withDefs (r : ObjectProperty) (x y : j.Object) :
    objectHolds (withDefs j P) r x y = objectHolds j r x y := by
  cases r <;> rfl

theorem rolePath_withDefs (rs : List ObjectProperty) (x y : j.Object) :
    rolePath (withDefs j P) rs x y ↔ rolePath j rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r tail ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

theorem classes_withDefs_none {c : IRI} (hc : P c = none) (x : j.Object) :
    (withDefs j P).classes c x ↔ j.classes c x := by
  show (if _ then _ else _) ↔ _
  simp [hc]

theorem classHolds_withDefs {c : ClassExpr} (h : ExFree P c) (x : j.Object) :
    classHolds (withDefs j P) x c ↔ classHolds j x c := by
  induction c generalizing x with
  | named iri =>
    exact classes_withDefs_none j P (h iri (by simp [exprUsesClass])) x
  | complement a ih =>
    exact not_congr (ih (fun X hX => h X hX) x)
  | intersection a b iha ihb =>
    exact and_congr (iha (fun X hX => h X (by simp [exprUsesClass, hX])) x)
      (ihb (fun X hX => h X (by simp [exprUsesClass, hX])) x)
  | union a b iha ihb =>
    exact or_congr (iha (fun X hX => h X (by simp [exprUsesClass, hX])) x)
      (ihb (fun X hX => h X (by simp [exprUsesClass, hX])) x)
  | oneOf _ | objectValue _ _ | objectSelf _ | dataValue _ _ => rfl
  | objectSome r a ih =>
    exact exists_congr fun y => and_congr Iff.rfl (ih (fun X hX => h X hX) y)
  | objectAll r a ih =>
    exact forall_congr' fun y => imp_congr Iff.rfl (ih (fun X hX => h X hX) y)
  | objectMin n r a ih =>
    have ih' := fun y => ih (fun X hX => h X hX) y
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mpr (hp y hy).2⟩⟩⟩
  | objectMax n r a ih =>
    have ih' := fun y => ih (fun X hX => h X hX) y
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mpr (hp y hy).2⟩⟩⟩
  | objectExact n r a ih =>
    have ih' := fun y => ih (fun X hX => h X hX) y
    have hAt : ∀ k, AtLeast k (fun y => objectHolds (withDefs j P) r x y ∧
            classHolds (withDefs j P) y a) ↔
        AtLeast k (fun y => objectHolds j r x y ∧ classHolds j y a) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    exact exists_congr fun y => and_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | dataAll dp d =>
    exact forall_congr' fun y => imp_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | dataMin n dp d =>
    have e := fun y => iff_of_eq (dataHolds_withDefs j P y d)
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mpr (hp y hy).2⟩⟩⟩
  | dataMax n dp d =>
    have e := fun y => iff_of_eq (dataHolds_withDefs j P y d)
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mpr (hp y hy).2⟩⟩⟩
  | dataExact n dp d =>
    have e := fun y => iff_of_eq (dataHolds_withDefs j P y d)
    have hAt : ∀ k, AtLeast k (fun y => (withDefs j P).dataProperties dp x y ∧
            dataHolds (withDefs j P) y d) ↔
        AtLeast k (fun y => j.dataProperties dp x y ∧ dataHolds j y d) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))

private theorem pairwise_withDefs {cs : List ClassExpr} (h : ∀ c ∈ cs, ExFree P c) :
    (cs.Pairwise fun a b => ∀ x, ¬ (classHolds (withDefs j P) x a ∧ classHolds (withDefs j P) x b)) ↔
    (cs.Pairwise fun a b => ∀ x, ¬ (classHolds j x a ∧ classHolds j x b)) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.pairwise_cons]
    refine and_congr (forall₂_congr fun d hd => forall_congr' fun x => not_congr ?_)
      (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    exact and_congr (classHolds_withDefs j P (h c List.mem_cons_self) x)
      (classHolds_withDefs j P (h d (List.mem_cons_of_mem _ hd)) x)

theorem axiomHolds_withDefs {ax : Axiom} (h : AxFree P ax) :
    axiomHolds (withDefs j P) ax ↔ axiomHolds j ax := by
  have hl : ∀ {cs : List ClassExpr} {X : IRI} {c : ClassExpr}, c ∈ cs → exprUsesClass X c = true →
      cs.any (exprUsesClass X) = true := fun hc hX => List.any_eq_true.mpr ⟨_, hc, hX⟩
  cases ax with
  | subClassOf a b =>
    exact forall_congr' fun x => imp_congr
      (classHolds_withDefs j P (fun X hX => h X (by simp [axiomUsesClass, hX])) x)
      (classHolds_withDefs j P (fun X hX => h X (by simp [axiomUsesClass, hX])) x)
  | equivalentClasses cs =>
    have hm : ∀ c ∈ cs, ExFree P c := fun c hc X hX => h X (by simp only [axiomUsesClass]; exact hl hc hX)
    exact forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun x =>
      iff_congr (classHolds_withDefs j P (hm a ha) x) (classHolds_withDefs j P (hm b hb) x)
  | disjointClasses cs =>
    exact pairwise_withDefs j P fun c hc X hX => h X (by simp only [axiomUsesClass]; exact hl hc hX)
  | disjointUnion head cs =>
    have hm : ∀ c ∈ cs, ExFree P c := fun c hc X hX =>
      h X (by simp only [axiomUsesClass, Bool.or_eq_true]; exact Or.inr (hl hc hX))
    have hhead : P head = none := h head (by simp [axiomUsesClass])
    refine and_congr (forall_congr' fun x => iff_congr (classes_withDefs_none j P hhead x) ?_)
      (pairwise_withDefs j P hm)
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, (classHolds_withDefs j P (hm c hc) x).mp hx⟩,
           fun ⟨c, hc, hx⟩ => ⟨c, hc, (classHolds_withDefs j P (hm c hc) x).mpr hx⟩⟩
  | objectPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withDefs j P (fun X hX => h X hX) x)
  | objectPropertyRange r c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withDefs j P (fun X hX => h X hX) y)
  | dataPropertyDomain dp c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withDefs j P (fun X hX => h X hX) x)
  | dataPropertyRange dp d =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | datatypeDefinition dt d =>
    exact forall_congr' fun y => iff_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | hasKey c os ds =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (classHolds_withDefs j P (fun X hX => h X hX) x)
        (imp_congr (classHolds_withDefs j P (fun X hX => h X hX) y) Iff.rfl)
  | classAssertion c a =>
    exact classHolds_withDefs j P (fun X hX => h X hX) (j.individuals a)
  | subObjectPropertyChain rs s =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (rolePath_withDefs j P rs x y) Iff.rfl
  | _ => rfl

end Transfer

section Entail

variable {D : DatatypeMap}

theorem withAnonymous_self (i : Interpretation D) :
    i.withAnonymous (fun d k => i.individuals (.anonymous d k)) = i := by
  cases i
  simp only [Interpretation.withAnonymous]
  congr
  funext a
  cases a <;> rfl

theorem holds_of_entails {o : Ontology} {q : Axiom} (hq : axiomAnonDocs q = [])
    (hent : Entails D o [q]) {J : Interpretation D} (hJ : satisfies J o) : axiomHolds J q := by
  obtain ⟨assign', hs'⟩ := hent J (satisfies_models hJ)
  have h1 := hs' q (List.mem_singleton.mpr rfl)
  have h2 := (axiomHolds_withAnonymous_agree J (a1 := fun d k => J.individuals (.anonymous d k))
    (a2 := assign') (ax := q) (fun d hd => by simp [hq] at hd)).mpr h1
  rwa [withAnonymous_self] at h2

theorem entails_of_holds {o : Ontology} {q : Axiom}
    (h : ∀ J : Interpretation D, satisfies J o → axiomHolds J q) : Entails D o [q] := by
  rintro i ⟨assign, hs⟩
  exact ⟨assign, fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact h _ hs⟩

end Entail

section Reductions

variable {D : DatatypeMap} {o : Ontology} {ds : List Def}

theorem defP_some_prefix {c : IRI} {e : ClassExpr} (h : defP ds c = some e) :
    c.startsWith pre = true := by
  simp only [defP, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, _⟩ := h
  obtain ⟨i, rfl, _⟩ := lookupDef_some hd
  exact nm_startsWith _

theorem defP_none_of_not_prefix {c : IRI} (h : c.startsWith pre = false) : defP ds c = none := by
  cases hc : defP ds c with
  | none => rfl
  | some e => rw [defP_some_prefix hc] at h; cases h

theorem axFree_of_prefix {ax : Axiom} (h : axiomUsesPrefix pre ax = false) : AxFree (defP ds) ax := by
  intro X hX
  cases hp : X.startsWith pre with
  | false => exact defP_none_of_not_prefix hp
  | true => rw [axiomUsesClass_of_prefix hp h] at hX; cases hX

theorem exFree_named {c : IRI} (h : c.startsWith pre = false) :
    ExFree (defP ds) (.named c) := by
  intro X hX
  simp only [exprUsesClass, beq_iff_eq] at hX
  subst hX
  exact defP_none_of_not_prefix h

theorem not_thing_nm (hF : Fresh o ds) (k : Nat) : (nm k == thing || nm k == nothing) = false := by
  have h1 : (nm k == thing) = false := by
    cases h : (nm k == thing)
    · rfl
    · have := nm_startsWith k; rw [beq_iff_eq.mp h, hF.thing] at this; cases this
  have h2 : (nm k == nothing) = false := by
    cases h : (nm k == nothing)
    · rfl
    · have := nm_startsWith k; rw [beq_iff_eq.mp h, hF.nothing] at this; cases this
  simp [h1, h2]

theorem defP_nm {i : Nat} {d : Def} (hd : ds[i]? = some d) : defP ds (nm (1 + i)) = some d.sem := by
  simp [defP, lookupDef_nm ds 1 i, hd]

theorem defP_nm0 : defP ds (nm 0) = none := by
  simp [defP, lookupDef_lt (ds := ds) (show 0 < 1 by omega)]

theorem classes_withDefs_nm (hF : Fresh o ds) (j : Interpretation D) {i : Nat} {d : Def}
    (hd : ds[i]? = some d) (x : j.Object) :
    (withDefs j (defP ds)).classes (nm (1 + i)) x ↔ classHolds j x d.sem := by
  change (if (nm (1 + i) == thing || nm (1 + i) == nothing) = true then j.classes (nm (1 + i)) x
    else match defP ds (nm (1 + i)) with
      | some e => classHolds j x e
      | none => j.classes (nm (1 + i)) x) ↔ _
  rw [not_thing_nm hF]
  simp only [Bool.false_eq_true, ↓reduceIte, defP_nm hd]

theorem sem_free (d : Def) : ExFree (defP ds) d.sem := by
  intro X hX
  cases d with
  | ind a => simp [Def.sem, exprUsesClass] at hX
  | prop r =>
    simp only [Def.sem, exprUsesClass, beq_iff_eq] at hX
    subst hX; exact defP_nm0
  | objVal r kb b => simp [Def.sem, exprUsesClass] at hX
  | dataVal dp l => simp [Def.sem, exprUsesClass] at hX
  | objOut rs kb b =>
    obtain ⟨c, hc, hX⟩ := exprUsesClass_uniteNE X _ hX
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
    simp [exprUsesClass] at hX
  | dataOut dp ls => simp [Def.sem, exprUsesClass] at hX

private theorem equiv2 {J : Interpretation D} {a b : ClassExpr}
    (h : ∀ x, classHolds J x a ↔ classHolds J x b) : axiomHolds J (.equivalentClasses [a, b]) := by
  intro c1 hc1 c2 hc2 x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1 hc2
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
  · exact Iff.rfl
  · exact h x
  · exact (h x).symm
  · exact Iff.rfl

/-- Conservativity: every model of `o` extends to a model of the definitions plus `o`. -/
theorem satisfies_ext (hF : Fresh o ds) {j : Interpretation D} (hj : satisfies j o) :
    satisfies (withDefs j (defP ds)) (defAxioms ds 1 ++ o) := by
  intro ax hax
  rcases List.mem_append.mp hax with hd | ho
  · obtain ⟨i, d, hi, rfl⟩ := mem_defAxioms hd
    have hX := classes_withDefs_nm hF j hi
    cases d with
    | ind a =>
      refine equiv2 fun x => ?_
      exact (hX x).trans (classHolds_withDefs j _ (sem_free (.ind a)) x).symm
    | prop r =>
      refine equiv2 fun x => ?_
      exact (hX x).trans (classHolds_withDefs j _ (sem_free (.prop r)) x).symm
    | objVal r kb b =>
      obtain ⟨i', rfl, hi'⟩ := hF.wf i r kb b hi
      intro x hx
      apply (hX x).mpr
      obtain ⟨y, hxy, hy⟩ := hx
      have hy' := (classes_withDefs_nm hF j hi' y).mp hy
      exact ⟨y, (objectHolds_withDefs j _ _ x y).mp hxy, hy'⟩
    | dataVal dp l =>
      intro x hx
      exact (hX x).mpr hx
    | objOut rs kb b =>
      obtain ⟨i', rfl, hi'⟩ := hF.wfOut i rs kb b hi
      intro x hx
      apply (hX x).mpr
      obtain ⟨c, hc, hx⟩ := (classHolds_uniteNE _ x _).mp hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      obtain ⟨y, hxy, hy⟩ := hx
      have hy' := (classes_withDefs_nm hF j hi' y).mp hy
      show classHolds j x (uniteNE (rs.map fun r => .objectSome (.named r) (.oneOf [.named b])))
      exact (classHolds_uniteNE j x (rs.map fun r => .objectSome (.named r) (.oneOf [.named b]))).mpr
        ⟨.objectSome (.named r) (.oneOf [.named b]), List.mem_map_of_mem hr,
          ⟨y, (objectHolds_withDefs j _ _ x y).mp hxy, hy'⟩⟩
    | dataOut dp ls =>
      intro x hx
      exact (hX x).mpr ((classHolds_withDefs j (defP ds) (c := .dataSome dp (dataOutRange ls)) (fun _ h => by cases h) x).mp hx)
  · exact (axiomHolds_withDefs j _ (axFree_of_prefix (hF.ont ax ho))).mpr (hj ax ho)

theorem sat_ext_iff (hF : Fresh o ds) :
    Satisfiable D (defAxioms ds 1 ++ o) ↔ Satisfiable D o := by
  constructor
  · rintro ⟨i, assign, hs⟩
    exact ⟨i, assign, fun a ha => hs a (List.mem_append_right _ ha)⟩
  · rintro ⟨i, assign, hs⟩
    exact ⟨_, satisfies_models (satisfies_ext hF hs)⟩

private theorem sat_of_ext {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o)) :
    satisfies J o := fun a ha => hJ a (List.mem_append_right _ ha)

private theorem defHolds {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {d : Def} (hi : ds[i]? = some d) : axiomHolds J (d.ax (1 + i)) :=
  hJ _ (List.mem_append_left _ (defAx_mem hi))

theorem ind_iff {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {a : IRI} (hi : ds[i]? = some (.ind a)) (x : J.Object) :
    J.classes (nm (1 + i)) x ↔ J.individuals (.named a) = x := by
  have h := defHolds hJ hi (.named (nm (1 + i))) (by simp) (.oneOf [.named a]) (by simp [Def.ax]) x
  simpa [classHolds] using h

theorem prop_iff {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {r : IRI} (hi : ds[i]? = some (.prop r)) (x : J.Object) :
    J.classes (nm (1 + i)) x ↔ ∃ y, J.objectProperties r x y ∧ J.classes (nm 0) y := by
  have h := defHolds hJ hi (.named (nm (1 + i))) (by simp)
    (.objectSome (.named r) (.named (nm 0))) (by simp [Def.ax]) x
  simpa [classHolds, objectHolds] using h

theorem objVal_imp (hF : Fresh o ds) {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {r : IRI} {kb : Nat} {b : IRI} (hi : ds[i]? = some (.objVal r kb b)) (x : J.Object)
    (hx : J.objectProperties r x (J.individuals (.named b))) : J.classes (nm (1 + i)) x := by
  obtain ⟨i', rfl, hi'⟩ := hF.wf i r kb b hi
  exact defHolds hJ hi x ⟨_, hx, (ind_iff hJ hi' _).mpr rfl⟩

theorem dataVal_imp {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {dp : IRI} {l : Literal} (hi : ds[i]? = some (.dataVal dp l)) (x : J.Object)
    (hx : J.dataProperties dp x (J.literalValue l)) : J.classes (nm (1 + i)) x :=
  defHolds hJ hi x hx

theorem objOut_imp (hF : Fresh o ds) {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {rs : List IRI} {kb : Nat} {b r : IRI} (hi : ds[i]? = some (.objOut rs kb b)) (hr : r ∈ rs)
    (x : J.Object) (hx : J.objectProperties r x (J.individuals (.named b))) : J.classes (nm (1 + i)) x := by
  obtain ⟨i', rfl, hi'⟩ := hF.wfOut i rs kb b hi
  exact defHolds hJ hi x ((classHolds_uniteNE _ x _).mpr ⟨.objectSome (.named r) (.named (nm (1 + i'))),
    List.mem_map.mpr ⟨r, hr, rfl⟩, ⟨_, hx, (ind_iff hJ hi' _).mpr rfl⟩⟩)

theorem dataOut_imp {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {dp : IRI} {ls : List Literal} (hi : ds[i]? = some (.dataOut dp ls)) (x : J.Object)
    (y : J.Data) (hxy : J.dataProperties dp x y) (hy : ¬ ∃ l ∈ ls, J.literalValue l = y) :
    J.classes (nm (1 + i)) x :=
  defHolds hJ hi x ⟨y, hxy, (dataHolds_dataOutRange J y ls).mpr hy⟩

/-- An entailed edge to `b` along one of `rs` puts the individual in the check class. -/
theorem entails_objOut_of (hF : Fresh o ds) {i k : Nat} {a r b : IRI} {rs : List IRI} {kb : Nat}
    (hi : ds[i]? = some (.ind a)) (hk : ds[k]? = some (.objOut rs kb b)) (hr : r ∈ rs)
    (h : Entails D o [.objectAssertion (.named r) (.named a) (.named b)]) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] := by
  refine entails_of_holds fun J hJ => ?_
  have hra := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
  intro x hx
  rw [← (ind_iff hJ hi x).mp hx]
  exact objOut_imp hF hJ hk hr _ hra

/-- Outside the check class, some model of `o` gives an entailed value one of `ls`. -/
theorem dataOut_witness {i k : Nat} {a dp : IRI} {ls : List Literal} {v : Literal}
    (hi : ds[i]? = some (.ind a)) (hk : ds[k]? = some (.dataOut dp ls))
    (h : Entails D o [.dataAssertion dp (.named a) v])
    (hn : ¬ Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))]) :
    ∃ J : Interpretation D, satisfies J o ∧ ∃ l ∈ ls, J.literalValue l = J.literalValue v := by
  refine Classical.byContradiction fun hc => hn (entails_of_holds fun J hJ => ?_)
  have hda := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
  intro x hx
  rw [← (ind_iff hJ hi x).mp hx]
  exact dataOut_imp hJ hk _ _ hda fun hl => hc ⟨J, sat_of_ext hJ, hl⟩

/-- Queries mentioning no fresh name are entailed by `o` and its extension alike. -/
theorem entails_free_iff (hF : Fresh o ds) {q : Axiom} (hq : axiomAnonDocs q = [])
    (hfree : AxFree (defP ds) q) :
    Entails D (defAxioms ds 1 ++ o) [q] ↔ Entails D o [q] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    exact (axiomHolds_withDefs J _ hfree).mp (holds_of_entails hq h hJ')
  · intro h
    exact entails_of_holds fun J hJ => holds_of_entails hq h (sat_of_ext hJ)

theorem entails_type_iff (hF : Fresh o ds) {i : Nat} {a C : IRI} (hi : ds[i]? = some (.ind a))
    (hC : C.startsWith pre = false) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named C)] ↔
      Entails D o [.classAssertion (.named C) (.named a)] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hX := (ind_iff hJ' hi _).mpr rfl
    have hCa : axiomHolds (withDefs J (defP ds)) (.classAssertion (.named C) (.named a)) := hsub _ hX
    exact (axiomHolds_withDefs J _ (show AxFree (defP ds) (.classAssertion (.named C) (.named a)) from
      fun X hX' => exFree_named hC X hX')).mp hCa
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hCa := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    rw [← (ind_iff hJ hi x).mp hx]
    exact hCa

theorem entails_same_iff (hF : Fresh o ds) {i k : Nat} {a b : IRI} (hi : ds[i]? = some (.ind a))
    (hk : ds[k]? = some (.ind b)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.sameIndividuals [.named a, .named b]] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hab : J.individuals (.named b) = J.individuals (.named a) :=
      (ind_iff hJ' hk _).mp (hsub _ ((ind_iff hJ' hi _).mpr rfl))
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact hab.symm
    · exact hab
    · rfl
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hs := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    have hxa := (ind_iff hJ hi x).mp hx
    have hab : J.individuals (.named a) = J.individuals (.named b) := hs _ (by simp) _ (by simp)
    exact (ind_iff hJ hk x).mpr (hab ▸ hxa)

theorem entails_subprop_iff (hF : Fresh o ds) {i k : Nat} {r s : IRI}
    (hi : ds[i]? = some (.prop r)) (hk : ds[k]? = some (.prop s)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.subObjectProperty (.named r) (.named s)] := by
  have hA1 : (thing == nm 0) = false := by
    cases h : (thing == nm 0)
    · rfl
    · have := nm_startsWith 0; rw [← beq_iff_eq.mp h, hF.thing] at this; cases this
  have hA2 : (nothing == nm 0) = false := by
    cases h : (nothing == nm 0)
    · rfl
    · have := nm_startsWith 0; rw [← beq_iff_eq.mp h, hF.nothing] at this; cases this
  have hOnt : ontologyUsesClass (nm 0) o = false := by
    unfold ontologyUsesClass
    rw [List.any_eq_false]
    intro ax hax hu
    rw [axiomUsesClass_of_prefix (nm_startsWith 0) (hF.ont ax hax)] at hu
    cases hu
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    intro x y hxy
    let J1 := withClass J (nm 0) hA1 hA2 (fun z => z = y)
    have hJ1 : satisfies J1 o := (satisfies_withClass_of_not_uses J (nm 0) hA1 hA2 _ hOnt).mpr hJ
    have hJ' := satisfies_ext hF hJ1
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hA : ∀ z, (withDefs J1 (defP ds)).classes (nm 0) z ↔ z = y := fun z =>
      (classes_withDefs_none J1 _ defP_nm0 z).trans (by simp [J1, withClass])
    have hPi : (withDefs J1 (defP ds)).classes (nm (1 + i)) x :=
      (prop_iff hJ' hi x).mpr ⟨y, hxy, (hA y).mpr rfl⟩
    obtain ⟨y', hxy', hy'⟩ := (prop_iff hJ' hk x).mp (hsub x hPi)
    rw [(hA y').mp hy'] at hxy'
    exact hxy'
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hrs := holds_of_entails (by simp [axiomAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    obtain ⟨y, hxy, hy⟩ := (prop_iff hJ hi x).mp hx
    exact (prop_iff hJ hk x).mpr ⟨y, hrs x y hxy, hy⟩

theorem entails_objAssert_iff (hF : Fresh o ds) {i k : Nat} {a r b : IRI} {kb : Nat}
    (hi : ds[i]? = some (.ind a)) (hk : ds[k]? = some (.objVal r kb b)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.objectAssertion (.named r) (.named a) (.named b)] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hE := (classes_withDefs_nm hF J hk _).mp (hsub _ ((ind_iff hJ' hi _).mpr rfl))
    obtain ⟨y, hy, ⟨b', hb', rfl⟩⟩ := hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'
    exact hy
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hra := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    rw [← (ind_iff hJ hi x).mp hx]
    exact objVal_imp hF hJ hk _ hra

theorem entails_dataAssert_iff (hF : Fresh o ds) {i k : Nat} {a dp : IRI} {l : Literal}
    (hi : ds[i]? = some (.ind a)) (hk : ds[k]? = some (.dataVal dp l)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.dataAssertion dp (.named a) l] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    exact (classes_withDefs_nm hF J hk _).mp (hsub _ ((ind_iff hJ' hi _).mpr rfl))
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hda := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    rw [← (ind_iff hJ hi x).mp hx]
    exact dataVal_imp hJ hk _ hda

end Reductions

theorem rnm_inj {j k : Nat} (h : rnm j = rnm k) : j = k :=
  Nat.repr_injective ((String.append_right_inj rpre).mp h)

theorem rnm_startsWith (k : Nat) : (rnm k).startsWith rpre = true := by
  simp [rnm]

section WithRoles
variable {D : DatatypeMap} (i : Interpretation D) (P : IRI → Option (List IRI))
  (htop : P topObjectProperty = none) (hbot : P bottomObjectProperty = none)

theorem objectHolds_withRoles {r : ObjectProperty} (h : P (opName r) = none) (x y : i.Object) :
    objectHolds (withRoles i P htop hbot) r x y ↔ objectHolds i r x y := by
  cases r with
  | named n => simp only [opName] at h; simp only [objectHolds, h]
  | inverse n => simp only [opName] at h; simp only [objectHolds, h]

theorem dataHolds_withRoles (y : i.Data) (t : DataRange) :
    dataHolds (withRoles i P htop hbot) y t ↔ dataHolds i y t := by
  induction t with
  | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ia ib => exact and_congr ia ib
  | union _ _ ia ib => exact or_congr ia ib

private theorem atLeast_congrR {α : Type} {n : Nat} {p q : α → Prop} (h : ∀ y, p y ↔ q y) :
    AtLeast n p ↔ AtLeast n q :=
  exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun y => imp_congr Iff.rfl (h y)))

theorem classHolds_withRoles {c : ClassExpr} (h : ∀ n ∈ exprRoleNames c, P n = none) (x : i.Object) :
    classHolds (withRoles i P htop hbot) x c ↔ classHolds i x c := by
  induction c generalizing x with
  | named _ | oneOf _ | dataValue _ _ => exact Iff.rfl
  | dataSome r t => exact exists_congr fun y => and_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t)
  | dataAll r t => exact forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t)
  | dataMin n r t => exact atLeast_congrR fun y => and_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t)
  | dataMax n r t =>
    exact not_congr (atLeast_congrR fun y => and_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t))
  | dataExact n r t =>
    have hy : ∀ y, ((withRoles i P htop hbot).dataProperties r x y ∧ dataHolds (withRoles i P htop hbot) y t) ↔
        (i.dataProperties r x y ∧ dataHolds i y t) :=
      fun y => and_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t)
    exact and_congr (atLeast_congrR hy) (not_congr (atLeast_congrR hy))
  | complement a ih => exact not_congr (ih h x)
  | intersection a b iha ihb =>
    exact and_congr (iha (fun n hn => h n (List.mem_append_left _ hn)) x)
      (ihb (fun n hn => h n (List.mem_append_right _ hn)) x)
  | union a b iha ihb =>
    exact or_congr (iha (fun n hn => h n (List.mem_append_left _ hn)) x)
      (ihb (fun n hn => h n (List.mem_append_right _ hn)) x)
  | objectSome r a ih =>
    have hr := h _ (List.mem_cons_self ..)
    have ha := fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact exists_congr fun y => and_congr (objectHolds_withRoles i P htop hbot hr x y) (ih ha y)
  | objectAll r a ih =>
    have hr := h _ (List.mem_cons_self ..)
    have ha := fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact forall_congr' fun y => imp_congr (objectHolds_withRoles i P htop hbot hr x y) (ih ha y)
  | objectValue r a =>
    exact objectHolds_withRoles i P htop hbot (h _ (List.mem_singleton_self _)) x _
  | objectSelf r =>
    exact objectHolds_withRoles i P htop hbot (h _ (List.mem_singleton_self _)) x x
  | objectMin n r a ih =>
    have hr := h _ (List.mem_cons_self ..)
    have ha := fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact atLeast_congrR fun y => and_congr (objectHolds_withRoles i P htop hbot hr x y) (ih ha y)
  | objectMax n r a ih =>
    have hr := h _ (List.mem_cons_self ..)
    have ha := fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact not_congr (atLeast_congrR fun y => and_congr (objectHolds_withRoles i P htop hbot hr x y) (ih ha y))
  | objectExact n r a ih =>
    have hr := h _ (List.mem_cons_self ..)
    have ha := fun n hn => h n (List.mem_cons_of_mem _ hn)
    have hy := fun y => and_congr (objectHolds_withRoles i P htop hbot hr x y) (ih ha y)
    exact and_congr (atLeast_congrR hy) (not_congr (atLeast_congrR hy))

private theorem pairwise_iffR {α : Type} {Q R : α → α → Prop} :
    ∀ {xs : List α}, (∀ a ∈ xs, ∀ b ∈ xs, Q a b ↔ R a b) → (xs.Pairwise Q ↔ xs.Pairwise R)
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.pairwise_cons]
    refine and_congr ?_ (pairwise_iffR (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))
    exact ⟨fun hx y hy => (h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)).mp (hx y hy),
           fun hx y hy => (h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)).mpr (hx y hy)⟩

theorem axiomHolds_withRoles {ax : Axiom} (h : ∀ n ∈ axiomRoleNames ax, P n = none) :
    axiomHolds (withRoles i P htop hbot) ax ↔ axiomHolds i ax := by
  have cls := fun {c : ClassExpr} (hc : ∀ n ∈ exprRoleNames c, P n = none) (x : i.Object) =>
    classHolds_withRoles i P htop hbot hc x
  have ob := fun {r : ObjectProperty} (hr : P (opName r) = none) (x y : i.Object) =>
    objectHolds_withRoles i P htop hbot hr x y
  have flat : ∀ {cs : List ClassExpr}, (∀ n ∈ cs.flatMap exprRoleNames, P n = none) →
      ∀ c ∈ cs, ∀ n ∈ exprRoleNames c, P n = none :=
    fun hcs c hc n hn => hcs n (List.mem_flatMap.mpr ⟨c, hc, hn⟩)
  have maps : ∀ {rs : List ObjectProperty}, (∀ n ∈ rs.map opName, P n = none) →
      ∀ r ∈ rs, P (opName r) = none := fun hrs r hr => hrs _ (List.mem_map_of_mem hr)
  have hpath : ∀ (rs : List ObjectProperty), (∀ r ∈ rs, P (opName r) = none) → ∀ (x y : i.Object),
      rolePath (withRoles i P htop hbot) rs x y ↔ rolePath i rs x y := by
    intro rs; induction rs with
    | nil => intro _ x y; exact Iff.rfl
    | cons r tail ih =>
      intro hrs x y
      exact exists_congr fun z => and_congr (ob (hrs r (List.mem_cons_self ..)) x z)
        (ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) z y)
  cases ax with
  | subClassOf a b =>
    exact forall_congr' fun x => imp_congr (cls (fun n hn => h n (List.mem_append_left _ hn)) x)
      (cls (fun n hn => h n (List.mem_append_right _ hn)) x)
  | equivalentClasses cs =>
    have hm := flat h
    exact forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun x =>
      iff_congr (cls (hm a ha) x) (cls (hm b hb) x)
  | disjointClasses cs =>
    have hm := flat h
    exact pairwise_iffR fun a ha b hb => forall_congr' fun x => not_congr (and_congr
      (cls (hm a ha) x) (cls (hm b hb) x))
  | disjointUnion hd cs =>
    have hm := flat h
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_)
      (pairwise_iffR fun a ha b hb => forall_congr' fun x => not_congr (and_congr
        (cls (hm a ha) x) (cls (hm b hb) x)))
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, (cls (hm c hc) x).mp hx⟩,
           fun ⟨c, hc, hx⟩ => ⟨c, hc, (cls (hm c hc) x).mpr hx⟩⟩
  | subObjectProperty r s =>
    have hr := h _ (List.mem_cons_self ..)
    have hs := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ob hr x y) (ob hs x y)
  | subObjectPropertyChain rs s =>
    have hs := h _ (List.mem_cons_self ..)
    have hrs := maps (fun n hn => h n (List.mem_cons_of_mem _ hn))
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (hpath rs hrs x y) (ob hs x y)
  | equivalentObjectProperties rs =>
    have hm := maps h
    exact forall₂_congr fun r hr => forall₂_congr fun s hs => forall_congr' fun x =>
      forall_congr' fun y => iff_congr (ob (hm r hr) x y) (ob (hm s hs) x y)
  | disjointObjectProperties rs =>
    have hm := maps h
    exact pairwise_iffR fun r hr s hs => forall_congr' fun x => forall_congr' fun y =>
      not_congr (and_congr (ob (hm r hr) x y) (ob (hm s hs) x y))
  | inverseObjectProperties r s =>
    have hr := h _ (List.mem_cons_self ..)
    have hs := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    exact forall_congr' fun x => forall_congr' fun y => iff_congr (ob hr x y) (ob hs y x)
  | objectPropertyDomain r c =>
    have hr := h _ (List.mem_cons_self ..)
    have hc := fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ob hr x y) (cls hc x)
  | objectPropertyRange r c =>
    have hr := h _ (List.mem_cons_self ..)
    have hc := fun n hn => h n (List.mem_cons_of_mem _ hn)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ob hr x y) (cls hc y)
  | functionalObjectProperty r =>
    have hr := h _ (List.mem_singleton_self _)
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr (ob hr x y) (imp_congr (ob hr x z) Iff.rfl)
  | inverseFunctionalObjectProperty r =>
    have hr := h _ (List.mem_singleton_self _)
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr (ob hr y x) (imp_congr (ob hr z x) Iff.rfl)
  | reflexiveObjectProperty r =>
    exact forall_congr' fun x => ob (h _ (List.mem_singleton_self _)) x x
  | irreflexiveObjectProperty r =>
    exact forall_congr' fun x => not_congr (ob (h _ (List.mem_singleton_self _)) x x)
  | symmetricObjectProperty r =>
    have hr := h _ (List.mem_singleton_self _)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ob hr x y) (ob hr y x)
  | asymmetricObjectProperty r =>
    have hr := h _ (List.mem_singleton_self _)
    exact forall_congr' fun x => forall_congr' fun y => imp_congr (ob hr x y) (not_congr (ob hr y x))
  | transitiveObjectProperty r =>
    have hr := h _ (List.mem_singleton_self _)
    exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
      imp_congr (ob hr x y) (imp_congr (ob hr y z) (ob hr x z))
  | dataPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (cls h x)
  | hasKey c os ds =>
    have hc := fun n hn => h n (List.mem_append_left _ hn)
    have hm := maps (fun n hn => h n (List.mem_append_right _ hn))
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (cls hc x) (imp_congr (cls hc y) (imp_congr Iff.rfl (imp_congr Iff.rfl
        (imp_congr (forall₂_congr fun r hr => exists_congr fun z =>
          and_congr Iff.rfl (and_congr (ob (hm r hr) x z) (ob (hm r hr) y z))) Iff.rfl))))
  | classAssertion c a => exact cls h _
  | objectAssertion r a b => exact ob (h _ (List.mem_singleton_self _)) _ _
  | negativeObjectAssertion r a b => exact not_congr (ob (h _ (List.mem_singleton_self _)) _ _)
  | dataPropertyRange r t =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t)
  | datatypeDefinition dt t =>
    exact forall_congr' fun y => iff_congr Iff.rfl (dataHolds_withRoles i P htop hbot y t)
  | _ => exact Iff.rfl

end WithRoles

theorem groupP_none {groups : List (List IRI)} {n : IRI} (h : n.startsWith rpre = false) :
    groupP groups n = none := by
  unfold groupP
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro p _ hp
  rw [← beq_iff_eq.mp hp, rnm_startsWith] at h
  cases h

theorem groupP_rnm {groups : List (List IRI)} {rs : List IRI} {k : Nat} (h : groups[k]? = some rs) :
    groupP groups (rnm k) = some rs := by
  unfold groupP
  have hmem : (rs, k) ∈ groups.zipIdx := List.mem_zipIdx_iff_getElem?.mpr h
  cases hf : groups.zipIdx.find? (fun p => rnm p.2 == rnm k) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ hmem)
  | some p =>
    have hp := List.find?_some hf
    have hpm := List.mem_of_find?_eq_some hf
    have hk : p.2 = k := rnm_inj (beq_iff_eq.mp hp)
    obtain ⟨a, j⟩ := p
    simp only at hk; subst hk
    have := List.mem_zipIdx_iff_getElem?.mp hpm
    rw [h] at this
    cases this
    rfl

section RoleExt
variable {D : DatatypeMap} {o : Ontology} {groups : List (List IRI)}

theorem satisfies_roleExt (hg : roleGuards o groups = true) {i : Interpretation D} (hs : satisfies i o) :
    ∃ j : Interpretation D, satisfies j (roleAxioms groups ++ o) ∧
      ∀ ax, (∀ n ∈ axiomRoleNames ax, n.startsWith rpre = false) → (axiomHolds j ax ↔ axiomHolds i ax) := by
  simp only [roleGuards, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨ho, hgr⟩, ht⟩, hb⟩ := hg
  let j := withRoles i (groupP groups) (groupP_none ht) (groupP_none hb)
  have agree : ∀ ax, (∀ n ∈ axiomRoleNames ax, n.startsWith rpre = false) →
      (axiomHolds j ax ↔ axiomHolds i ax) := fun ax hax =>
    axiomHolds_withRoles i _ _ _ fun n hn => groupP_none (hax n hn)
  refine ⟨j, fun ax hax => ?_, agree⟩
  rcases List.mem_append.mp hax with hr | ho'
  · obtain ⟨⟨rs, k⟩, hk, hax⟩ := List.mem_flatMap.mp hr
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hax
    have hrs := List.mem_zipIdx_iff_getElem?.mp hk
    have hrfree : groupP groups r = none := groupP_none (hgr rs (List.mem_of_getElem? hrs) r hr')
    intro x y hxy
    show (match groupP groups (rnm k) with
      | some rs => ∃ s ∈ rs, i.objectProperties s x y
      | none => i.objectProperties (rnm k) x y)
    rw [groupP_rnm hrs]
    have hxy' : i.objectProperties r x y := by
      have := hxy; simp only [objectHolds, j, hrfree] at this; exact this
    exact ⟨r, hr', hxy'⟩
  · exact (agree ax fun n hn => ho ax ho' n hn).mpr (hs ax ho')

theorem entails_roleExt_iff (hg : roleGuards o groups = true) {q : Axiom} (hq : axiomAnonDocs q = [])
    (hqf : ∀ n ∈ axiomRoleNames q, n.startsWith rpre = false) :
    Entails D (roleAxioms groups ++ o) [q] ↔ Entails D o [q] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    obtain ⟨j, hj, agree⟩ := satisfies_roleExt hg hJ
    exact (agree q hqf).mp (holds_of_entails hq h hj)
  · intro h
    exact entails_of_holds fun J hJ => holds_of_entails hq h fun a ha => hJ a (List.mem_append_right _ ha)

theorem sat_roleExt_iff (hg : roleGuards o groups = true) :
    Satisfiable D (roleAxioms groups ++ o) ↔ Satisfiable D o := by
  constructor
  · rintro ⟨i, assign, hs⟩
    exact ⟨i, assign, fun a ha => hs a (List.mem_append_right _ ha)⟩
  · rintro ⟨i, assign, hs⟩
    obtain ⟨j, hj, _⟩ := satisfies_roleExt hg hs
    exact ⟨_, satisfies_models hj⟩

/-- An entailed edge along a member of group `k` is an entailed edge along `rnm k`. -/
theorem entails_rnm_of {rs : List IRI} {k : Nat} (hk : groups[k]? = some rs) {r a b : IRI} (hr : r ∈ rs)
    (h : Entails D o [.objectAssertion (.named r) (.named a) (.named b)]) :
    Entails D (roleAxioms groups ++ o) [.objectAssertion (.named (rnm k)) (.named a) (.named b)] := by
  refine entails_of_holds fun J hJ => ?_
  have hra := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h fun a ha => hJ a (List.mem_append_right _ ha)
  have hax : Axiom.subObjectProperty (.named r) (.named (rnm k)) ∈ roleAxioms groups ++ o :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨(rs, k), List.mem_zipIdx_iff_getElem?.mpr hk,
      List.mem_map_of_mem hr⟩)
  exact hJ _ hax _ _ hra

theorem entails_append_of {q : Axiom} (h : Entails D o [q]) (hq : axiomAnonDocs q = []) :
    Entails D (roleAxioms groups ++ o) [q] :=
  entails_of_holds fun J hJ => holds_of_entails hq h fun a ha => hJ a (List.mem_append_right _ ha)

end RoleExt

section CoreProof

theorem typeOf_eq_some {cs : Std.HashSet IRI} {x : Option Def} {Y a C : IRI} :
    typeOf cs x Y = some (a, C) ↔ x = some (.ind a) ∧ cs.contains Y = true ∧ C = Y := by
  rcases x with _ | ⟨a' | _ | _ | _⟩ <;> simp only [typeOf, reduceCtorEq, false_and, false_iff,
    Option.some.injEq, Def.ind.injEq, not_false_eq_true]
  by_cases hY : cs.contains Y = true
  · simp only [hY, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · simp [hY]

theorem sameOf_eq_some {x y : Option Def} {a b : IRI} :
    sameOf x y = some (a, b) ↔ x = some (.ind a) ∧ y = some (.ind b) ∧ a ≠ b := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [sameOf] <;> grind

theorem subPropOf_eq_some {x y : Option Def} {r s : IRI} :
    subPropOf x y = some (r, s) ↔ x = some (.prop r) ∧ y = some (.prop s) ∧ r ≠ s := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [subPropOf] <;> grind

theorem objOf_eq_some {x y : Option Def} {r a b : IRI} :
    objOf x y = some (r, a, b) ↔ x = some (.ind a) ∧ ∃ kb, y = some (.objVal r kb b) := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [objOf] <;> grind

theorem dataOf_eq_some {x y : Option Def} {dp a : IRI} {l : Literal} :
    dataOf x y = some (dp, a, l) ↔ x = some (.ind a) ∧ y = some (.dataVal dp l) := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [dataOf] <;> grind

theorem decode_some {pm : Std.HashMap IRI Nat} {ds : List Def} {X : IRI} {d : Def}
    (h : decode pm ds.toArray X = some d) : ∃ i, X = nm (1 + i) ∧ ds[i]? = some d := by
  unfold decode at h
  split at h
  · rename_i i _
    split at h
    · rename_i hX
      exact ⟨i, (beq_iff_eq.mp hX).symm, by simpa using h⟩
    · cases h
  · cases h

theorem decode_nm {ds : List Def} {i : Nat} {d : Def}
    (hpos : (posMap ds.length)[nm (1 + i)]? = some i) (hd : ds[i]? = some d) :
    decode (posMap ds.length) ds.toArray (nm (1 + i)) = some d := by
  unfold decode
  rw [hpos]
  simp [hd]

theorem mem_buildDefs {inds props : List IRI} {objCands : List (IRI × IRI)}
    {dataCands : List (IRI × Literal)} {outs : List (List IRI × IRI)}
    {dataOuts : List (IRI × List Literal)} {d : Def} :
    d ∈ buildDefs inds props objCands dataCands outs dataOuts ↔
      (∃ a ∈ inds, d = .ind a) ∨ (∃ r ∈ props, d = .prop r) ∨
      (∃ rb ∈ objCands, ∃ i, (indIndex inds)[rb.2]? = some i ∧ d = .objVal rb.1 (1 + i) rb.2) ∨
      (∃ dl ∈ dataCands, d = .dataVal dl.1 dl.2) ∨
      (∃ rb ∈ outs, rb.1 ≠ [] ∧ ∃ i, (indIndex inds)[rb.2]? = some i ∧ d = .objOut rb.1 (1 + i) rb.2) ∨
      (∃ dl ∈ dataOuts, d = .dataOut dl.1 dl.2) := by
  simp only [buildDefs, List.mem_append, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro (((((⟨a, ha, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨rb, hrb, i, hi, rfl⟩) | ⟨dl, hdl, rfl⟩) | ⟨rb, hrb, h⟩) |
      ⟨dl, hdl, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rb, hrb, i, hi, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dl, hdl, rfl⟩)))
    · split at h
      · cases h
      · rename_i hne
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rb, hrb, fun he => hne (List.isEmpty_iff.mpr he), i, hi, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨dl, hdl, rfl⟩))))
  · rintro (⟨a, ha, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨rb, hrb, i, hi, rfl⟩ | ⟨dl, hdl, rfl⟩ | ⟨rb, hrb, hne, i, hi, rfl⟩ |
      ⟨dl, hdl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rb, hrb, i, hi, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨dl, hdl, rfl⟩))
    · refine Or.inl (Or.inr ⟨rb, hrb, ?_⟩)
      have : rb.1.isEmpty = false := by
        cases h : rb.1 with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      simp only [this, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      exact ⟨i, hi, rfl⟩
    · exact Or.inr ⟨dl, hdl, rfl⟩

theorem checkWF_spec {ds : List Def} (h : checkWF ds = true) : WFDefs ds := by
  intro i r kb b hi
  have hmem := List.mem_of_getElem? hi
  have := List.all_eq_true.mp h _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨hkb, hm⟩ := this
  refine ⟨kb - 1, by omega, ?_⟩
  split at hm
  · rename_i b' hb'
    rw [beq_iff_eq.mp hm] at hb'
    simpa using hb'
  · cases hm

theorem checkWF_specOut {ds : List Def} (h : checkWF ds = true) :
    ∀ (i : Nat) (rs : List IRI) (kb : Nat) (b : IRI), ds[i]? = some (Def.objOut rs kb b) →
      ∃ i', kb = 1 + i' ∧ ds[i']? = some (Def.ind b) := by
  intro i rs kb b hi
  have hmem := List.mem_of_getElem? hi
  have := List.all_eq_true.mp h _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨hkb, hm⟩ := this
  refine ⟨kb - 1, by omega, ?_⟩
  split at hm
  · rename_i b' hb'
    rw [beq_iff_eq.mp hm] at hb'
    simpa using hb'
  · cases hm

theorem objOutOf_eq_some {x y : Option Def} {a b : IRI} :
    objOutOf x y = some (a, b) ↔ x = some (.ind a) ∧ ∃ rs kb, y = some (.objOut rs kb b) := by
  rcases x with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;>
    simp [objOutOf] <;> grind

theorem dataOutOf_eq_some {x y : Option Def} {a dp : IRI} :
    dataOutOf x y = some (a, dp) ↔ x = some (.ind a) ∧ ∃ ls, y = some (.dataOut dp ls) := by
  rcases x with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _ | _ | _⟩ <;>
    simp [dataOutOf] <;> grind

theorem mem_names_nm {classes : List IRI} {ds : List Def} {i : Nat} {d : Def}
    (hd : ds[i]? = some d) : nm (1 + i) ∈ classes ++ (List.range ds.length).map (fun i => nm (1 + i)) := by
  have hi : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Soundness **and** completeness of every output category of `coupledMatCore`. Object and data
    property assertions are complete for the candidate pairs handed in. -/
theorem coupledMatCore_sound_complete {o : Ontology} {classes inds props : List IRI}
    {objCands : List (IRI × IRI)} {dataCands : List (IRI × Literal)} {numWorkers : Nat}
    {params : SatGraph.Coupled.CoupledParams} {outs : List (List IRI × IRI)}
    {dataOuts : List (IRI × List Literal)}
    {m : CoupledMatOut}
    (hm : coupledMatCore o classes inds props objCands dataCands numWorkers params outs dataOuts = some m) :
    (m.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (m.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ a b, (a, b) ∈ m.subsumptions ↔
        a ∈ classes ∧ b ∈ classes ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) ∧
      (∀ c, c ∈ m.unsatisfiable ↔
        c ∈ classes ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a c, (a, c) ∈ m.types ↔
        a ∈ inds ∧ c ∈ classes ∧ Entails datatypeMap o [.classAssertion (.named c) (.named a)]) ∧
      (∀ a b, (a, b) ∈ m.sameAs ↔
        a ∈ inds ∧ b ∈ inds ∧ a ≠ b ∧ Entails datatypeMap o [.sameIndividuals [.named a, .named b]]) ∧
      (∀ r s, (r, s) ∈ m.subProps ↔
        r ∈ props ∧ s ∈ props ∧ r ≠ s ∧ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)]) ∧
      (∀ r a b, (r, a, b) ∈ m.objAsserts ↔
        (r, b) ∈ objCands ∧ a ∈ inds ∧ b ∈ inds ∧
        Entails datatypeMap o [.objectAssertion (.named r) (.named a) (.named b)]) ∧
      (∀ dp a l, (dp, a, l) ∈ m.dataAsserts ↔
        (dp, l) ∈ dataCands ∧ a ∈ inds ∧ Entails datatypeMap o [.dataAssertion dp (.named a) l]) ∧
      (∀ rs b r a, (rs, b) ∈ outs → r ∈ rs → a ∈ inds → b ∈ inds →
        Entails datatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] → (a, b) ∈ m.objOpen) ∧
      (∀ dp ls a v, (dp, ls) ∈ dataOuts → a ∈ inds →
        Entails datatypeMap o [.dataAssertion dp (.named a) v] →
        (a, dp) ∈ m.dataOpen ∨
          ∃ J : Interpretation datatypeMap, satisfies J o ∧ ∃ l ∈ ls, J.literalValue l = J.literalValue v)) := by
  unfold coupledMatCore at hm
  generalize hds : buildDefs inds props objCands dataCands outs dataOuts = ds at hm
  dsimp only at hm
  split at hm
  case isFalse => cases hm
  rename_i hg
  simp only [guards, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hpre, hT⟩, hN⟩, hcls⟩, hwf⟩, hpos⟩, hobj⟩, hout⟩ := hg
  have hF : Fresh o ds := {
    ont := fun ax hax => by simpa using hpre ax hax
    thing := by simpa using hT
    nothing := by simpa using hN
    wf := checkWF_spec hwf
    wfOut := checkWF_specOut hwf }
  have hclsP : ∀ c ∈ classes, c.startsWith pre = false := fun c hc => by simpa using hcls c hc
  have hposI : ∀ {i d}, ds[i]? = some d → (posMap ds.length)[nm (1 + i)]? = some i := fun {i d} hd => by
    have hi : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
    simpa using hpos i (List.mem_range.mpr hi)
  have hdec : ∀ {i d}, ds[i]? = some d → decode (posMap ds.length) ds.toArray (nm (1 + i)) = some d :=
    fun hd => decode_nm (hposI hd) hd
  -- membership in `ds`
  have hindMem : ∀ {a}, Def.ind a ∈ ds ↔ a ∈ inds := fun {a} => by
    rw [← hds, mem_buildDefs]; simp
  have hpropMem : ∀ {r}, Def.prop r ∈ ds ↔ r ∈ props := fun {r} => by
    rw [← hds, mem_buildDefs]; simp
  have hdataMem : ∀ {dp l}, Def.dataVal dp l ∈ ds ↔ (dp, l) ∈ dataCands := fun {dp l} => by
    rw [← hds, mem_buildDefs]; simp
  have hobjMem : ∀ {r kb b}, Def.objVal r kb b ∈ ds → (r, b) ∈ objCands := fun {r kb b} h => by
    rw [← hds, mem_buildDefs] at h
    simp only [reduceCtorEq, and_false, exists_false, Def.objVal.injEq, false_or, or_false] at h
    obtain ⟨rb, hrb, i, _, rfl, _, rfl⟩ := h
    exact hrb
  have hobjMem' : ∀ {r b}, (r, b) ∈ objCands → b ∈ inds → ∃ kb, Def.objVal r kb b ∈ ds := by
    intro r b hrb hb
    have hc : (Std.HashSet.ofList inds).contains b = true := by simpa using hb
    have hs := hobj (r, b) hrb
    simp only [hc, Bool.not_true, Bool.false_or] at hs
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨1 + i, ?_⟩
    rw [← hds, mem_buildDefs]
    exact Or.inr (Or.inr (Or.inl ⟨(r, b), hrb, i, hi, rfl⟩))
  have hget : ∀ {d}, d ∈ ds → ∃ i, ds[i]? = some d := fun hd => List.mem_iff_getElem?.mp hd
  split at hm
  case h_1 => cases hm
  rename_i hh hcls5
  have spec := classifyCoupled_sound_complete ((classifyCoupledTraced_eq _ _ _ _).symm.trans hcls5)
  split at hm
  case isFalse hcons =>
    cases hm
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    have := spec.1 (by simpa using hcons)
    exact fun hs => this ((sat_ext_iff hF).mpr hs)
  case isTrue hcons =>
    cases hm
    obtain ⟨hsat, _hunsat, hsub⟩ := spec.2 hcons
    have hcsMem : ∀ c, (Std.HashSet.ofList classes).contains c = true ↔ c ∈ classes := fun c => by simp
    refine ⟨fun h => (by cases h), fun _ => ⟨(sat_ext_iff hF).mp hsat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · -- class subsumptions
      intro a b
      simp only [List.mem_filter, Bool.and_eq_true, hcsMem]
      have hfree : AxFree (defP ds) (.subClassOf (.named a) (.named b)) → _ :=
        fun hf => entails_free_iff (D := datatypeMap) hF (q := .subClassOf (.named a) (.named b))
          (by simp [axiomAnonDocs, classAnonDocs]) hf
      constructor
      · rintro ⟨hab, ha, hb⟩
        obtain ⟨_, _, he⟩ := (hsub a b).mp hab
        refine ⟨ha, hb, (hfree ?_).mp he⟩
        intro X hX
        simp only [axiomUsesClass, exprUsesClass, Bool.or_eq_true, beq_iff_eq] at hX
        rcases hX with rfl | rfl
        · exact defP_none_of_not_prefix (hclsP _ ha)
        · exact defP_none_of_not_prefix (hclsP _ hb)
      · rintro ⟨ha, hb, he⟩
        refine ⟨(hsub a b).mpr ⟨List.mem_append_left _ ha, List.mem_append_left _ hb, (hfree ?_).mpr he⟩, ha, hb⟩
        intro X hX
        simp only [axiomUsesClass, exprUsesClass, Bool.or_eq_true, beq_iff_eq] at hX
        rcases hX with rfl | rfl
        · exact defP_none_of_not_prefix (hclsP _ ha)
        · exact defP_none_of_not_prefix (hclsP _ hb)
    · -- unsatisfiable classes
      intro c
      simp only [List.mem_filter, hcsMem]
      have hfree : ∀ hc : c ∈ classes, AxFree (defP ds) (.subClassOf (.named c) (.named nothing)) := by
        intro hc X hX
        simp only [axiomUsesClass, exprUsesClass, Bool.or_eq_true, beq_iff_eq] at hX
        rcases hX with rfl | rfl
        · exact defP_none_of_not_prefix (hclsP _ hc)
        · exact defP_none_of_not_prefix hF.nothing
      have heq := fun hc => entails_free_iff (D := datatypeMap) hF (q := .subClassOf (.named c) (.named nothing))
          (by simp [axiomAnonDocs, classAnonDocs]) (hfree hc)
      constructor
      · rintro ⟨hu, hc⟩
        exact ⟨hc, (heq hc).mp ((_hunsat c).mp hu).2⟩
      · rintro ⟨hc, he⟩
        exact ⟨(_hunsat c).mpr ⟨List.mem_append_left _ hc, (heq hc).mpr he⟩, hc⟩
    · -- types
      intro a C
      simp only [List.mem_filterMap, typeOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY, rfl⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        have hC : C ∈ classes := (hcsMem C).mp hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hindMem.mp (List.mem_of_getElem? hi), hC, (entails_type_iff hF hi (hclsP _ hC)).mp he⟩
      · rintro ⟨ha, hC, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        refine ⟨(nm (1 + i), C), (hsub _ _).mpr ⟨mem_names_nm hi, List.mem_append_left _ hC,
          (entails_type_iff hF hi (hclsP _ hC)).mpr he⟩, hdec hi, (hcsMem C).mpr hC, rfl⟩
    · -- same individuals
      intro a b
      simp only [List.mem_filterMap, sameOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY, hab⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hindMem.mp (List.mem_of_getElem? hi), hindMem.mp (List.mem_of_getElem? hk), hab,
          (entails_same_iff hF hi hk).mp he⟩
      · rintro ⟨ha, hb, hab, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        obtain ⟨k, hk⟩ := hget (hindMem.mpr hb)
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_same_iff hF hi hk).mpr he⟩, hdec hi, hdec hk, hab⟩
    · -- sub-object-properties
      intro r s
      simp only [List.mem_filterMap, subPropOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY, hrs⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hpropMem.mp (List.mem_of_getElem? hi), hpropMem.mp (List.mem_of_getElem? hk), hrs,
          (entails_subprop_iff hF hi hk).mp he⟩
      · rintro ⟨hr, hs, hrs, he⟩
        obtain ⟨i, hi⟩ := hget (hpropMem.mpr hr)
        obtain ⟨k, hk⟩ := hget (hpropMem.mpr hs)
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_subprop_iff hF hi hk).mpr he⟩, hdec hi, hdec hk, hrs⟩
    · -- object property assertions
      intro r a b
      simp only [List.mem_filterMap, objOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, kb, hY⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        obtain ⟨i', _, hi'⟩ := hF.wf k r kb b hk
        exact ⟨hobjMem (List.mem_of_getElem? hk), hindMem.mp (List.mem_of_getElem? hi),
          hindMem.mp (List.mem_of_getElem? hi'), (entails_objAssert_iff hF hi hk).mp he⟩
      · rintro ⟨hrb, ha, hb, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        obtain ⟨kb, hkbMem⟩ := hobjMem' hrb hb
        obtain ⟨k, hk⟩ := hget hkbMem
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_objAssert_iff hF hi hk).mpr he⟩, hdec hi, kb, hdec hk⟩
    · -- data property assertions
      intro dp a l
      simp only [List.mem_filterMap, dataOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hdataMem.mp (List.mem_of_getElem? hk), hindMem.mp (List.mem_of_getElem? hi),
          (entails_dataAssert_iff hF hi hk).mp he⟩
      · rintro ⟨hdl, ha, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        obtain ⟨k, hk⟩ := hget (hdataMem.mpr hdl)
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_dataAssert_iff hF hi hk).mpr he⟩, hdec hi, hdec hk⟩
    · -- object completeness checks
      intro rs b r a hrs hr ha hb he
      have hne : rs ≠ [] := List.ne_nil_of_mem hr
      have hc : (Std.HashSet.ofList inds).contains b = true := by simpa using hb
      have hs := hout (rs, b) hrs
      simp only [hc, Bool.not_true, Bool.false_or] at hs
      obtain ⟨ib, hib⟩ := Option.isSome_iff_exists.mp hs
      have hkMem : Def.objOut rs (1 + ib) b ∈ ds := by
        rw [← hds, mem_buildDefs]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(rs, b), hrs, hne, ib, hib, rfl⟩))))
      obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
      obtain ⟨k, hk⟩ := hget hkMem
      simp only [List.mem_filterMap, objOutOf_eq_some]
      exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
        entails_objOut_of hF hi hk hr he⟩, hdec hi, rs, 1 + ib, hdec hk⟩
    · -- data completeness checks
      intro dp ls a v hdl ha he
      have hkMem : Def.dataOut dp ls ∈ ds := by
        rw [← hds, mem_buildDefs]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(dp, ls), hdl, rfl⟩))))
      obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
      obtain ⟨k, hk⟩ := hget hkMem
      by_cases hn : Entails datatypeMap (defAxioms ds 1 ++ o)
          [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))]
      · left
        simp only [List.mem_filterMap, dataOutOf_eq_some]
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk, hn⟩,
          hdec hi, ls, hdec hk⟩
      · exact Or.inr (dataOut_witness hi hk he hn)

end CoreProof

open Sabrina.OWL2.Materialize (MaterializeOptions MaterializeResult)

theorem mem_members {groups : List (List IRI)} {nameIdx : Std.HashMap IRI Nat} {u r : IRI}
    (h : r ∈ members groups nameIdx u) :
    u = r ∨ ∃ k rs, u = rnm k ∧ groups[k]? = some rs ∧ r ∈ rs := by
  unfold members at h
  split at h
  · rename_i k _
    split at h
    · rename_i hk
      cases hg : groups[k]? with
      | none => rw [hg] at h; cases h
      | some rs =>
        rw [hg] at h
        exact Or.inr ⟨k, rs, (beq_iff_eq.mp hk).symm, hg, h⟩
    · exact Or.inl (List.mem_singleton.mp h).symm
  · exact Or.inl (List.mem_singleton.mp h).symm

theorem outFor_cover {props : List IRI} {groups : List (List IRI)} {nameIdx : Std.HashMap IRI Nat}
    {cover : List IRI} {cs : Std.HashSet (IRI × IRI)} {r b : IRI} (hr : r ∈ props)
    (hn : cs.contains (r, b) = false) :
    ∃ u ∈ outFor props groups nameIdx cover cs b,
      u = r ∨ ∃ k rs, u = rnm k ∧ groups[k]? = some rs ∧ r ∈ rs := by
  unfold outFor
  by_cases hc : (Std.HashSet.ofList (cover.flatMap (members groups nameIdx))).contains r = true
  · simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at hc
    obtain ⟨u, hu, hm⟩ := hc
    exact ⟨u, List.mem_append_left _ hu, mem_members hm⟩
  · simp only [Bool.not_eq_true] at hc
    exact ⟨r, List.mem_append_right _ (List.mem_filter.mpr ⟨hr, by simp [hc, hn]⟩), Or.inl rfl⟩

theorem objOutsU_cover {inds props : List IRI} {gk : List ((Nat × Nat) × List IRI)}
    {objCands : List (IRI × IRI)} {r b : IRI}
    (hb : b ∈ inds) (hr : r ∈ props) (hn : (r, b) ∉ objCands) :
    ∃ rs, (rs, b) ∈ objOutsU inds props gk objCands ∧ ∃ u ∈ rs,
      u = r ∨ ∃ k rs', u = rnm k ∧ (gk.map (·.2))[k]? = some rs' ∧ r ∈ rs' :=
  ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, outFor_cover hr (by simpa using hn)⟩

section OutputProof

theorem mem_dedup_foldl (key : Axiom → String) :
    ∀ (raw : List Axiom) (st : Std.HashMap String (List Axiom) × Array Axiom) {a : Axiom},
      a ∈ (raw.foldl (dedupStep key) st).2.toList → a ∈ st.2.toList ∨ a ∈ raw
  | [], _, _, h => Or.inl h
  | x :: xs, st, a, h => by
    rcases mem_dedup_foldl key xs _ h with h' | h'
    · unfold dedupStep at h'
      split at h'
      · exact Or.inl h'
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | rfl
        · exact Or.inl h'
        · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem mem_dedupBy {key : Axiom → String} {raw : List Axiom} {a : Axiom} (h : a ∈ dedupBy key raw) :
    a ∈ raw := by
  rcases mem_dedup_foldl key raw _ h with h' | h'
  · simp at h'
  · exact h'

/-- `dedupBy` keeps every axiom: invariant `map values ⊆ kept`. -/
theorem dedup_foldl_complete (key : Axiom → String) :
    ∀ (raw : List Axiom) (st : Std.HashMap String (List Axiom) × Array Axiom),
      (∀ k b, b ∈ st.1.getD k [] → b ∈ st.2.toList) →
      ∀ a, (a ∈ st.2.toList ∨ a ∈ raw) → a ∈ (raw.foldl (dedupStep key) st).2.toList
  | [], _, _, a, h => by simpa using h
  | x :: xs, st, hinv, a, h => by
    have hinv' : ∀ k b, b ∈ (dedupStep key st x).1.getD k [] → b ∈ (dedupStep key st x).2.toList := by
      intro k b hb
      unfold dedupStep at hb ⊢
      split
      · rename_i hc; simp only [hc, ↓reduceIte] at hb; exact hinv k b hb
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getD_insert] at hb
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        split at hb
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inr rfl
          · exact Or.inl (hinv _ b hb)
        · exact Or.inl (hinv k b hb)
    apply dedup_foldl_complete key xs _ hinv' a
    have hx : x ∈ (dedupStep key st x).2.toList := by
      unfold dedupStep
      split
      · rename_i hc; exact hinv _ x (List.contains_iff_mem.mp hc)
      · simp
    have hst : ∀ b, b ∈ st.2.toList → b ∈ (dedupStep key st x).2.toList := by
      intro b hb
      unfold dedupStep
      split
      · exact hb
      · simp [hb]
    rcases h with h | h
    · exact Or.inl (hst a h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hx
      · exact Or.inr h

theorem mem_dedupBy_of_mem {key : Axiom → String} {raw : List Axiom} {a : Axiom} (h : a ∈ raw) :
    a ∈ dedupBy key raw :=
  dedup_foldl_complete key raw _ (fun k b hb => by simp at hb) a (Or.inr h)

theorem mem_asserted_foldl : ∀ (o : Ontology) (m : Std.HashMap String (List Axiom)) {k : String} {b : Axiom},
    b ∈ (o.foldl assertedStep m).getD k [] → b ∈ m.getD k [] ∨ b ∈ o
  | [], _, _, _, h => Or.inl h
  | x :: xs, m, k, b, h => by
    rcases mem_asserted_foldl xs _ h with h' | h'
    · simp only [assertedStep, Std.HashMap.getD_insert] at h'
      split at h'
      next hk =>
        rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inr List.mem_cons_self
        · exact Or.inl (by rw [← beq_iff_eq.mp hk]; exact h'')
      next => exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem mem_assertedIndex {o : Ontology} {k : String} {b : Axiom}
    (h : b ∈ (assertedIndex o).getD k []) : b ∈ o := by
  rcases mem_asserted_foldl o _ h with h' | h'
  · simp at h'
  · exact h'

/-- Every raw inferred axiom comes from one of the output categories. -/
theorem mem_rawInferred {m : CoupledMatOut} {opts : MaterializeOptions} {ax : Axiom}
    (h : ax ∈ rawInferred m opts) :
    (∃ a b, (a, b) ∈ m.subsumptions ∧ ax = .subClassOf (.named a) (.named b)) ∨
    (∃ g : List IRI, (∀ a ∈ g, ∀ b ∈ g, a ≠ b → (a, b) ∈ m.subsumptions) ∧
      ax = .equivalentClasses (g.map .named)) ∨
    (∃ c ∈ m.unsatisfiable, ax = .subClassOf (.named c) (.named nothing)) ∨
    (∃ a c, (a, c) ∈ m.types ∧ ax = .classAssertion (.named c) (.named a)) ∨
    (∃ r s, (r, s) ∈ m.subProps ∧ ax = .subObjectProperty (.named r) (.named s)) ∨
    (∃ r a b, (r, a, b) ∈ m.objAsserts ∧ ax = .objectAssertion (.named r) (.named a) (.named b)) ∨
    (∃ dp a l, (dp, a, l) ∈ m.dataAsserts ∧ ax = .dataAssertion dp (.named a) l) ∨
    (∃ a b, (a, b) ∈ m.sameAs ∧ ax = .sameIndividuals [.named a, .named b]) := by
  unfold rawInferred at h
  simp only [List.mem_append] at h
  rcases h with ((((((hs | he) | hu) | ht) | hp) | ho) | hd) | hsa
  · left
    split at hs
    · obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hs
      split at hpe
      · cases hpe
      · cases hpe; exact ⟨p.1, p.2, hp, rfl⟩
    · split at hs
      · obtain ⟨p, _, hpe⟩ := List.mem_filterMap.mp hs
        split at hpe
        · rename_i hc; cases hpe
          exact ⟨p.1, p.2, by simpa using hc, rfl⟩
        · cases hpe
      · simp at hs
  · right; left
    split at he
    · obtain ⟨g, _, hge⟩ := List.mem_filterMap.mp he
      split at hge
      · rename_i hc; cases hge
        refine ⟨g, fun a ha b hb hne => ?_, rfl⟩
        have := List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b hb
        simpa [hne] using this
      · cases hge
    · simp at he
  · right; right; left
    split at hu
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu; exact ⟨c, hc, rfl⟩
    · simp at hu
  · right; right; right; left
    split at ht
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact ⟨p.1, p.2, hp, rfl⟩
    · split at ht
      · obtain ⟨p, _, hpe⟩ := List.mem_filterMap.mp ht
        split at hpe
        · rename_i hc; cases hpe
          exact ⟨p.1, p.2, by simpa using hc, rfl⟩
        · cases hpe
      · simp at ht
  · right; right; right; right; left
    split at hp
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp; exact ⟨p.1, p.2, hp', rfl⟩
    · simp at hp
  · right; right; right; right; right; left
    split at ho
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ho; exact ⟨t.1, t.2.1, t.2.2, ht', rfl⟩
    · simp at ho
  · right; right; right; right; right; right; left
    split at hd
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hd; exact ⟨t.1, t.2.1, t.2.2, ht', rfl⟩
    · simp at hd
  · right; right; right; right; right; right; right
    split at hsa
    · obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hsa
      split at hpe
      · cases hpe; exact ⟨p.1, p.2, hp, rfl⟩
      · cases hpe
    · simp at hsa

theorem entails_equivalent {D : DatatypeMap} {o : Ontology} {g : List IRI}
    (h : ∀ a ∈ g, ∀ b ∈ g, a ≠ b → Entails D o [.subClassOf (.named a) (.named b)]) :
    Entails D o [.equivalentClasses (g.map .named)] := by
  refine entails_of_holds fun J hJ => ?_
  intro c1 hc1 c2 hc2 x
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc1
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc2
  by_cases hne : a = b
  · subst hne; exact Iff.rfl
  have hab := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) (h a ha b hb hne) hJ
  have hba := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) (h b hb a ha (Ne.symm hne)) hJ
  exact ⟨hab x, hba x⟩

theorem mem_repairs {m : CoupledMatOut} {opts : MaterializeOptions} {raw : List Axiom} {ax : Axiom}
    (h : ax ∈ repairs m opts raw) :
    (∃ a b, (a, b) ∈ m.subsumptions ∧ ax = .subClassOf (.named a) (.named b)) ∨
    (∃ a c, (a, c) ∈ m.types ∧ ax = .classAssertion (.named c) (.named a)) ∨
    (∃ a b, (a, b) ∈ m.sameAs ∧ ax = .sameIndividuals [.named a, .named b]) := by
  unfold repairs subMissing typeMissing sameMissing at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
      split at he
      · cases he
      · cases he; exact Or.inl ⟨p.1, p.2, hp, rfl⟩
    · cases h
  · split at h
    · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
      split at he
      · cases he
      · cases he; exact Or.inr (Or.inl ⟨p.1, p.2, hp, rfl⟩)
    · cases h
  · split at h
    · obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp h
      split at he
      · cases he
      · cases he; exact Or.inr (Or.inr ⟨p.1, p.2, hp, rfl⟩)
    · cases h

section Coverage

variable {D : DatatypeMap} {i : Interpretation D}

theorem subPairsOf_holds {ax : Axiom} (h : axiomHolds i ax) {a b : IRI} (hp : (a, b) ∈ subPairsOf ax) :
    ∀ x, i.classes a x → i.classes b x := by
  unfold subPairsOf at hp
  split at hp
  · simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact h
  · rename_i cs
    split at hp
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq] at hp
      obtain ⟨x0, ⟨ca, hca, hxa⟩, y0, ⟨cb, hcb, hyb⟩, rfl, rfl⟩ := hp
      have hna : ca = .named x0 := by cases ca <;> simp_all
      have hnb : cb = .named y0 := by cases cb <;> simp_all
      subst hna hnb
      intro x hx
      exact (h _ hca _ hcb x).mp hx
    · simp at hp
  · simp at hp

/-- The axioms the coverage checks read pairs from are hierarchy facts. -/
theorem subPairsOf_fact {ax : Axiom} {p : IRI × IRI} (hp : p ∈ subPairsOf ax) :
    ax.isHierarchyFact = true := by
  unfold subPairsOf at hp
  split at hp
  · rfl
  · rename_i cs
    split at hp
    · rename_i hall; simpa [Axiom.isHierarchyFact] using hall
    · simp at hp
  · simp at hp

theorem unsatOf_fact {ax : Axiom} {c : IRI} (h : unsatOf ax = some c) : ax.isHierarchyFact = true := by
  unfold unsatOf at h
  split at h
  · rfl
  · cases h

theorem typePairOf_fact {ax : Axiom} {p : IRI × IRI} (h : typePairOf ax = some p) :
    ax.isHierarchyFact = true := by
  unfold typePairOf at h
  split at h
  · rfl
  · cases h

theorem samePairOf_fact {ax : Axiom} {p : IRI × IRI} (h : samePairOf ax = some p) :
    ax.isHierarchyFact = true := by
  unfold samePairOf at h
  split at h
  · rfl
  · cases h

theorem unsatOf_holds {ax : Axiom} (h : axiomHolds i ax) {c : IRI} (hu : unsatOf ax = some c) :
    ∀ x, ¬ i.classes c x := by
  unfold unsatOf at hu
  split at hu
  · rename_i c' b
    split at hu
    · rename_i hb
      cases hu
      rw [beq_iff_eq] at hb; subst hb
      exact fun x hx => i.nothingExt x (h x hx)
    · cases hu
  · cases hu

theorem typePairOf_holds {ax : Axiom} (h : axiomHolds i ax) {a c : IRI} (ht : typePairOf ax = some (a, c)) :
    i.classes c (i.individuals (.named a)) := by
  unfold typePairOf at ht
  split at ht
  · cases ht; exact h
  · cases ht

theorem samePairOf_holds {ax : Axiom} (h : axiomHolds i ax) {a b : IRI} (ht : samePairOf ax = some (a, b)) :
    i.individuals (.named a) = i.individuals (.named b) := by
  unfold samePairOf at ht
  split at ht
  · cases ht; exact h _ (by simp) _ (by simp)
  · cases ht

/-- Every pair of the core's closure holds in a model of the written axioms. -/
theorem rawComplete_sub {m : CoupledMatOut} {opts : MaterializeOptions}
    (hall : ∀ ax ∈ rawComplete m opts, ax.isHierarchyFact = true → axiomHolds i ax) (hw : wantSub opts = true) :
    ∀ a b, (a, b) ∈ m.subsumptions → ∀ x, i.classes a x → i.classes b x := by
  have hraw : ∀ ax ∈ rawInferred m opts, ax.isHierarchyFact = true → axiomHolds i ax := fun ax h => hall ax (List.mem_append_left _ h)
  have hrep : ∀ ax ∈ repairs m opts (rawInferred m opts), ax.isHierarchyFact = true → axiomHolds i ax :=
    fun ax h => hall ax (List.mem_append_right _ h)
  suffices H : ∀ n a b, covRank m a = n → (a, b) ∈ m.subsumptions → ∀ x, i.classes a x → i.classes b x from
    fun a b => H _ a b rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih a b hn hab x hx
  by_cases hok : subOk (covS m) (covW (rawInferred m opts)) (covWsup (rawInferred m opts))
      (covU (rawInferred m opts)) (fun c => (rankMap m.subsumptions).getD c 0) a b = true
  · unfold subOk at hok
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with (((rfl | rfl) | hW) | hU) | ⟨t, ht, hS, hlt⟩
    · exact hx
    · exact i.thingExt x
    · simp only [covW, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at hW
      obtain ⟨ax, hax, hp⟩ := hW
      exact subPairsOf_holds (hraw ax hax (subPairsOf_fact hp)) hp x hx
    · simp only [covU, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at hU
      obtain ⟨ax, hax, hu⟩ := hU
      exact absurd hx (unsatOf_holds (hraw ax hax (unsatOf_fact hu)) hu x)
    · have hat := Materialize.mem_pairSupers.mp ht
      obtain ⟨ax, hax, hp⟩ := List.mem_flatMap.mp hat
      simp only [covS, Std.HashSet.contains_ofList, List.contains_iff_mem] at hS
      exact ih _ (hn ▸ hlt) t b rfl hS x (subPairsOf_holds (hraw ax hax (subPairsOf_fact hp)) hp x hx)
  · have hmem : Axiom.subClassOf (.named a) (.named b) ∈ repairs m opts (rawInferred m opts) := by
      unfold repairs subMissing
      simp only [hw, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl (List.mem_filterMap.mpr ⟨(a, b), hab, by simp only [Bool.not_eq_true] at hok; simp [hok]⟩))
    exact hrep _ hmem rfl x hx

theorem rawComplete_types {m : CoupledMatOut} {opts : MaterializeOptions}
    (hall : ∀ ax ∈ rawComplete m opts, ax.isHierarchyFact = true → axiomHolds i ax) (hw : wantTypes opts = true) :
    ∀ a c, (a, c) ∈ m.types → i.classes c (i.individuals (.named a)) := by
  have hraw : ∀ ax ∈ rawInferred m opts, ax.isHierarchyFact = true → axiomHolds i ax := fun ax h => hall ax (List.mem_append_left _ h)
  have hrep : ∀ ax ∈ repairs m opts (rawInferred m opts), ax.isHierarchyFact = true → axiomHolds i ax :=
    fun ax h => hall ax (List.mem_append_right _ h)
  intro a c hac
  by_cases hok : typeOk (wantSub opts) (covS m) (covT (rawInferred m opts)) (covTsup (rawInferred m opts)) a c = true
  · unfold typeOk at hok
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hok
    rcases hok with (rfl | hT) | ⟨hws, d, hd, hS⟩
    · exact i.thingExt _
    · simp only [covT, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at hT
      obtain ⟨ax, hax, ht⟩ := hT
      exact typePairOf_holds (hraw ax hax (typePairOf_fact ht)) ht
    · obtain ⟨ax, hax, ht⟩ := List.mem_filterMap.mp (Materialize.mem_pairSupers.mp hd)
      simp only [covS, Std.HashSet.contains_ofList, List.contains_iff_mem] at hS
      exact rawComplete_sub hall hws d c hS _ (typePairOf_holds (hraw ax hax (typePairOf_fact ht)) ht)
  · have hmem : Axiom.classAssertion (.named c) (.named a) ∈ repairs m opts (rawInferred m opts) := by
      unfold repairs typeMissing
      simp only [hw, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inr (List.mem_filterMap.mpr ⟨(a, c), hac, by simp only [Bool.not_eq_true] at hok; simp [hok]⟩))
    exact hrep _ hmem rfl

theorem rawComplete_same {m : CoupledMatOut} {opts : MaterializeOptions}
    (hall : ∀ ax ∈ rawComplete m opts, ax.isHierarchyFact = true → axiomHolds i ax) (hw : opts.includeSameIndividuals = true) :
    ∀ a b, (a, b) ∈ m.sameAs → i.individuals (.named a) = i.individuals (.named b) := by
  have hraw : ∀ ax ∈ rawInferred m opts, ax.isHierarchyFact = true → axiomHolds i ax := fun ax h => hall ax (List.mem_append_left _ h)
  have hrep : ∀ ax ∈ repairs m opts (rawInferred m opts), ax.isHierarchyFact = true → axiomHolds i ax :=
    fun ax h => hall ax (List.mem_append_right _ h)
  intro a b hab
  by_cases hok : sameOk (covQ (rawInferred m opts)) a b = true
  · unfold sameOk at hok
    simp only [Bool.or_eq_true, beq_iff_eq, covQ, Std.HashSet.contains_ofList, List.contains_iff_mem,
      List.mem_filterMap] at hok
    rcases hok with (rfl | ⟨ax, hax, ht⟩) | ⟨ax, hax, ht⟩
    · rfl
    · exact samePairOf_holds (hraw ax hax (samePairOf_fact ht)) ht
    · exact (samePairOf_holds (hraw ax hax (samePairOf_fact ht)) ht).symm
  · have hmem : Axiom.sameIndividuals [.named a, .named b] ∈ repairs m opts (rawInferred m opts) := by
      unfold repairs sameMissing
      simp only [hw, ↓reduceIte, List.mem_append]
      exact Or.inr (List.mem_filterMap.mpr ⟨(a, b), hab, by simp only [Bool.not_eq_true] at hok; simp [hok]⟩)
    exact hrep _ hmem rfl _ (by simp) _ (by simp)

theorem subMissingFrom_complete {subs : List (IRI × IRI)} {opts : MaterializeOptions} {raw : List Axiom}
    (hraw : ∀ ax ∈ raw, ax.isHierarchyFact = true → axiomHolds i ax) (hrep : ∀ ax ∈ subMissingFrom subs opts raw, ax.isHierarchyFact = true → axiomHolds i ax)
    (hw : wantSub opts = true) :
    ∀ a b, (a, b) ∈ subs → ∀ x, i.classes a x → i.classes b x := by
  suffices H : ∀ n a b, (rankMap subs).getD a 0 = n → (a, b) ∈ subs → ∀ x, i.classes a x → i.classes b x from
    fun a b => H _ a b rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih a b hn hab x hx
  by_cases hok : subOk (Std.HashSet.ofList subs) (covW raw) (covWsup raw)
      (covU raw) (fun c => (rankMap subs).getD c 0) a b = true
  · unfold subOk at hok
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with (((rfl | rfl) | hW) | hU) | ⟨t, ht, hS, hlt⟩
    · exact hx
    · exact i.thingExt x
    · simp only [covW, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap] at hW
      obtain ⟨ax, hax, hp⟩ := hW
      exact subPairsOf_holds (hraw ax hax (subPairsOf_fact hp)) hp x hx
    · simp only [covU, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at hU
      obtain ⟨ax, hax, hu⟩ := hU
      exact absurd hx (unsatOf_holds (hraw ax hax (unsatOf_fact hu)) hu x)
    · have hat := Materialize.mem_pairSupers.mp ht
      obtain ⟨ax, hax, hp⟩ := List.mem_flatMap.mp hat
      simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hS
      exact ih _ (hn ▸ hlt) t b rfl hS x (subPairsOf_holds (hraw ax hax (subPairsOf_fact hp)) hp x hx)
  · have hmem : Axiom.subClassOf (.named a) (.named b) ∈ subMissingFrom subs opts raw := by
      unfold subMissingFrom
      simp only [hw, ↓reduceIte]
      exact List.mem_filterMap.mpr ⟨(a, b), hab, by simp only [Bool.not_eq_true] at hok; simp [hok]⟩
    exact hrep _ hmem rfl x hx

theorem typeMissingFrom_complete {subs types : List (IRI × IRI)} {opts : MaterializeOptions} {raw : List Axiom}
    (hraw : ∀ ax ∈ raw, ax.isHierarchyFact = true → axiomHolds i ax)
    (hsub : ∀ ax ∈ subMissingFrom subs opts raw, ax.isHierarchyFact = true → axiomHolds i ax)
    (htype : ∀ ax ∈ typeMissingFrom subs types opts raw, ax.isHierarchyFact = true → axiomHolds i ax)
    (hw : wantTypes opts = true) :
    ∀ a c, (a, c) ∈ types → i.classes c (i.individuals (.named a)) := by
  intro a c hac
  by_cases hok : typeOk (wantSub opts) (Std.HashSet.ofList subs) (covT raw) (covTsup raw) a c = true
  · unfold typeOk at hok
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hok
    rcases hok with (rfl | hT) | ⟨hws, d, hd, hS⟩
    · exact i.thingExt _
    · simp only [covT, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filterMap] at hT
      obtain ⟨ax, hax, ht⟩ := hT
      exact typePairOf_holds (hraw ax hax (typePairOf_fact ht)) ht
    · obtain ⟨ax, hax, ht⟩ := List.mem_filterMap.mp (Materialize.mem_pairSupers.mp hd)
      simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hS
      exact subMissingFrom_complete hraw hsub hws d c hS _ (typePairOf_holds (hraw ax hax (typePairOf_fact ht)) ht)
  · have hmem : Axiom.classAssertion (.named c) (.named a) ∈ typeMissingFrom subs types opts raw := by
      unfold typeMissingFrom
      simp only [hw, ↓reduceIte]
      exact List.mem_filterMap.mpr ⟨(a, c), hac, by simp only [Bool.not_eq_true] at hok; simp [hok]⟩
    exact htype _ hmem rfl

end Coverage

theorem coreOK_of_core {o : Ontology} {classes inds props : List IRI} {objCands : List (IRI × IRI)}
    {dataCands : List (IRI × Literal)} {w : Nat} {params : SatGraph.Coupled.CoupledParams}
    {outs : List (List IRI × IRI)} {dOuts : List (IRI × List Literal)} {m : CoupledMatOut}
    (h : coupledMatCore o classes inds props objCands dataCands w params outs dOuts = some m) :
    CoreOK o classes inds props objCands dataCands m := by
  obtain ⟨h1, h2⟩ := coupledMatCore_sound_complete h
  refine ⟨h1, fun hc => ?_⟩
  obtain ⟨a, b, c, d, e, f, g, hh, _, _⟩ := h2 hc
  exact ⟨a, b, c, d, e, f, g, hh⟩

/-- `CoreOK` carries over from `o` plus fresh super-properties to `o`. -/
theorem coreOK_roleExt {o : Ontology} {groups : List (List IRI)} {classes inds props : List IRI}
    {objCands : List (IRI × IRI)} {dataCands : List (IRI × Literal)} {m : CoupledMatOut}
    (hg : roleGuards o groups = true) (hp : ∀ r ∈ props, r.startsWith rpre = false)
    (hc : ∀ rb ∈ objCands, rb.1.startsWith rpre = false)
    (h : CoreOK (roleAxioms groups ++ o) classes inds props objCands dataCands m) :
    CoreOK o classes inds props objCands dataCands m := by
  have E := fun {q : Axiom} (hq : axiomAnonDocs q = []) (hf : ∀ n ∈ axiomRoleNames q, n.startsWith rpre = false) =>
    entails_roleExt_iff (D := datatypeMap) (o := o) hg hq hf
  have nil : ∀ n ∈ ([] : List IRI), n.startsWith rpre = false := fun _ h => by cases h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hcf hs => h1 hcf ((sat_roleExt_iff hg).mpr hs), fun hct => ?_⟩
  obtain ⟨hs, hsub, hun, hty, hsa, hsp, hob, hda⟩ := h2 hct
  refine ⟨(sat_roleExt_iff hg).mp hs, fun a b => ?_, fun c => ?_, fun a c => ?_, fun a b => ?_,
    fun r s => ?_, fun r a b => ?_, fun dp a l => ?_⟩
  · rw [hsub, E (by simp [axiomAnonDocs, classAnonDocs]) (by simpa [axiomRoleNames, exprRoleNames] using nil)]
  · rw [hun, E (by simp [axiomAnonDocs, classAnonDocs]) (by simpa [axiomRoleNames, exprRoleNames] using nil)]
  · rw [hty, E (by simp [axiomAnonDocs, classAnonDocs, indAnonDocs])
      (by simpa [axiomRoleNames, exprRoleNames] using nil)]
  · rw [hsa, E (by simp [axiomAnonDocs, indAnonDocs]) (by simpa [axiomRoleNames] using nil)]
  · rw [hsp]
    constructor
    · rintro ⟨hr, hs', hne, he⟩
      refine ⟨hr, hs', hne, (E (by simp [axiomAnonDocs]) ?_).mp he⟩
      intro n hn
      simp only [axiomRoleNames, opName, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact hp _ hr
      · exact hp _ hs'
    · rintro ⟨hr, hs', hne, he⟩
      refine ⟨hr, hs', hne, (E (by simp [axiomAnonDocs]) ?_).mpr he⟩
      intro n hn
      simp only [axiomRoleNames, opName, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact hp _ hr
      · exact hp _ hs'
  · rw [hob]
    constructor
    · rintro ⟨hrb, ha, hb, he⟩
      refine ⟨hrb, ha, hb, (E (by simp [axiomAnonDocs, indAnonDocs]) ?_).mp he⟩
      intro n hn
      simp only [axiomRoleNames, opName, List.mem_singleton] at hn
      subst hn; exact hc _ hrb
    · rintro ⟨hrb, ha, hb, he⟩
      refine ⟨hrb, ha, hb, (E (by simp [axiomAnonDocs, indAnonDocs]) ?_).mpr he⟩
      intro n hn
      simp only [axiomRoleNames, opName, List.mem_singleton] at hn
      subst hn; exact hc _ hrb
  · rw [hda, E (by simp [axiomAnonDocs, indAnonDocs]) (by simpa [axiomRoleNames] using nil)]

theorem coupledMatChecked_core {o : Ontology} {classes inds props allProps dataProps : List IRI}
    {objCands : List (IRI × IRI)} {dataCands : List (IRI × Literal)} {w : Nat}
    {params : SatGraph.Coupled.CoupledParams} {m : CoupledMatOut} {c : Bool}
    (h : coupledMatChecked o classes inds props allProps dataProps objCands dataCands w params = some (m, c)) :
    ∃ cands, (∀ x ∈ objCands, x ∈ cands) ∧ CoreOK o classes inds props cands dataCands m ∧
      (c = true → m.objOpen = [] ∧ m.dataOpen = [] ∧ roleGuards o (roleGroupsKeyed allProps |>.map (·.2)) = true ∧
        coupledMatCore (roleAxioms (roleGroupsKeyed allProps |>.map (·.2)) ++ o) classes inds props cands
          dataCands w params (objOutsU inds allProps (roleGroupsKeyed allProps) cands)
          (dataOuts dataProps dataCands) = some m) := by
  unfold coupledMatChecked at h
  dsimp only at h
  have plainOK : ∀ {m' : CoupledMatOut} {c' : Bool},
      (coupledMatCore o classes inds props objCands dataCands w params).map (·, false) = some (m', c') →
      ∃ cands, (∀ x ∈ objCands, x ∈ cands) ∧ CoreOK o classes inds props cands dataCands m' ∧
        (c' = true → False) := by
    intro m' c' hp
    obtain ⟨m0, h0, he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact ⟨_, fun _ hx => hx, coreOK_of_core h0, fun h => by cases h⟩
  split at h
  · obtain ⟨cands, hc, hok, hf⟩ := plainOK h
    exact ⟨cands, hc, hok, fun ht => (hf ht).elim⟩
  rename_i hguard
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
    Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hguard
  obtain ⟨⟨hg, hp⟩, _⟩ := hguard
  have hp' : ∀ r ∈ props, r.startsWith rpre = false := hp
  have runOK : ∀ {cands : List (IRI × IRI)} {m' : CoupledMatOut},
      (if candsGuard cands then
        coupledMatCore (roleAxioms (roleGroupsKeyed allProps |>.map (·.2)) ++ o) classes inds props cands
          dataCands w params (objOutsU inds allProps (roleGroupsKeyed allProps) cands)
          (dataOuts dataProps dataCands) else none) = some m' →
      CoreOK o classes inds props cands dataCands m' ∧
        coupledMatCore (roleAxioms (roleGroupsKeyed allProps |>.map (·.2)) ++ o) classes inds props cands
          dataCands w params (objOutsU inds allProps (roleGroupsKeyed allProps) cands)
          (dataOuts dataProps dataCands) = some m' := by
    intro cands m' hr
    split at hr
    · rename_i hcg
      have hc : ∀ rb ∈ cands, rb.1.startsWith rpre = false := fun rb hrb => by
        simp only [candsGuard, List.all_eq_true, Bool.not_eq_true'] at hcg
        exact hcg rb hrb
      exact ⟨coreOK_roleExt hg hp' hc (coreOK_of_core hr), hr⟩
    · cases hr
  split at h
  · obtain ⟨cands, hc, hok, hf⟩ := plainOK h
    exact ⟨cands, hc, hok, fun ht => (hf ht).elim⟩
  rename_i m0 h0
  split at h
  · split at h
    · rename_i m1 h1
      cases h
      obtain ⟨hok, hcore⟩ := runOK h1
      refine ⟨_, fun x hx => List.mem_append_left _ hx, hok, fun hc => ?_⟩
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      exact ⟨hc.1, hc.2, hg, hcore⟩
    · obtain ⟨cands, hc, hok, hf⟩ := plainOK h
      exact ⟨cands, hc, hok, fun ht => (hf ht).elim⟩
  · cases h
    obtain ⟨hok, hcore⟩ := runOK h0
    refine ⟨_, fun _ hx => hx, hok, fun hc => ?_⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact ⟨hc.1, hc.2, hg, hcore⟩

theorem mem_dataOuts_self {dataProps : List IRI} {dataCands : List (IRI × Literal)} {dp : IRI}
    (hdp : dp ∈ dataProps) :
    (dp, (dataCands.filter fun c => c.1 == dp && (datatypeMap.lexicalValue c.2).isSome).map (·.2)) ∈
      dataOuts dataProps dataCands :=
  List.mem_map.mpr ⟨dp, hdp, rfl⟩

/-- Literals with one value are interchangeable in an entailed data assertion. -/
theorem entails_data_congr {o : Ontology} {dp a : IRI} {v l : Literal} {w : datatypeMap.Value}
    (hv : datatypeMap.lexicalValue v = some w) (hl : datatypeMap.lexicalValue l = some w)
    (h : Entails datatypeMap o [.dataAssertion dp (.named a) v]) :
    Entails datatypeMap o [.dataAssertion dp (.named a) l] := by
  refine entails_of_holds fun J hJ => ?_
  have hd := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h hJ
  have he : J.literalValue l = J.literalValue v :=
    (J.lexicalAgreement l w hl).trans (J.lexicalAgreement v w hv).symm
  show J.dataProperties dp _ (J.literalValue l)
  rw [he]; exact hd

/-- **Completeness of property assertions.** When both checks are clear, every entailed object
    property assertion between named individuals along a checked property is found, and every entailed
    data property assertion with a well-formed value is found up to a literal with the same value. -/
theorem coupledMatChecked_complete {o : Ontology} {classes inds props allProps dataProps : List IRI}
    {objCands : List (IRI × IRI)} {dataCands : List (IRI × Literal)} {w : Nat}
    {params : SatGraph.Coupled.CoupledParams} {m : CoupledMatOut}
    (h : coupledMatChecked o classes inds props allProps dataProps objCands dataCands w params = some (m, true))
    (hc : m.consistent = true) :
    (∀ r a b, r ∈ allProps → a ∈ inds → b ∈ inds →
      Entails datatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] → (r, a, b) ∈ m.objAsserts) ∧
    (∀ dp a v x, dp ∈ dataProps → a ∈ inds → datatypeMap.lexicalValue v = some x →
      Entails datatypeMap o [.dataAssertion dp (.named a) v] →
      ∃ l, datatypeMap.lexicalValue l = some x ∧ (dp, a, l) ∈ m.dataAsserts) := by
  obtain ⟨cands, _, hok, hchk⟩ := coupledMatChecked_core h
  obtain ⟨hoo, hdo, hg, hcore⟩ := hchk rfl
  obtain ⟨_, _, _, _, _, _, _, _, hoOpen, hdOpen⟩ := (coupledMatCore_sound_complete hcore).2 hc
  obtain ⟨_, _, _, _, _, _, hobj, hdata⟩ := hok.2 hc
  refine ⟨fun r a b hr ha hb he => ?_, fun dp a v x hdp ha hv he => ?_⟩
  · by_cases hrb : (r, b) ∈ cands
    · exact (hobj r a b).mpr ⟨hrb, ha, hb, he⟩
    · obtain ⟨rs, hrs, u, hu, hcov⟩ := objOutsU_cover (gk := roleGroupsKeyed allProps) hb hr hrb
      have he' : Entails datatypeMap (roleAxioms (roleGroupsKeyed allProps |>.map (·.2)) ++ o)
          [.objectAssertion (.named u) (.named a) (.named b)] := by
        rcases hcov with rfl | ⟨k, rs', rfl, hk, hr'⟩
        · exact entails_append_of he (by simp [axiomAnonDocs, indAnonDocs])
        · exact entails_rnm_of hk hr' he
      have := hoOpen rs b u a hrs hu ha hb he'
      rw [hoo] at this; cases this
  · rcases hdOpen dp _ a v (mem_dataOuts_self hdp) ha
      (entails_append_of he (by simp [axiomAnonDocs, indAnonDocs])) with hin | ⟨J, _, l, hl, hJ⟩
    · rw [hdo] at hin; cases hin
    · obtain ⟨⟨dp', l'⟩, hmem, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hcand, hok⟩ := List.mem_filter.mp hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨rfl, hsome⟩ := hok
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      have hxy : y = x := (literal_value_eq_iff J hy hv).mp hJ
      subst hxy
      exact ⟨l', hy, (hdata dp' a l').mpr ⟨hcand, ha, entails_data_congr hv hy he⟩⟩

/-- `coupledMaterializeWith` meets the `materializeWith_entailed` specification, its core output is
    sound and complete (`coupledMatCore_sound_complete`), and every axiom of a requested category is
    either asserted or inferred. -/
theorem coupledMaterializeWith_spec {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {opts : MaterializeOptions} {numWorkers : Nat} {params : SatGraph.Coupled.CoupledParams}
    {m : CoupledMatOut} {res : MaterializeResult}
    (hm : coupledMaterializeWith o decls opts numWorkers params = some (m, res)) :
    (res.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (res.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ a ∈ res.inferredAxioms, Entails datatypeMap o [a] ∧ axiomAnonDocs a = []) ∧
      (opts.includeAsserted = true →
        ∀ i : Interpretation datatypeMap, models i res.materializedOntology ↔ models i o) ∧
      (∀ ax ∈ rawComplete m opts, ax ∈ o ∨ ax ∈ res.inferredAxioms)) ∧
    ∃ classes inds props objCands dataCands,
      CoreOK o classes inds props objCands dataCands m ∧ m.consistent = res.consistent := by
  unfold coupledMaterializeWith at hm
  dsimp only at hm
  split at hm
  · cases hm
  rename_i m' c hchk
  obtain ⟨_, _, hspec, _⟩ := coupledMatChecked_core hchk
  split at hm
  case isFalse hcons =>
    cases hm
    refine ⟨fun _ => hspec.1 (by simpa using hcons), fun h => (by cases h), _, _, _, _, _, hspec, ?_⟩
    simpa using hcons
  case isTrue hcons =>
    cases hm
    obtain ⟨hsat, hsubs, hunsat, htypes, hsame, hsubp, hobj, hdata⟩ := hspec.2 hcons
    have hraw : ∀ ax ∈ rawComplete m opts, Entails datatypeMap o [ax] ∧ axiomAnonDocs ax = [] := by
      intro ax hax
      rcases List.mem_append.mp hax with hax | hax
      case inr =>
        rcases mem_repairs hax with ⟨a, b, h, rfl⟩ | ⟨a, c, h, rfl⟩ | ⟨a, b, h, rfl⟩
        · exact ⟨((hsubs a b).mp h).2.2, by simp [axiomAnonDocs, classAnonDocs]⟩
        · exact ⟨((htypes a c).mp h).2.2, by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]⟩
        · exact ⟨((hsame a b).mp h).2.2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
      rcases mem_rawInferred hax with ⟨a, b, h, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨a, c, h, rfl⟩ |
          ⟨r, s, h, rfl⟩ | ⟨r, a, b, h, rfl⟩ | ⟨dp, a, l, h, rfl⟩ | ⟨a, b, h, rfl⟩
      · exact ⟨((hsubs a b).mp h).2.2, by simp [axiomAnonDocs, classAnonDocs]⟩
      · refine ⟨entails_equivalent fun a ha b hb hne => ((hsubs a b).mp (hg a ha b hb hne)).2.2, ?_⟩
        simp only [axiomAnonDocs, List.flatMap_eq_nil_iff, List.mem_map]
        rintro _ ⟨a, _, rfl⟩; simp [classAnonDocs]
      · exact ⟨((hunsat c).mp hc).2, by simp [axiomAnonDocs, classAnonDocs]⟩
      · exact ⟨((htypes a c).mp h).2.2, by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]⟩
      · exact ⟨((hsubp r s).mp h).2.2.2, by simp [axiomAnonDocs]⟩
      · exact ⟨((hobj r a b).mp h).2.2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
      · exact ⟨((hdata dp a l).mp h).2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
      · exact ⟨((hsame a b).mp h).2.2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
    have hinf : ∀ a ∈ dedupBy FunctionalSyntax.renderAxiom ((rawComplete m opts).filter fun ax =>
        !((assertedIndex o).getD (FunctionalSyntax.renderAxiom ax) []).contains ax),
        Entails datatypeMap o [a] ∧ axiomAnonDocs a = [] := fun a ha =>
      hraw a (List.mem_filter.mp (mem_dedupBy ha)).1
    refine ⟨fun h => (by cases h), fun _ => ⟨hsat, hinf, ?_, ?_⟩, _, _, _, _, _, hspec, by simpa using hcons⟩
    · intro hasr i
      simp only [hasr, ↓reduceIte]
      constructor
      · rintro ⟨assign, hs⟩
        exact ⟨assign, fun a ha => hs a (List.mem_append_left _ ha)⟩
      · rintro ⟨assign, hs⟩
        refine ⟨assign, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact hs a ha
        · obtain ⟨hent, hno⟩ := hinf a ha
          obtain ⟨assign', hs'⟩ := hent i ⟨assign, hs⟩
          exact (axiomHolds_withAnonymous_agree i (a1 := assign) (a2 := assign')
            (fun d hd => by simp [hno] at hd)).mpr (hs' a (List.mem_singleton.mpr rfl))
    · intro ax hax
      by_cases hc : ((assertedIndex o).getD (FunctionalSyntax.renderAxiom ax) []).contains ax = true
      · left
        exact mem_assertedIndex (List.contains_iff_mem.mp hc)
      · right
        exact mem_dedupBy_of_mem (List.mem_filter.mpr ⟨hax, by simpa using hc⟩)

/-- **`assertions_complete` is proved.** When `coupledMaterializeWith` reports
    `assertionsComplete`, the ontology is consistent and its core output holds every entailed object
    property assertion between named individuals and every entailed data property assertion with a
    well-formed value (up to a literal with the same value), for the categories requested. -/
theorem coupledMaterializeWith_assertions_complete {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {opts : MaterializeOptions} {numWorkers : Nat} {params : SatGraph.Coupled.CoupledParams}
    {m : CoupledMatOut} {res : MaterializeResult}
    (hm : coupledMaterializeWith o decls opts numWorkers params = some (m, res))
    (hc : res.assertionsComplete = true) :
    res.consistent = true ∧
    (opts.includeObjectPropertyAssertions = true →
      ∀ r a b, r ∈ Materialize.collectNamedObjectProperties o decls →
        a ∈ Classification.collectNamedIndividuals o decls → b ∈ Classification.collectNamedIndividuals o decls →
        Entails datatypeMap o [.objectAssertion (.named r) (.named a) (.named b)] → (r, a, b) ∈ m.objAsserts) ∧
    (opts.includeDataPropertyAssertions = true →
      ∀ dp a v x, dp ∈ Materialize.namedDataProperties o decls →
        a ∈ Classification.collectNamedIndividuals o decls → datatypeMap.lexicalValue v = some x →
        Entails datatypeMap o [.dataAssertion dp (.named a) v] →
        ∃ l, datatypeMap.lexicalValue l = some x ∧ (dp, a, l) ∈ m.dataAsserts) := by
  unfold coupledMaterializeWith at hm
  dsimp only at hm
  split at hm
  · cases hm
  rename_i m' c hchk
  split at hm
  case isFalse => cases hm; cases hc
  case isTrue hcons =>
    cases hm
    have hc' : c = true := hc
    subst hc'
    obtain ⟨hobj, hdata⟩ := coupledMatChecked_complete hchk hcons
    refine ⟨rfl, fun ho r a b hr ha hb he => hobj r a b (by simpa [ho] using hr) ha hb he,
      fun hd dp a v x hdp ha hv he => hdata dp a v x (by simpa [hd] using hdp) ha hv he⟩

/-- **The written hierarchy, types and same-individuals are complete.** On a consistent answer, the
    hierarchy facts of the input and the written axioms entail, in any datatype map `D`, every
    entailed `SubClassOf` between classified named
    classes, every entailed `ClassAssertion` of a named individual to such a class and every entailed
    `SameIndividual` between named individuals, for each category requested: direct by default, so
    the dropped indirect axioms follow from the written ones (`rawComplete_sub`). -/
theorem coupledMaterializeWith_complete {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {opts : MaterializeOptions} {numWorkers : Nat} {params : SatGraph.Coupled.CoupledParams}
    {m : CoupledMatOut} {res : MaterializeResult} {D : DatatypeMap}
    (hm : coupledMaterializeWith o decls opts numWorkers params = some (m, res))
    (hcons : res.consistent = true) :
    (wantSub opts = true → ∀ a b, a ∈ matClasses o decls → b ∈ matClasses o decls →
      Entails datatypeMap o [.subClassOf (.named a) (.named b)] →
      Entails D (hierarchyFacts (o ++ res.inferredAxioms)) [.subClassOf (.named a) (.named b)]) ∧
    (wantTypes opts = true → ∀ a c, a ∈ Classification.collectNamedIndividuals o decls → c ∈ matClasses o decls →
      Entails datatypeMap o [.classAssertion (.named c) (.named a)] →
      Entails D (hierarchyFacts (o ++ res.inferredAxioms)) [.classAssertion (.named c) (.named a)]) ∧
    (opts.includeSameIndividuals = true → ∀ a b, a ∈ Classification.collectNamedIndividuals o decls →
      b ∈ Classification.collectNamedIndividuals o decls → a ≠ b →
      Entails datatypeMap o [.sameIndividuals [.named a, .named b]] →
      Entails D (hierarchyFacts (o ++ res.inferredAxioms)) [.sameIndividuals [.named a, .named b]]) ∧
    (opts.includeSubObjectProperties = true → ∀ r s, r ∈ Materialize.collectNamedObjectProperties o decls →
      s ∈ Materialize.collectNamedObjectProperties o decls → r ≠ s →
      Entails datatypeMap o [.subObjectProperty (.named r) (.named s)] →
      Entails D (hierarchyFacts (o ++ res.inferredAxioms)) [.subObjectProperty (.named r) (.named s)]) := by
  have hspec := coupledMaterializeWith_spec hm
  obtain ⟨_, _, _, hwritten⟩ := hspec.2.1 hcons
  have hall : ∀ J : Interpretation D, satisfies J (hierarchyFacts (o ++ res.inferredAxioms)) →
      ∀ ax ∈ rawComplete m opts, ax.isHierarchyFact = true → axiomHolds J ax := fun J hJ ax hax hf => by
    rcases hwritten ax hax with h | h
    · exact holds_of_hierarchyFacts hJ (List.mem_append_left _ h) hf
    · exact holds_of_hierarchyFacts hJ (List.mem_append_right _ h) hf
  unfold coupledMaterializeWith at hm
  dsimp only at hm
  split at hm
  · cases hm
  rename_i m' c hchk
  obtain ⟨_, _, hcoreOK, _⟩ := coupledMatChecked_core hchk
  split at hm
  case isFalse => cases hm; cases hcons
  case isTrue hc =>
    cases hm
    obtain ⟨_, hsubs, _, htypes, hsame, hsubp, _⟩ := hcoreOK.2 hc
    refine ⟨fun hw a b ha hb he => ?_, fun hw a c ha hc' he => ?_, fun hw a b ha hb hne he => ?_,
      fun hw r s hr hs hne he => ?_⟩
    · exact entails_hierarchyFacts_of_holds fun J hJ =>
        rawComplete_sub (hall J hJ) hw a b ((hsubs a b).mpr ⟨ha, hb, he⟩)
    · exact entails_hierarchyFacts_of_holds fun J hJ =>
        rawComplete_types (hall J hJ) hw a c ((htypes a c).mpr ⟨ha, hc', he⟩)
    · refine entails_hierarchyFacts_of_holds fun J hJ => ?_
      have heq := rawComplete_same (hall J hJ) hw a b ((hsame a b).mpr ⟨ha, hb, hne, he⟩)
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    · have hin : (r, s) ∈ m.subProps := (hsubp r s).mpr ⟨by simpa [hw] using hr, by simpa [hw] using hs, hne, he⟩
      have hraw : Axiom.subObjectProperty (.named r) (.named s) ∈ rawComplete m opts := by
        refine List.mem_append_left _ ?_
        unfold rawInferred
        simp only [hw, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨(r, s), hin, rfl⟩))))
      exact entails_hierarchyFacts_of_holds fun J hJ => hall J hJ _ hraw rfl

end OutputProof

end Sabrina.OWL2.CoupledMaterialize
