import Sabrina.Semantics.SROIQD.Semantics
import Proofs.Semantics.Data.DataRanges
import Proofs.Logics.RoleChains.SimpleRoles

/-! Proofs about `Sabrina.Semantics.SROIQD.Semantics`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole RoleTheory roleClosure)
open Sabrina.RoleChains (Chain)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)

theorem objectHolds_oriented {dm : DatatypeMap} (i : Interpretation dm)
    (r : OrientedRole) (x y : i.Object) :
    objectHolds i (orientedToObjProp r) x y ↔ holdsOriented i r x y := by
  rcases r with ⟨r, _ | _⟩ <;> rfl

theorem toClassExpr_iff {dm : DatatypeMap} (i : Interpretation dm) (x : i.Object) (c : Concept) :
    classHolds i x c.toClassExpr ↔ holds i x c := by
  induction c generalizing x with
  | top => exact ⟨fun _ => trivial, fun _ => i.thingExt x⟩
  | bottom => exact ⟨i.nothingExt x, False.elim⟩
  | lit s bit => cases bit <;> rfl
  | nom a bit => cases bit <;> simp [Concept.toClassExpr, classHolds, holds, eq_comm] <;> exact Iff.rfl
  | self r bit => cases bit <;> simp [Concept.toClassExpr, classHolds, holds, objectHolds_oriented]
  | conj a b ha hb => simp only [Concept.toClassExpr, classHolds, holds, ha, hb]
  | disj a b ha hb => simp only [Concept.toClassExpr, classHolds, holds, ha, hb]
  | some r c ih => simp only [Concept.toClassExpr, classHolds, objectHolds_oriented, holds, ih]
  | all r c ih => simp only [Concept.toClassExpr, classHolds, objectHolds_oriented, holds, ih]
  | min n r c ih => simp only [Concept.toClassExpr, classHolds, objectHolds_oriented, holds, AtLeast, ih]
  | max n r c ih => simp only [Concept.toClassExpr, classHolds, objectHolds_oriented, holds, AtLeast, ih]
  | dataSome r d => rfl
  | dataAll r d => rfl
  | dataValue r l bit => cases bit <;> rfl
  | dataMin n r d => rfl
  | dataMax n r d => rfl

theorem holds_dual (i : Interpretation dm) (x : i.Object) (c : Concept) :
    holds i x c.dual ↔ ¬ holds i x c := by
  classical
  induction c generalizing x with
  | top | bottom => simp [Concept.dual, holds]
  | lit p sign => cases sign <;> simp [Concept.dual, holds]
  | nom a sign => cases sign <;> simp [Concept.dual, holds]
  | self r sign => cases sign <;> simp [Concept.dual, holds]
  | conj a b ha hb =>
    simp only [Concept.dual, holds, ha, hb]
    exact Classical.not_and_iff_not_or_not.symm
  | disj a b ha hb => simp [Concept.dual, holds, ha, hb]
  | some r c ih => simp [Concept.dual, holds, ih]
  | all r c ih => simp [Concept.dual, holds, ih, Classical.not_imp]
  | min n r c =>
    cases n with
    | zero =>
      have h : AtLeast 0 (fun y => holdsOriented i r x y ∧ holds i y c) :=
        ⟨[], rfl, List.nodup_nil, by simp⟩
      simp [Concept.dual, holds, h]
    | succ n => rfl
  | max n r c => simp [Concept.dual, holds]
  | dataSome r d => simp [Concept.dual, holds, dataHolds]
  | dataAll r d => simp [Concept.dual, holds, dataHolds, Classical.not_imp]
  | dataValue r l sign => cases sign <;> simp [Concept.dual, holds]
  | dataMin n r d =>
    cases n with
    | zero =>
      have h : AtLeast 0 (fun y => i.dataProperties r x y ∧ dataHolds i y d) :=
        ⟨[], rfl, List.nodup_nil, by simp⟩
      simp [Concept.dual, holds, h]
    | succ n => rfl
  | dataMax n r d => simp [Concept.dual, holds]

theorem rolePath_objPath {dm : DatatypeMap} (i : Interpretation dm)
    (rs : List OrientedRole) (x y : i.Object) :
    rolePath i (rs.map orientedToObjProp) x y ↔ objPath i rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r tail ih => simp only [List.map_cons, rolePath, objectHolds_oriented, objPath, ih]

private theorem objPath_append (i : Interpretation dm) (u v : List OrientedRole)
    (x y : i.Object) :
    objPath i (u ++ v) x y ↔ ∃ z, objPath i u x z ∧ objPath i v z y := by
  induction u generalizing x with
  | nil => simp [objPath]
  | cons r tail ih =>
    constructor
    · rintro ⟨a, hr, hp⟩
      obtain ⟨z, ht, hv⟩ := (ih a).mp hp
      exact ⟨z, ⟨a, hr, ht⟩, hv⟩
    · rintro ⟨z, ⟨a, hr, ht⟩, hv⟩
      exact ⟨a, hr, (ih a).mpr ⟨z, ht, hv⟩⟩

theorem objPath_flip {i : Interpretation dm} {rs : List OrientedRole}
    {x y : i.Object} (h : objPath i rs x y) :
    objPath i (RoleChains.TransitivePaths.flipWord rs) y x := by
  induction rs generalizing x with
  | nil => exact h.symm
  | cons r rs ih =>
    obtain ⟨z, hr, htail⟩ := h
    simp only [RoleChains.TransitivePaths.flipWord, List.map_cons, List.reverse_cons]
    refine (objPath_append i _ _ _ _).mpr ⟨z, ih htail, x, ?_, rfl⟩
    rcases r with ⟨_, _ | _⟩ <;> exact hr

theorem objPath_flip_iff (i : Interpretation dm) (rs : List OrientedRole)
    (x y : i.Object) :
    objPath i (RoleChains.TransitivePaths.flipWord rs) y x ↔ objPath i rs x y := by
  exact ⟨fun h => by simpa using objPath_flip h, objPath_flip⟩

private theorem sat_append {dm : DatatypeMap} {i : Interpretation dm} {a b : Ontology} :
    satisfies i (a ++ b) ↔ satisfies i a ∧ satisfies i b :=
  ⟨fun h => ⟨fun ax hx => h ax (List.mem_append_left _ hx),
             fun ax hx => h ax (List.mem_append_right _ hx)⟩,
   fun ⟨ha, hb⟩ ax hx => (List.mem_append.mp hx).elim (ha ax) (hb ax)⟩

private theorem sat_map {α : Type} {dm : DatatypeMap} {i : Interpretation dm}
    {xs : List α} {f : α → Axiom} :
    satisfies i (xs.map f) ↔ ∀ a ∈ xs, axiomHolds i (f a) :=
  ⟨fun h a ha => h _ (List.mem_map_of_mem ha),
   fun h _ hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h a ha⟩

theorem satisfies_toOntology_iff {dm : DatatypeMap} (i : Interpretation dm) (p : Problem) :
    satisfies i p.toOntology ↔ p.Models i := by
  simp only [Problem.toOntology, sat_append, sat_map]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq x hx
      exact (toClassExpr_iff i x q.sup).mp (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 q hq x ((toClassExpr_iff i x q.sub).mpr hx))
    · intro rs hrs x y hxy
      exact (objectHolds_oriented i rs.2 x y).mp (h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 rs hrs x y ((objectHolds_oriented i rs.1 x y).mpr hxy))
    · intro c hc x y hp
      exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 c hc x y ((rolePath_objPath i c.body x y).mpr hp)
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · intro rs hrs x y ⟨h1, h2⟩
      have hd := h.1.1.1.1.1.1.1.1.1.1.1.1.2 rs hrs
      simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        and_true, objectHolds_oriented] at hd
      exact hd.1 x y ⟨h1, h2⟩
    · exact h.1.1.1.1.1.1.1.1.1.1.1.2
    · intro rs hrs x y ⟨h1, h2⟩
      have hd := h.1.1.1.1.1.1.1.1.1.1.2 rs hrs
      simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        and_true] at hd
      exact hd.1 x y ⟨h1, h2⟩
    · exact h.1.1.1.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.1.1.1.2
    · intro k hk x y hx hy hnx hny ho hd
      refine h.1.1.1.1.1.1.1.2 k hk x y ((toClassExpr_iff i x k.cls).mpr hx)
        ((toClassExpr_iff i y k.cls).mpr hy) hnx hny ?_ hd
      intro r hr
      obtain ⟨rn, hrn, rfl⟩ := List.mem_map.mp hr
      obtain ⟨z, hnz, hxz, hyz⟩ := ho rn hrn
      exact ⟨z, hnz, (objectHolds_oriented i rn x z).mpr hxz, (objectHolds_oriented i rn y z).mpr hyz⟩
    · intro ac hac
      exact (toClassExpr_iff i _ ac.2).mp (h.1.1.1.1.1.1.2 ac hac)
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · intro ab hab
      have hs := h.1.1.1.2 ab hab
      exact hs ab.1 (by simp) ab.2 (by simp)
    · intro ab hab
      have hd := h.1.1.2 ab hab
      simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        and_true] at hd
      exact hd.1
    · exact h.1.2
    · exact h.2
  · intro hm
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro q hq x hx
      exact (toClassExpr_iff i x q.sup).mpr (hm.tbox q hq x ((toClassExpr_iff i x q.sub).mp hx))
    · intro rs hrs x y hxy
      exact (objectHolds_oriented i rs.2 x y).mpr (hm.rules rs hrs x y ((objectHolds_oriented i rs.1 x y).mp hxy))
    · intro c hc x y hp
      exact hm.chains c hc x y ((rolePath_objPath i c.body x y).mp hp)
    · exact hm.reflexive
    · exact hm.irreflexive
    · exact hm.asymmetric
    · intro rs hrs
      simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        and_true, objectHolds_oriented]
      exact ⟨hm.disjoint rs hrs, by simp⟩
    · exact hm.subData
    · intro rs hrs
      simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        and_true]
      exact ⟨hm.disjointData rs hrs, by simp⟩
    · exact hm.funcData
    · exact hm.dataRanges
    · intro k hk x y hx hy hnx hny ho hd
      refine hm.keys k hk x y ((toClassExpr_iff i x k.cls).mp hx)
        ((toClassExpr_iff i y k.cls).mp hy) hnx hny ?_ hd
      intro rn hrn
      obtain ⟨z, hnz, hxz, hyz⟩ := ho (orientedToObjProp rn) (List.mem_map_of_mem hrn)
      exact ⟨z, hnz, (objectHolds_oriented i rn x z).mp hxz, (objectHolds_oriented i rn y z).mp hyz⟩
    · intro ac hac
      exact (toClassExpr_iff i _ ac.2).mpr (hm.classAssertions ac hac)
    · exact hm.objAssertions
    · exact hm.negObjAssertions
    · intro ab hab a ha b hb
      have heq := hm.sameInds ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    · intro ab hab
      simp only [axiomHolds, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
        and_true]
      exact ⟨hm.diffInds ab hab, by simp⟩
    · exact hm.dataAssertions
    · exact hm.negDataAssertions

theorem satisfiable_iff_sat (p : Problem) (hroot : p.root = .top) :
    Satisfiable datatypeMap p.toOntology ↔ p.Sat := by
  constructor
  · rintro ⟨i, assign, hsat⟩
    let j := i.withAnonymous assign
    obtain ⟨x⟩ := j.objectNonempty
    exact ⟨j, (satisfies_toOntology_iff j p).mp hsat, x, by rw [hroot]; trivial⟩
  · rintro ⟨i, hm, _⟩
    exact ⟨i, satisfies_models ((satisfies_toOntology_iff i p).mpr hm)⟩

private theorem dataHolds_withAnonymous (i : Interpretation datatypeMap)
    (assign : String → String → i.Object) (y : i.Data) (d : DataRange) :
    dataHolds (i.withAnonymous assign) y d ↔ dataHolds i y d := by
  induction d with
  | datatype _ => rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ha hb => exact and_congr ha hb
  | union _ _ ha hb => exact or_congr ha hb
  | oneOf _ => rfl
  | restriction _ _ => rfl

theorem holds_withAnonymous_of_noAnon (i : Interpretation datatypeMap)
    (assign : String → String → i.Object) (x : i.Object) (c : Concept)
    (hno : c.hasNoAnon = true) :
    holds (i.withAnonymous assign) x c ↔ holds i x c := by
  induction c generalizing x with
  | top | bottom => rfl
  | lit _ b => cases b <;> rfl
  | nom ind b =>
    cases ind with
    | anonymous _ _ => simp [Concept.hasNoAnon] at hno
    | named _ => cases b <;> rfl
  | self r b => rcases r with ⟨_, _ | _⟩ <;> cases b <;> rfl
  | conj a b ha hb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hno
    exact and_congr (ha x h1) (hb x h2)
  | disj a b ha hb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hno
    exact or_congr (ha x h1) (hb x h2)
  | some r c ih =>
    rcases r with ⟨_, _ | _⟩ <;>
    · simp only [holds, holdsOriented, Interpretation.withAnonymous]
      exact exists_congr fun y => and_congr Iff.rfl (ih y hno)
  | all r c ih =>
    rcases r with ⟨_, _ | _⟩ <;>
    · simp only [holds, holdsOriented, Interpretation.withAnonymous]
      exact forall_congr' fun y => imp_congr Iff.rfl (ih y hno)
  | min n r c ih =>
    rcases r with ⟨_, _ | _⟩ <;>
    · simp only [holds, holdsOriented, Interpretation.withAnonymous]
      exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hno).mp (hp y hy).2⟩⟩,
             fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hno).mpr (hp y hy).2⟩⟩⟩
  | max n r c ih =>
    rcases r with ⟨_, _ | _⟩ <;>
    · simp only [holds, holdsOriented, Interpretation.withAnonymous]
      exact not_congr
        ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hno).mp (hp y hy).2⟩⟩,
         fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih y hno).mpr (hp y hy).2⟩⟩⟩
  | dataSome r d =>
    simp only [holds, Interpretation.withAnonymous]
    exact exists_congr fun y => and_congr Iff.rfl (dataHolds_withAnonymous i assign y d)
  | dataAll r d =>
    simp only [holds, Interpretation.withAnonymous]
    exact forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withAnonymous i assign y d)
  | dataValue _ _ b => cases b <;> rfl
  | dataMin n r d =>
    simp only [holds, Interpretation.withAnonymous]
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (dataHolds_withAnonymous i assign y d).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (dataHolds_withAnonymous i assign y d).mpr (hp y hy).2⟩⟩⟩
  | dataMax n r d =>
    simp only [holds, Interpretation.withAnonymous]
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (dataHolds_withAnonymous i assign y d).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (dataHolds_withAnonymous i assign y d).mpr (hp y hy).2⟩⟩⟩

theorem Problem.checkSimple_iff {p : Problem} :
    p.checkSimple = true ↔ ∀ r ∈ p.simpleRoles, RoleChains.SimpleRoles.Simple p.rules p.chains r := by
  unfold Problem.checkSimple
  rw [List.all_eq_true]
  exact ⟨fun h r hr => RoleChains.SimpleRoles.check_iff.mp (h r hr),
         fun h r hr => RoleChains.SimpleRoles.check_iff.mpr (h r hr)⟩

end Sabrina.OWL2.SROIQD
