import Sabrina.Frontend.Preprocess.PropertyModule
import Proofs.Frontend.Preprocess.Locality

/-! Dropping the property axioms that nothing uses keeps satisfiability and all subsumptions. -/

namespace Sabrina.OWL2.ModuleExtraction

open Sabrina.OWL2
open Sabrina.OWL2.Profile

namespace UsedProperties

/-- `u` has the properties of `σ`. -/
def Covers (u : UsedProperties) (σ : Sig) : Prop :=
  (∀ r ∈ σ.obj, r ∈ u.obj) ∧ ∀ p ∈ σ.data, p ∈ u.data

/-- Everything in `u` is in `v`. -/
def Le (u v : UsedProperties) : Prop :=
  (∀ r ∈ u.obj, r ∈ v.obj) ∧ ∀ p ∈ u.data, p ∈ v.data

theorem Le.refl (u : UsedProperties) : u.Le u := ⟨fun _ h => h, fun _ h => h⟩

theorem Le.trans {u v w : UsedProperties} (h₁ : u.Le v) (h₂ : v.Le w) : u.Le w :=
  ⟨fun r h => h₂.1 r (h₁.1 r h), fun p h => h₂.2 p (h₁.2 p h)⟩

theorem Covers.mono {u v : UsedProperties} {σ : Sig} (h : u.Covers σ) (huv : u.Le v) : v.Covers σ :=
  ⟨fun r hr => huv.1 r (h.1 r hr), fun p hp => huv.2 p (h.2 p hp)⟩

theorem covers_empty (u : UsedProperties) : u.Covers Sig.empty :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem Covers.union {u : UsedProperties} {σ τ : Sig} (h₁ : u.Covers σ) (h₂ : u.Covers τ) :
    u.Covers (σ.union τ) := by
  constructor <;> intro x hx <;> simp only [Sig.union, Sig.mem_foldl_addUnique] at hx
  · exact hx.elim (h₁.1 x) (h₂.1 x)
  · exact hx.elim (h₁.2 x) (h₂.2 x)

theorem Covers.addCls {u : UsedProperties} {σ : Sig} (h : u.Covers σ) (c : IRI) : u.Covers (σ.addCls c) := by
  unfold Sig.addCls; split
  · exact h
  · exact h

theorem Covers.addObj {u : UsedProperties} {σ : Sig} (h : u.Covers σ) {r : IRI} (hr : r ∈ u.obj) :
    u.Covers (σ.addObj r) := by
  unfold Sig.addObj; split
  · exact h
  · refine ⟨fun x hx => ?_, h.2⟩
    rcases mem_addUnique.mp hx with rfl | hx
    · exact hr
    · exact h.1 x hx

theorem Covers.addData {u : UsedProperties} {σ : Sig} (h : u.Covers σ) {p : IRI} (hp : p ∈ u.data) :
    u.Covers (σ.addData p) := by
  unfold Sig.addData; split
  · exact h
  · refine ⟨h.1, fun x hx => ?_⟩
    rcases mem_addUnique.mp hx with rfl | hx
    · exact hp
    · exact h.2 x hx

theorem le_addObj (u : UsedProperties) (r : ObjectProperty) :
    u.Le (u.addObj r) ∧ objPropIRI r ∈ (u.addObj r).obj :=
  ⟨⟨fun _ h => Std.HashSet.mem_insert.mpr (.inr h), fun _ h => h⟩, Std.HashSet.mem_insert_self⟩

theorem le_addData (u : UsedProperties) (p : IRI) : u.Le (u.addData p) ∧ p ∈ (u.addData p).data :=
  ⟨⟨fun _ h => h, fun _ h => Std.HashSet.mem_insert.mpr (.inr h)⟩, Std.HashSet.mem_insert_self⟩

theorem addExpr_spec : ∀ (e : ClassExpr) (u : UsedProperties),
    u.Le (addExpr e u) ∧ (addExpr e u).Covers (exprSig e) := by
  have obj : ∀ (r : ObjectProperty) (a : ClassExpr),
      (∀ u, u.Le (addExpr a u) ∧ (addExpr a u).Covers (exprSig a)) → ∀ u : UsedProperties,
      u.Le (addExpr a (u.addObj r)) ∧
        (addExpr a (u.addObj r)).Covers ((exprSig a).addObj (objPropIRI r)) := fun r a ih u =>
    ⟨(le_addObj u r).1.trans (ih _).1, (ih _).2.addObj ((ih _).1.1 _ (le_addObj u r).2)⟩
  have two : ∀ a b : ClassExpr,
      (∀ u, u.Le (addExpr a u) ∧ (addExpr a u).Covers (exprSig a)) →
      (∀ u, u.Le (addExpr b u) ∧ (addExpr b u).Covers (exprSig b)) → ∀ u : UsedProperties,
      u.Le (addExpr b (addExpr a u)) ∧
        (addExpr b (addExpr a u)).Covers ((exprSig a).union (exprSig b)) := fun a b iha ihb u =>
    ⟨(iha u).1.trans (ihb _).1, ((iha u).2.mono (ihb _).1).union (ihb _).2⟩
  have data : ∀ (p : IRI) (u : UsedProperties),
      u.Le (u.addData p) ∧ (u.addData p).Covers (Sig.empty.addData p) := fun p u =>
    ⟨(le_addData u p).1, (covers_empty _).addData (le_addData u p).2⟩
  have objOnly : ∀ (r : ObjectProperty) (u : UsedProperties),
      u.Le (u.addObj r) ∧ (u.addObj r).Covers (Sig.empty.addObj (objPropIRI r)) := fun r u =>
    ⟨(le_addObj u r).1, (covers_empty _).addObj (le_addObj u r).2⟩
  intro e
  induction e with
  | named c => exact fun u => ⟨Le.refl u, (covers_empty u).addCls c⟩
  | oneOf _ => exact fun u => ⟨Le.refl u, covers_empty u⟩
  | complement a ih => exact ih
  | intersection a b iha ihb => exact two a b iha ihb
  | union a b iha ihb => exact two a b iha ihb
  | objectSome r a ih => exact obj r a ih
  | objectAll r a ih => exact obj r a ih
  | objectMin _ r a ih => exact obj r a ih
  | objectMax _ r a ih => exact obj r a ih
  | objectExact _ r a ih => exact obj r a ih
  | objectValue r _ => exact objOnly r
  | objectSelf r => exact objOnly r
  | dataSome p _ => exact data p
  | dataAll p _ => exact data p
  | dataValue p _ => exact data p
  | dataMin _ p _ => exact data p
  | dataMax _ p _ => exact data p
  | dataExact _ p _ => exact data p

theorem foldl_spec {α : Type} (step : UsedProperties → α → UsedProperties) (add : Sig → α → Sig)
    (hstep : ∀ (u : UsedProperties) (x : α), u.Le (step u x))
    (hadd : ∀ (u : UsedProperties) (σ : Sig) (x : α), u.Covers σ → (step u x).Covers (add σ x)) :
    ∀ (xs : List α) (u : UsedProperties) (σ : Sig), u.Covers σ →
      u.Le (xs.foldl step u) ∧ (xs.foldl step u).Covers (xs.foldl add σ)
  | [], u, _, h => ⟨Le.refl u, h⟩
  | x :: xs, u, σ, h =>
    have ih := foldl_spec step add hstep hadd xs (step u x) (add σ x) (hadd u σ x h)
    ⟨(hstep u x).trans ih.1, ih.2⟩

theorem addAxiom_spec (u : UsedProperties) (a : Axiom) (ha : isPropertyAxiom a = false) :
    u.Le (u.addAxiom a) ∧ (u.addAxiom a).Covers (axiomSig a) := by
  have list : ∀ cs : List ClassExpr, u.Le (cs.foldl (fun u c => addExpr c u) u) ∧
      (cs.foldl (fun u c => addExpr c u) u).Covers (exprListSig cs) := fun cs =>
    foldl_spec _ (fun acc c => acc.union (exprSig c)) (fun u c => (addExpr_spec c u).1)
      (fun u σ c h => (h.mono (addExpr_spec c u).1).union (addExpr_spec c u).2) cs u _ (covers_empty u)
  cases a <;> simp only [isPropertyAxiom, Bool.true_eq_false] at ha
  case subClassOf a b =>
    exact ⟨(addExpr_spec a u).1.trans (addExpr_spec b _).1,
      ((addExpr_spec a u).2.mono (addExpr_spec b _).1).union (addExpr_spec b _).2⟩
  case equivalentClasses cs => exact list cs
  case disjointClasses cs => exact list cs
  case disjointUnion h cs => exact ⟨(list cs).1, (list cs).2.addCls h⟩
  case datatypeDefinition => exact ⟨Le.refl u, covers_empty u⟩
  case hasKey c rs ds =>
    have h₁ := addExpr_spec c u
    have h₂ := foldl_spec addObj (fun acc r => acc.addObj (objPropIRI r)) (fun u r => (le_addObj u r).1)
      (fun u σ r h => (h.mono (le_addObj u r).1).addObj (le_addObj u r).2) rs (addExpr c u) _ (covers_empty _)
    have h₃ := foldl_spec addData (fun acc p => acc.addData p) (fun u p => (le_addData u p).1)
      (fun u σ p h => (h.mono (le_addData u p).1).addData (le_addData u p).2) ds _ _
      (covers_empty (rs.foldl addObj (addExpr c u)))
    exact ⟨h₁.1.trans (h₂.1.trans h₃.1), ((h₁.2.mono h₂.1).union h₂.2 |>.mono h₃.1).union h₃.2⟩
  case sameIndividuals => exact ⟨Le.refl u, covers_empty u⟩
  case differentIndividuals => exact ⟨Le.refl u, covers_empty u⟩
  case classAssertion c _ => exact addExpr_spec c u
  case objectAssertion r _ _ => exact ⟨(le_addObj u r).1, (covers_empty _).addObj (le_addObj u r).2⟩
  case negativeObjectAssertion r _ _ => exact ⟨(le_addObj u r).1, (covers_empty _).addObj (le_addObj u r).2⟩
  case dataAssertion p _ _ => exact ⟨(le_addData u p).1, (covers_empty _).addData (le_addData u p).2⟩
  case negativeDataAssertion p _ _ => exact ⟨(le_addData u p).1, (covers_empty _).addData (le_addData u p).2⟩

theorem foldl_addAxiom_covers : ∀ (o : Ontology) (u : UsedProperties),
    (∀ a ∈ o, isPropertyAxiom a = false) →
    u.Le (o.foldl addAxiom u) ∧ ∀ a ∈ o, (o.foldl addAxiom u).Covers (axiomSig a)
  | [], u, _ => ⟨Le.refl u, fun _ h => by cases h⟩
  | a :: o, u, h => by
    have ha := addAxiom_spec u a (h a List.mem_cons_self)
    have ih := foldl_addAxiom_covers o (u.addAxiom a) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨ha.1.trans ih.1, List.forall_mem_cons.mpr ⟨ha.2.mono ih.1, ih.2⟩⟩

end UsedProperties

theorem mem_keepInOrder {x : Axiom} : ∀ (o kept acc : Ontology),
    x ∈ keepInOrder o kept acc ↔ x ∈ acc ∨ x ∈ o.filter (!isPropertyAxiom ·) ++ kept
  | [], kept, acc => by simp [keepInOrder, List.reverseAux_eq]
  | a :: o, kept, acc => by
    unfold keepInOrder
    split
    · rename_i ha
      split
      · rename_i k kept'
        split
        · rename_i hk
          subst hk
          rw [mem_keepInOrder o kept' (a :: acc)]
          simp only [List.filter_cons, ha, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_cons,
            List.mem_append]
          grind
        · rw [mem_keepInOrder o (k :: kept') acc]
          simp [ha]
      · rw [mem_keepInOrder o [] acc]
        simp [ha]
    · rename_i ha
      rw [mem_keepInOrder o kept (a :: acc)]
      simp only [List.filter_cons, ha, Bool.not_false, ite_true, List.mem_cons, List.mem_append]
      grind

/-- What is kept is a ⊥-local module, for any classes. -/
theorem dropUnusedPropertyAxioms_valid (o : Ontology) (classes : List IRI) :
    ∃ σ, ValidBotModule o { cls := classes } (dropUnusedPropertyAxioms o) σ := by
  unfold dropUnusedPropertyAxioms
  dsimp only
  split
  · refine ⟨⟨classes ++ o.flatMap fun a => (axiomSig a).cls, o.flatMap fun a => (axiomSig a).obj,
      o.flatMap fun a => (axiomSig a).data⟩, fun _ h => h, ⟨fun c h => ?_, nofun, nofun⟩, fun a ha => ?_,
      fun _ h h' => absurd h h'⟩
    · exact List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h))
    · refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
      · exact List.contains_iff_mem.mpr (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a, ha, List.contains_iff_mem.mp h⟩))
      · exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨a, ha, List.contains_iff_mem.mp h⟩)
      · exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨a, ha, List.contains_iff_mem.mp h⟩)
  · generalize hprops : o.filter isPropertyAxiom = props
    generalize hrest : o.filter (!isPropertyAxiom ·) = rest
    have hcov := (UsedProperties.foldl_addAxiom_covers rest {} (fun a ha => by
      rw [← hrest] at ha; simpa using (List.mem_filter.mp ha).2)).2
    generalize rest.foldl UsedProperties.addAxiom {} = used at hcov
    generalize hseed : (⟨props.flatMap fun a => (axiomSig a).cls, used.obj.toList, used.data.toList⟩ : Sig) = seed
    have hv := extractBotModuleFast_valid props seed
    generalize (extractBotModuleFast props seed).1 = M at hv
    generalize (extractBotModuleFast props seed).2 = τ at hv
    have hobj : ∀ r ∈ used.obj, τ.hasObj r = true := fun r hr =>
      hv.seedSub.2.1 r (by rw [← hseed]; exact List.contains_iff_mem.mpr (Std.HashSet.mem_toList.mpr hr))
    have hdata : ∀ p ∈ used.data, τ.hasData p = true := fun p hp =>
      hv.seedSub.2.2 p (by rw [← hseed]; exact List.contains_iff_mem.mpr (Std.HashSet.mem_toList.mpr hp))
    have hmem : ∀ {x : Axiom}, x ∈ keepInOrder o M [] ↔ x ∈ rest ++ M := fun {x} => by
      rw [mem_keepInOrder, hrest]; simp
    refine ⟨⟨classes ++ (rest.flatMap (fun a => (axiomSig a).cls) ++ τ.cls), τ.obj, τ.data⟩,
      fun a ha => ?_, ⟨fun c h => ?_, nofun, nofun⟩, fun a ha => ?_, fun a ha hn => ?_⟩
    · rcases List.mem_append.mp (hmem.mp ha) with ha | ha
      · rw [← hrest] at ha; exact (List.mem_filter.mp ha).1
      · have := hv.subset a ha
        rw [← hprops] at this; exact (List.mem_filter.mp this).1
    · exact List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h))
    · rcases List.mem_append.mp (hmem.mp ha) with ha | ha
      · refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
        · exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨a, ha, List.contains_iff_mem.mp h⟩)))
        · exact hobj x ((hcov a ha).1 x (List.contains_iff_mem.mp h))
        · exact hdata x ((hcov a ha).2 x (List.contains_iff_mem.mp h))
      · have hs := hv.modSig a ha
        exact ⟨fun x h => List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_append_right _
          (List.contains_iff_mem.mp (hs.1 x h)))), hs.2.1, hs.2.2⟩
    · replace hn := fun h => hn (hmem.mpr h)
      have hp : a ∈ props := by
        rw [← hprops]
        refine List.mem_filter.mpr ⟨ha, ?_⟩
        cases h : isPropertyAxiom a
        · exact absurd (List.mem_append_left _ (hrest ▸ List.mem_filter.mpr ⟨ha, by simp [h]⟩)) hn
        · rfl
      refine isBotLocalAxiom_of_shared (hv.localRest a hp fun h => hn (List.mem_append_right _ h))
        (fun c hc _ => ?_) (fun _ _ h => h) (fun _ _ h => h)
      exact hv.seedSub.1 c (by
        rw [← hseed]
        exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨a, hp, hc⟩))

theorem dropUnusedPropertyAxioms_sat_iff {d : DatatypeMap} (o : Ontology) :
    Satisfiable d (dropUnusedPropertyAxioms o) ↔ Satisfiable d o :=
  have ⟨_, hv⟩ := dropUnusedPropertyAxioms_valid o []
  hv.sat_iff.symm

theorem dropUnusedPropertyAxioms_entails_iff {d : DatatypeMap} (o : Ontology) (a b : IRI) :
    Entails d (dropUnusedPropertyAxioms o) [.subClassOf (.named a) (.named b)] ↔
      Entails d o [.subClassOf (.named a) (.named b)] := by
  obtain ⟨σ, hv⟩ := dropUnusedPropertyAxioms_valid o (axiomSig (.subClassOf (.named a) (.named b))).cls
  refine (hv.entails_iff fun q hq => ?_).symm
  rw [List.mem_singleton.mp hq]
  refine ⟨fun _ h => h, fun r h => ?_, fun p h => ?_⟩
  · have := (UsedProperties.covers_empty {}).addCls a |>.union ((UsedProperties.covers_empty {}).addCls b)
    exact absurd (this.1 r (List.contains_iff_mem.mp h)) Std.HashSet.not_mem_empty
  · have := (UsedProperties.covers_empty {}).addCls a |>.union ((UsedProperties.covers_empty {}).addCls b)
    exact absurd (this.2 p (List.contains_iff_mem.mp h)) Std.HashSet.not_mem_empty

end Sabrina.OWL2.ModuleExtraction
