import Sabrina.Semantics.OWL2.DirectSemantics

/-! # Entailment of a conclusion ontology, one group of axioms at a time

    W3C positive and negative entailment tests ask whether a premise ontology entails a whole
    conclusion ontology (OWL 2 Direct Semantics §2.5: `Entails d o q`). The anonymous
    individuals of the conclusion are existential over the whole conclusion, so its axioms
    cannot be checked one by one when they share one. They can be checked one *group* at a
    time when no two groups share an anonymous individual:

    - `entails_iff_groups`: if `splitChecked q gs` (the groups `gs` hold exactly the axioms
      of `q`, and no two groups share an anonymous individual, compared by document and
      key), then `Entails d o q ↔ ∀ g ∈ gs, Entails d o g`.
    - `not_entails_of_group`: one group that is not entailed refutes the whole conclusion.
    - `not_satisfiable_of_group`: a group inconsistent with `o` makes the whole conclusion
      inconsistent with `o`.

    The grouping is computed by untrusted code (`groupByAnonymous`) and accepted only through
    the checker `splitChecked`. -/

namespace Sabrina.OWL2.ConclusionEntailment

open Sabrina.OWL2

/-! ### 1. Anonymous individuals by document and key -/

def indAnonKeys : Individual → List (String × String)
  | .named _ => []
  | .anonymous d k => [(d, k)]

def classAnonKeys : ClassExpr → List (String × String)
  | .named _ => []
  | .complement c => classAnonKeys c
  | .intersection a b | .union a b => classAnonKeys a ++ classAnonKeys b
  | .oneOf inds => inds.flatMap indAnonKeys
  | .objectSome _ c | .objectAll _ c | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c =>
    classAnonKeys c
  | .objectValue _ a => indAnonKeys a
  | .objectSelf _ => []
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => []

def axiomAnonKeys : Axiom → List (String × String)
  | .subClassOf a b => classAnonKeys a ++ classAnonKeys b
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs.flatMap classAnonKeys
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c => classAnonKeys c
  | .hasKey c _ _ => classAnonKeys c
  | .sameIndividuals inds | .differentIndividuals inds => inds.flatMap indAnonKeys
  | .classAssertion c a => classAnonKeys c ++ indAnonKeys a
  | .objectAssertion _ a b | .negativeObjectAssertion _ a b => indAnonKeys a ++ indAnonKeys b
  | .dataAssertion _ a _ | .negativeDataAssertion _ a _ => indAnonKeys a
  | _ => []

def ontAnonKeys (o : Ontology) : List (String × String) :=
  o.flatMap axiomAnonKeys

/-! ### 2. Satisfaction depends only on the anonymous individuals that occur -/

section Agree

variable {dm : DatatypeMap} (i : Interpretation dm)

private theorem dataHolds_withAnonymous_eq (a1 a2 : String → String → i.Object) (y : i.Data)
    (d : DataRange) :
    dataHolds (i.withAnonymous a1) y d ↔ dataHolds (i.withAnonymous a2) y d := by
  induction d with
  | datatype _ | oneOf _ | restriction _ _ => exact Iff.rfl
  | complement _ ih => exact not_congr ih
  | intersection _ _ ia ib => exact and_congr ia ib
  | union _ _ ia ib => exact or_congr ia ib

private theorem ind_agree {a1 a2 : String → String → i.Object} {ind : Individual}
    (hag : ∀ p ∈ indAnonKeys ind, a1 p.1 p.2 = a2 p.1 p.2) :
    (i.withAnonymous a1).individuals ind = (i.withAnonymous a2).individuals ind := by
  cases ind with
  | named _ => rfl
  | anonymous d k => exact hag (d, k) (List.mem_cons_self ..)

private theorem class_agree {a1 a2 : String → String → i.Object} (x : i.Object) {c : ClassExpr}
    (hag : ∀ p ∈ classAnonKeys c, a1 p.1 p.2 = a2 p.1 p.2) :
    classHolds (i.withAnonymous a1) x c ↔ classHolds (i.withAnonymous a2) x c := by
  induction c generalizing x with
  | named _ | objectSelf _ | dataValue _ _ => exact Iff.rfl
  | complement c ih => exact not_congr (ih x hag)
  | intersection a b iha ihb =>
    exact and_congr
      (iha x (fun p hp => hag p (List.mem_append_left _ hp)))
      (ihb x (fun p hp => hag p (List.mem_append_right _ hp)))
  | union a b iha ihb =>
    exact or_congr
      (iha x (fun p hp => hag p (List.mem_append_left _ hp)))
      (ihb x (fun p hp => hag p (List.mem_append_right _ hp)))
  | oneOf inds =>
    simp only [classHolds]
    constructor
    · rintro ⟨ind, hind, heq⟩
      exact ⟨ind, hind, by
        rw [← ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨ind, hind, hp⟩))]; exact heq⟩
    · rintro ⟨ind, hind, heq⟩
      exact ⟨ind, hind, by
        rw [ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨ind, hind, hp⟩))]; exact heq⟩
  | objectSome r c ih =>
    exact exists_congr fun y => and_congr Iff.rfl (ih y hag)
  | objectAll r c ih =>
    exact forall_congr' fun y => imp_congr Iff.rfl (ih y hag)
  | objectValue r a =>
    simp only [classHolds]
    rw [ind_agree i hag]
    cases r <;> exact Iff.rfl
  | objectMin n r c ih =>
    simp only [classHolds, AtLeast]
    exact exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (ih y hag))))
  | objectMax n r c ih =>
    simp only [classHolds, AtLeast]
    exact not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (ih y hag)))))
  | objectExact n r c ih =>
    simp only [classHolds, Exactly, AtLeast]
    exact and_congr
      (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (ih y hag)))))
      (not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (ih y hag))))))
  | dataSome dp d =>
    exact exists_congr fun y => and_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d)
  | dataAll dp d =>
    exact forall_congr' fun y => imp_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d)
  | dataMin n dp d =>
    simp only [classHolds, AtLeast]
    exact exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d))))
  | dataMax n dp d =>
    simp only [classHolds, AtLeast]
    exact not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d)))))
  | dataExact n dp d =>
    simp only [classHolds, Exactly, AtLeast]
    exact and_congr
      (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d)))))
      (not_congr (exists_congr fun xs => and_congr Iff.rfl (and_congr Iff.rfl
        (forall_congr' fun y => imp_congr Iff.rfl (and_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d))))))

private theorem pairwise_iff {α : Type} {P Q : α → α → Prop} :
    ∀ {xs : List α}, (∀ a ∈ xs, ∀ b ∈ xs, P a b ↔ Q a b) → (xs.Pairwise P ↔ xs.Pairwise Q)
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.pairwise_cons]
    refine and_congr ?_ (pairwise_iff (fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))
    exact ⟨fun hx y hy => (h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)).mp (hx y hy),
           fun hx y hy => (h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)).mpr (hx y hy)⟩

/-- An axiom holds under two assignments of anonymous individuals that agree on every
    anonymous individual (document and key) the axiom mentions. -/
theorem axiomHolds_agree {a1 a2 : String → String → i.Object} {ax : Axiom}
    (hag : ∀ p ∈ axiomAnonKeys ax, a1 p.1 p.2 = a2 p.1 p.2) :
    axiomHolds (i.withAnonymous a1) ax ↔ axiomHolds (i.withAnonymous a2) ax := by
  cases ax with
  | subClassOf a b =>
    exact forall_congr' fun x => imp_congr
      (class_agree i x (fun p hp => hag p (List.mem_append_left _ hp)))
      (class_agree i x (fun p hp => hag p (List.mem_append_right _ hp)))
  | equivalentClasses cs =>
    simp only [axiomHolds]
    constructor
    · intro h a ha b hb x
      exact (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩))).symm.trans
        ((h a ha b hb x).trans (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))))
    · intro h a ha b hb x
      exact (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩))).trans
        ((h a ha b hb x).trans (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))).symm)
  | disjointClasses cs =>
    exact pairwise_iff fun a ha b hb => forall_congr' fun x => not_congr (and_congr
      (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩)))
      (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))))
  | disjointUnion h cs =>
    refine and_congr (forall_congr' fun x => iff_congr Iff.rfl ?_) ?_
    · constructor
      · rintro ⟨c, hc, hx⟩
        exact ⟨c, hc, (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨c, hc, hp⟩))).mp hx⟩
      · rintro ⟨c, hc, hx⟩
        exact ⟨c, hc, (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨c, hc, hp⟩))).mpr hx⟩
    · exact pairwise_iff fun a ha b hb => forall_congr' fun x => not_congr (and_congr
        (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩)))
        (class_agree i x (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))))
  | objectPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (by cases r <;> exact Iff.rfl) (class_agree i x hag)
  | objectPropertyRange r c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (by cases r <;> exact Iff.rfl) (class_agree i y hag)
  | dataPropertyDomain dp c =>
    exact forall_congr' fun x => forall_congr' fun y => imp_congr Iff.rfl (class_agree i x hag)
  | dataPropertyRange dp d =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d)
  | datatypeDefinition dt d =>
    exact forall_congr' fun y => iff_congr Iff.rfl (dataHolds_withAnonymous_eq i a1 a2 y d)
  | hasKey c os ds =>
    have hobj : ∀ r x z, objectHolds (i.withAnonymous a1) r x z ↔ objectHolds (i.withAnonymous a2) r x z := by
      intro r x z; cases r <;> exact Iff.rfl
    simp only [axiomHolds, Interpretation.withAnonymous]
    refine forall_congr' fun x => forall_congr' fun y =>
      imp_congr (class_agree i x hag)
        (imp_congr (class_agree i y hag)
          (imp_congr Iff.rfl (imp_congr Iff.rfl
            (imp_congr (forall_congr' fun r => imp_congr Iff.rfl (exists_congr fun z =>
              and_congr Iff.rfl (and_congr (hobj r x z) (hobj r y z)))) Iff.rfl))))
  | sameIndividuals inds =>
    simp only [axiomHolds]
    constructor
    · intro h a ha b hb
      rw [← ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩)),
          ← ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))]
      exact h a ha b hb
    · intro h a ha b hb
      rw [ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩)),
          ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))]
      exact h a ha b hb
  | differentIndividuals inds =>
    exact pairwise_iff fun a ha b hb => by
      rw [ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨a, ha, hp⟩)),
          ind_agree i (fun p hp => hag p (List.mem_flatMap.mpr ⟨b, hb, hp⟩))]
      exact Iff.rfl
  | classAssertion c a =>
    simp only [axiomHolds]
    rw [ind_agree i (fun p hp => hag p (List.mem_append_right _ hp))]
    exact class_agree i _ (fun p hp => hag p (List.mem_append_left _ hp))
  | objectAssertion r a b =>
    simp only [axiomHolds]
    rw [ind_agree i (fun p hp => hag p (List.mem_append_left _ hp)),
        ind_agree i (fun p hp => hag p (List.mem_append_right _ hp))]
    cases r <;> exact Iff.rfl
  | negativeObjectAssertion r a b =>
    simp only [axiomHolds]
    rw [ind_agree i (fun p hp => hag p (List.mem_append_left _ hp)),
        ind_agree i (fun p hp => hag p (List.mem_append_right _ hp))]
    cases r <;> exact Iff.rfl
  | dataAssertion dp a l =>
    simp only [axiomHolds]
    rw [ind_agree i hag]
    exact Iff.rfl
  | negativeDataAssertion dp a l =>
    simp only [axiomHolds]
    rw [ind_agree i hag]
    exact Iff.rfl
  | subObjectProperty r s | inverseObjectProperties r s => cases r <;> cases s <;> exact Iff.rfl
  | subObjectPropertyChain rs s =>
    have hpath : ∀ (rs : List ObjectProperty) (x y : i.Object),
        rolePath (i.withAnonymous a1) rs x y ↔ rolePath (i.withAnonymous a2) rs x y := by
      intro rs
      induction rs with
      | nil => intro x y; exact Iff.rfl
      | cons r rs ih =>
        intro x y
        constructor
        · rintro ⟨z, hz1, hz2⟩
          exact ⟨z, (by cases r <;> exact hz1), (ih z y).mp hz2⟩
        · rintro ⟨z, hz1, hz2⟩
          exact ⟨z, (by cases r <;> exact hz1), (ih z y).mpr hz2⟩
    exact forall_congr' fun x : i.Object => forall_congr' fun y : i.Object =>
      imp_congr (hpath rs x y) (by cases s <;> exact Iff.rfl)
  | equivalentObjectProperties rs =>
    exact forall_congr' fun r => imp_congr Iff.rfl (forall_congr' fun s => imp_congr Iff.rfl
      (forall_congr' fun x => forall_congr' fun y =>
        iff_congr (by cases r <;> exact Iff.rfl) (by cases s <;> exact Iff.rfl)))
  | disjointObjectProperties rs =>
    exact pairwise_iff fun r _ s _ => forall_congr' fun x => forall_congr' fun y =>
      not_congr (and_congr (by cases r <;> exact Iff.rfl) (by cases s <;> exact Iff.rfl))
  | functionalObjectProperty r | inverseFunctionalObjectProperty r
  | reflexiveObjectProperty r | irreflexiveObjectProperty r
  | symmetricObjectProperty r | asymmetricObjectProperty r | transitiveObjectProperty r =>
    cases r <;> exact Iff.rfl
  | subDataProperty _ _ | equivalentDataProperties _ | disjointDataProperties _
  | functionalDataProperty _ =>
    exact Iff.rfl

end Agree

/-! ### 3. Splitting a conclusion into groups -/

section Split

variable {dm : DatatypeMap}

/-- Two parts that share no anonymous individual are modelled together exactly when each is. -/
theorem models_append_iff (i : Interpretation dm) (q1 q2 : Ontology)
    (hdis : ∀ p ∈ ontAnonKeys q1, p ∉ ontAnonKeys q2) :
    models i (q1 ++ q2) ↔ models i q1 ∧ models i q2 := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, fun ax hax => ha ax (List.mem_append_left _ hax)⟩,
           ⟨a, fun ax hax => ha ax (List.mem_append_right _ hax)⟩⟩
  · rintro ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩
    classical
    let a : String → String → i.Object := fun d k =>
      if (d, k) ∈ ontAnonKeys q1 then a1 d k else a2 d k
    refine ⟨a, fun ax hax => ?_⟩
    rcases List.mem_append.mp hax with hq1 | hq2
    · refine (axiomHolds_agree i (fun p hp => ?_)).mpr (h1 ax hq1)
      have hin : (p.1, p.2) ∈ ontAnonKeys q1 := List.mem_flatMap.mpr ⟨ax, hq1, hp⟩
      simp [a, hin]
    · refine (axiomHolds_agree i (fun p hp => ?_)).mpr (h2 ax hq2)
      have hout : (p.1, p.2) ∉ ontAnonKeys q1 := fun hin =>
        hdis _ hin (List.mem_flatMap.mpr ⟨ax, hq2, hp⟩)
      simp [a, hout]

theorem entails_append_iff (o q1 q2 : Ontology)
    (hdis : ∀ p ∈ ontAnonKeys q1, p ∉ ontAnonKeys q2) :
    Entails dm o (q1 ++ q2) ↔ Entails dm o q1 ∧ Entails dm o q2 := by
  constructor
  · intro h
    exact ⟨fun i hi => ((models_append_iff i q1 q2 hdis).mp (h i hi)).1,
           fun i hi => ((models_append_iff i q1 q2 hdis).mp (h i hi)).2⟩
  · rintro ⟨h1, h2⟩ i hi
    exact (models_append_iff i q1 q2 hdis).mpr ⟨h1 i hi, h2 i hi⟩

/-- Models depend on the axioms of an ontology, not on their order or repetition. -/
theorem models_congr (i : Interpretation dm) {q q' : Ontology} (h : ∀ ax, ax ∈ q ↔ ax ∈ q') :
    models i q ↔ models i q' := by
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, fun ax hax => ha ax ((h ax).mpr hax)⟩
  · rintro ⟨a, ha⟩; exact ⟨a, fun ax hax => ha ax ((h ax).mp hax)⟩

/-- Every group is anonymous-disjoint from all the groups after it. -/
def groupsKeyDisjoint : List Ontology → Bool
  | [] => true
  | g :: rest =>
    (ontAnonKeys g).all (fun p => !(ontAnonKeys rest.flatten).contains p) && groupsKeyDisjoint rest

/-- Checker for a split of conclusion `q` into groups `gs`. -/
def splitChecked (q : Ontology) (gs : List Ontology) : Bool :=
  q.all (fun ax => gs.flatten.contains ax) && gs.flatten.all (fun ax => q.contains ax) &&
    groupsKeyDisjoint gs

theorem entails_flatten_iff (o : Ontology) :
    ∀ (gs : List Ontology), groupsKeyDisjoint gs = true →
      (Entails dm o gs.flatten ↔ ∀ g ∈ gs, Entails dm o g)
  | [], _ => by
    simp only [List.flatten_nil, List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    intro i _
    obtain ⟨x⟩ := i.objectNonempty
    exact ⟨fun _ _ => x, fun _ h => (List.not_mem_nil h).elim⟩
  | g :: rest, h => by
    simp only [groupsKeyDisjoint, Bool.and_eq_true, List.all_eq_true] at h
    have hdis : ∀ p ∈ ontAnonKeys g, p ∉ ontAnonKeys rest.flatten := by
      intro p hp hmem
      have := h.1 p hp
      simp [hmem] at this
    rw [List.flatten_cons, entails_append_iff o g rest.flatten hdis,
      entails_flatten_iff o rest h.2]
    simp

/-- **Conclusion split.** If `splitChecked q gs`, the conclusion `q` is entailed exactly when
    every group is. -/
theorem entails_iff_groups (o q : Ontology) (gs : List Ontology)
    (h : splitChecked q gs = true) :
    Entails dm o q ↔ ∀ g ∈ gs, Entails dm o g := by
  simp only [splitChecked, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  have hmem : ∀ ax, ax ∈ q ↔ ax ∈ gs.flatten := fun ax => ⟨h.1.1 ax, h.1.2 ax⟩
  have hq : Entails dm o q ↔ Entails dm o gs.flatten :=
    ⟨fun e i hi => (models_congr i hmem).mp (e i hi),
     fun e i hi => (models_congr i hmem).mpr (e i hi)⟩
  rw [hq]
  exact entails_flatten_iff o gs h.2

/-- A part of the conclusion that is not entailed refutes the entailment of the whole. -/
theorem not_entails_of_subset {o q g : Ontology} (hsub : ∀ ax ∈ g, ax ∈ q)
    (hg : ¬ Entails dm o g) : ¬ Entails dm o q := by
  intro hq
  apply hg
  intro i hi
  obtain ⟨a, ha⟩ := hq i hi
  exact ⟨a, fun ax hax => ha ax (hsub ax hax)⟩

/-- A part of the conclusion inconsistent with `o` makes the whole conclusion inconsistent
    with `o`. -/
theorem not_satisfiable_of_subset {o q g : Ontology} (hsub : ∀ ax ∈ g, ax ∈ q)
    (hg : ¬ Satisfiable dm (g ++ o)) : ¬ Satisfiable dm (q ++ o) := by
  rintro ⟨i, a, ha⟩
  apply hg
  refine ⟨i, a, fun ax hax => ?_⟩
  rcases List.mem_append.mp hax with hg' | ho
  · exact ha ax (List.mem_append_left _ (hsub ax hg'))
  · exact ha ax (List.mem_append_right _ ho)

end Split

/-! ### 4. Untrusted grouping

    Axioms that share an anonymous individual go to the same group; an axiom without one is a
    group of its own. The result is accepted only through `splitChecked`. -/

def groupByAnonymous (q : Ontology) : List Ontology := Id.run do
  let mut groups : Array (List Axiom × List (String × String)) := #[]
  for ax in q do
    let ks := axiomAnonKeys ax
    if ks.isEmpty then
      groups := groups.push ([ax], [])
    else
      let (hit, miss) := groups.toList.partition fun (_, gks) => ks.any gks.contains
      let axs := hit.flatMap Prod.fst ++ [ax]
      let keys := hit.flatMap Prod.snd ++ ks
      groups := (miss ++ [(axs, keys)]).toArray
  return groups.toList.map Prod.fst

/-! ### 5. Untrusted roll-up of a tree of anonymous individuals

    A group of class, object property and data property assertions whose anonymous
    individuals form a tree (no anonymous individual related to itself, no two edges between
    the same pair) is rolled up into one existential class assertion
    `ClassAssertion(C, _:root)`: `C` describes the root, and each neighbour of a node becomes
    an `ObjectSomeValuesFrom` (anonymous) or `ObjectHasValue` (named) conjunct. No theorem
    covers this step yet, so answers that use it are reported unverified. -/

private def anonKey? : Individual → Option (String × String)
  | .anonymous d k => some (d, k)
  | .named _ => none

/-- Roll a group up into one class assertion, or `none` if the group is not a tree of
    assertions about anonymous individuals. -/
def rollUpGroup? (g : Ontology) : Option Axiom := do
  let nodes := (ontAnonKeys g).eraseDups
  let root ← nodes.head?
  -- Every axiom must be an assertion whose class (if any) mentions no anonymous individual.
  for ax in g do
    match ax with
    | .classAssertion c _ => if !(classAnonKeys c).isEmpty then none
    | .objectAssertion _ _ _ | .dataAssertion _ _ _ => pure ()
    | _ => none
  let anonEdges := g.filterMap fun
    | .objectAssertion r a b => match anonKey? a, anonKey? b with
      | some x, some y => some (x, r, y)
      | _, _ => none
    | _ => none
  -- A tree: no loops, no parallel edges, and one edge fewer than nodes (the group is
  -- connected through shared anonymous individuals by construction).
  if anonEdges.any (fun (x, _, y) => x == y) then none
  let parallel := anonEdges.zipIdx.any fun ((x, _, y), n) =>
    (anonEdges.drop (n + 1)).any fun (x', _, y') => (x == x' && y == y') || (x == y' && y == x')
  if parallel then none
  if anonEdges.length + 1 != nodes.length then none
  let rec build (fuel : Nat) (x : String × String) (parent : Option (String × String)) :
      Option ClassExpr := do
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let mut parts : List ClassExpr := []
      for ax in g do
        match ax with
        | .classAssertion c a => if anonKey? a == some x then parts := parts ++ [c]
        | .dataAssertion p a l => if anonKey? a == some x then parts := parts ++ [.dataValue p l]
        | .objectAssertion r a b =>
          match anonKey? a, anonKey? b with
          | some s, some t =>
            if s == x && some t != parent then parts := parts ++ [.objectSome r (← build fuel t (some x))]
            else if t == x && some s != parent then
              parts := parts ++ [.objectSome r.converse (← build fuel s (some x))]
          | some s, none => if s == x then parts := parts ++ [.objectValue r b]
          | none, some t => if t == x then parts := parts ++ [.objectValue r.converse a]
          | none, none => pure ()
        | _ => pure ()
      return match parts with
        | [] => .named thing
        | [c] => c
        | c :: cs => cs.foldl .intersection c
  let c ← build (nodes.length + 1) root none
  return .classAssertion c (.anonymous "rollup" "root")

end Sabrina.OWL2.ConclusionEntailment
