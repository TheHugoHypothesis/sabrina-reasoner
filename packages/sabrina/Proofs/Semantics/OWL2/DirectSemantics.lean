import Sabrina.Semantics.OWL2.DirectSemantics

/-! Proofs about `Sabrina.Semantics.OWL2.DirectSemantics`. -/

namespace Sabrina.OWL2

variable {d : DatatypeMap}

theorem objectHolds_converse (i : Interpretation d) (r : ObjectProperty) (x y : i.Object) :
    objectHolds i r.converse x y ↔ objectHolds i r y x := by
  cases r <;> rfl

theorem literal_value_typed (i : Interpretation d) (l : Literal) (h : d.validLiteral l) :
    i.datatypes l.datatype (i.literalValue l) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨ht,hm⟩ := d.lexical_typed l v hv
  exact (i.datatypeAgreement _ ht _).mpr ⟨v,hm,(i.lexicalAgreement _ _ hv).symm⟩

/-- Legal literal spellings denote the same domain element exactly when their
    decoded values are identical in the datatype map. -/
theorem literal_value_eq_iff (i : Interpretation d) {l r : Literal} {v w : d.Value}
    (hl : d.lexicalValue l = some v) (hr : d.lexicalValue r = some w) :
    i.literalValue l = i.literalValue r ↔ v = w := by
  rw [i.lexicalAgreement l v hl, i.lexicalAgreement r w hr]
  exact ⟨i.embedValue_injective, congrArg i.embedValue⟩

theorem facet_value_typed (i : Interpretation d) {t : IRI} {f : Facet} {x : i.Data}
    (hf : d.validFacet t f) (hx : facetHolds i t f x) : i.datatypes t x := by
  obtain ⟨ht,b,hb,ha⟩ := hf
  obtain ⟨b',v,hb',hv,hx⟩ := hx
  rw [hb] at hb'
  have he := Option.some.inj hb'
  subst b'
  exact (i.datatypeAgreement _ ht _).mpr ⟨v,d.facet_typed _ _ _ _ ha hv,hx⟩

theorem atMostOne_iff {α : Type} (p : α → Prop) :
    (¬ AtLeast 2 p) ↔ ∀ x y, p x → p y → x = y := by
  classical
  constructor
  · intro h x y hx hy
    apply Classical.byContradiction
    intro he
    apply h
    refine ⟨[x,y],rfl,by simp [he],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact (List.mem_singleton.mp hz).symm ▸ hy
  · rintro h ⟨xs,hl,hn,hp⟩
    cases xs with
    | nil => simp at hl
    | cons x tail =>
      cases tail with
      | nil => simp at hl
      | cons y rest =>
        have hx := hp x (List.mem_cons_self ..)
        have hy := hp y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have he := h x y hx hy
        exact (List.nodup_cons.mp hn).1 (he.symm ▸ List.mem_cons_self ..)

theorem classHolds_intersect (i : Interpretation d) (x : i.Object) (cs : List ClassExpr) :
    classHolds i x (ClassExpr.intersect cs) ↔ ∀ c ∈ cs, classHolds i x c := by
  induction cs with
  | nil => simp [ClassExpr.intersect,classHolds,i.thingExt]
  | cons a tail ih =>
    change classHolds i x a ∧ classHolds i x (ClassExpr.intersect tail) ↔ _
    simp [ih]

theorem classHolds_unite (i : Interpretation d) (x : i.Object) (cs : List ClassExpr) :
    classHolds i x (ClassExpr.unite cs) ↔ ∃ c ∈ cs, classHolds i x c := by
  induction cs with
  | nil => simp [ClassExpr.unite,classHolds,i.nothingExt]
  | cons a tail ih =>
    change classHolds i x a ∨ classHolds i x (ClassExpr.unite tail) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨c,hc,h⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨c,Or.inr hc,h⟩
    · rintro ⟨c,(rfl | hc),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,hc,h⟩

theorem dataHolds_intersect (i : Interpretation d) (x : i.Data) (rs : List DataRange) :
    dataHolds i x (DataRange.intersect rs) ↔ ∀ r ∈ rs, dataHolds i x r := by
  induction rs with
  | nil => simp [DataRange.intersect,dataHolds,i.literalDatatypeExt]
  | cons a tail ih =>
    change dataHolds i x a ∧ dataHolds i x (DataRange.intersect tail) ↔ _
    simp [ih]

theorem dataHolds_unite (i : Interpretation d) (x : i.Data) (rs : List DataRange) :
    dataHolds i x (DataRange.unite rs) ↔ ∃ r ∈ rs, dataHolds i x r := by
  induction rs with
  | nil => simp [DataRange.unite,dataHolds,i.literalDatatypeExt]
  | cons a tail ih =>
    change dataHolds i x a ∨ dataHolds i x (DataRange.unite tail) ↔ _
    rw [ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨c,hc,h⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨c,Or.inr hc,h⟩
    · rintro ⟨c,(rfl | hc),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,hc,h⟩

theorem satisfies_models {i : Interpretation d} {o : Ontology} (h : satisfies i o) :
    models i o := by
  let assign := fun doc key => i.individuals (.anonymous doc key)
  have he : i.withAnonymous assign = i := by
    cases i
    simp only [assign, Interpretation.withAnonymous, Interpretation.mk.injEq, heq_eq_eq, true_and,
      and_true]
    funext a
    cases a <;> rfl
  exact ⟨assign,he.symm ▸ h⟩

/-- A functional data property cannot relate one subject to distinct decoded
    values. This applies to every model, including after anonymous reassignment. -/
theorem functional_data_conflict {o : Ontology} {r : IRI} {a : Individual}
    {l m : Literal} {v w : d.Value}
    (hfun : .functionalDataProperty r ∈ o)
    (hl : .dataAssertion r a l ∈ o) (hm : .dataAssertion r a m ∈ o)
    (hv : d.lexicalValue l = some v) (hw : d.lexicalValue m = some w) (hne : v ≠ w) :
    ¬ Satisfiable d o := by
  rintro ⟨i,assign,hs⟩
  let j := i.withAnonymous assign
  change satisfies j o at hs
  have h := hs _ hfun (j.individuals a) (j.literalValue l) (j.literalValue m)
    (hs _ hl) (hs _ hm)
  exact hne ((literal_value_eq_iff j hv hw).mp h)

end Sabrina.OWL2
