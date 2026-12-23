import Sabrina.Frontend.Preprocess.Interned
import Proofs.Semantics.SROIQD.Semantics

/-! Proofs about `Sabrina.Frontend.Preprocess.Interned`. -/

namespace Sabrina.OWL2.Interned

open Sabrina.OWL2.SROIQD

attribute [local instance] instHashableConcept

namespace Table

theorem lookupRole_spec {t : Table} {r : Sabrina.ALC.OrientedRole} {j : Nat}
    (h : t.lookupRole r = some j) : t.roles[j]? = some r := by
  unfold lookupRole at h
  split at h
  · split at h
    · rename_i hc; cases h; exact beq_iff_eq.mp hc
    · cases h
  · cases h

attribute [local irreducible] internRole

end Table

namespace CoreTBox

attribute [local irreducible] addTBox addRules addChains addNamedRoles addConceptPairs
  addObjAssertions addInverses addConcepts

variable {p : Problem}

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
