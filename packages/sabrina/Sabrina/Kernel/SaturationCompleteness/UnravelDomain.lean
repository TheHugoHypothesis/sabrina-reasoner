import Sabrina.Kernel.SaturationCompleteness.Spec
import Proofs.Frontend.Preprocess.Interned

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 3. Canonical nominal representatives and tree unravelling domain -/

private theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · refine ⟨n, hn, fun k hk => ?_⟩
      by_cases hkn : k < n
      · exact absurd ⟨k, hkn, hk⟩ hlt
      · omega

noncomputable def minNat {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_min_nat h)

theorem minNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (minNat h) :=
  (Classical.choose_spec (exists_min_nat h)).1

theorem minNat_le {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : P k) :
    minNat h ≤ k :=
  (Classical.choose_spec (exists_min_nat h)).2 k hk

theorem nomCanon_exists (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    ∃ r, ∃ j ∈ st.labels.getD v {}, j < c.table.concepts.size ∧
      (∃ a, c.concept j = .nom a true) ∧ st.nodeOf[j]? = some r ∧ ActiveNode st crit r := by
  obtain ⟨j, hj, hjlt, a, hca⟩ := hnom
  have hnd : c.table.nodes.getD j .top = .atom (.nom a true) := by
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hcj : c.table.concepts[j] = .nom a true := by
      simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
    rw [hcj] at hok
    cases hn : c.table.nodes[j] <;> simp [hn] at hok
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
    all_goals
      obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
  obtain ⟨r, hno, hrAct, _⟩ := hcl.nomCoo v hv j hj a hnd
  exact ⟨r, j, hj, hjlt, ⟨a, hca⟩, hno, hrAct⟩

/-- Canonical representative node for an active nominal node `v`: the least active
    representative `r` of a positive nominal held at `v`. -/
noncomputable def nomCanon (c : CoreTBox p) (st : State) (crit : Array Bool) (v : Nat)
    (hcl : SatClosed c st crit) (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) : Nat :=
  minNat (nomCanon_exists c hcl hv hnom)

theorem nomCanon_spec (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    let r := nomCanon c st crit v hcl hv hnom
    ActiveNode st crit r ∧
    hasPosNom c st r ∧
    (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}) := by
  dsimp only [nomCanon]
  have hspec := minNat_spec (nomCanon_exists c hcl hv hnom)
  obtain ⟨j, hj, hjlt, ⟨a, hca⟩, hno, hrAct⟩ := hspec
  have hnd : c.table.nodes.getD j .top = .atom (.nom a true) := by
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hcj : c.table.concepts[j] = .nom a true := by
      simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
    rw [hcj] at hok
    cases hn : c.table.nodes[j] <;> simp [hn] at hok
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
    all_goals
      obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
  obtain ⟨r', hno', _, hlabEq⟩ := hcl.nomCoo v hv j hj a hnd
  have heq : minNat (nomCanon_exists c hcl hv hnom) = r' :=
    Option.some.inj (hno.symm.trans hno')
  rw [heq] at hrAct ⊢
  refine ⟨hrAct, ⟨j, (hlabEq j).mp hj, hjlt, a, hca⟩, hlabEq⟩

theorem nomCanon_eq_of_labels_iff (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v w : Nat}
    (hv : ActiveNode st crit v) (hw : ActiveNode st crit w)
    (hnomV : hasPosNom c st v) (hnomW : hasPosNom c st w)
    (hiff : ∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD w {}) :
    nomCanon c st crit v hcl hv hnomV = nomCanon c st crit w hcl hw hnomW := by
  unfold nomCanon
  apply Nat.le_antisymm
  · apply minNat_le
    obtain ⟨j, hj, hjlt, ha, hno, hrAct⟩ := minNat_spec (nomCanon_exists c hcl hw hnomW)
    exact ⟨j, (hiff j).mpr hj, hjlt, ha, hno, hrAct⟩
  · apply minNat_le
    obtain ⟨j, hj, hjlt, ha, hno, hrAct⟩ := minNat_spec (nomCanon_exists c hcl hv hnomV)
    exact ⟨j, (hiff j).mp hj, hjlt, ha, hno, hrAct⟩

theorem nomCanon_idem (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat}
    (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    let r := nomCanon c st crit v hcl hv hnom
    let hsp := nomCanon_spec c hcl hv hnom
    nomCanon c st crit r hcl hsp.1 hsp.2.1 = r := by
  exact (nomCanon_eq_of_labels_iff c hcl hv (nomCanon_spec c hcl hv hnom).1 hnom
    (nomCanon_spec c hcl hv hnom).2.1 (nomCanon_spec c hcl hv hnom).2.2).symm

/-- Predicate characterizing candidate canonical representatives `(j, r)` inspected by `canonNomStep`. -/
def IsNomCand (c : CoreTBox p) (st : State) (crit : Array Bool) (j r : Nat) : Prop :=
  j < c.table.concepts.size ∧ (∃ a, c.concept j = .nom a true) ∧
  st.nodeOf[j]? = some r ∧ ActiveNode st crit r

/-- Raw tree-unravelling elements: a root (for non-nominal `v₀`), canonical nominal nodes,
    and fresh tree children indexed by `(group, copy, target)`. -/
inductive RawObj where
  | root : RawObj
  | nom (r : Nat) : RawObj
  | child (parent : RawObj) (group : Nat) (copy : Nat) (target : Nat) : RawObj
  deriving DecidableEq

/-- Projection from a raw object to its saturation graph node. -/
def rawProj (v₀ : Nat) : RawObj → Nat
  | .root => v₀
  | .nom r => r
  | .child _ _ _ w => w

/-- Validity predicate selecting the reachable non-critical, non-clashed tree objects. -/
inductive ValidObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) : RawObj → Prop
  | root : ActiveNode st crit v₀ → ¬ hasPosNom c st v₀ → ValidObj c st crit v₀ hcl .root
  | nom (r : Nat) (hr : ActiveNode st crit r) (hnom : hasPosNom c st r) :
      nomCanon c st crit r hcl hr hnom = r → ValidObj c st crit v₀ hcl (.nom r)
  | child {parent : RawObj} {g k w : Nat} :
      ValidObj c st crit v₀ hcl parent →
      ¬ hasPosNom c st w →
      (∃ e ∈ (st.out.getD (rawProj v₀ parent) #[]).toList,
        e.group = g ∧ e.target = w ∧ k < e.count) →
      ValidObj c st crit v₀ hcl (.child parent g k w)

abbrev UnravelObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) :=
  { x : RawObj // ValidObj c st crit v₀ hcl x }

def objProj {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (x : UnravelObj c st crit v₀ hcl) : Nat :=
  rawProj v₀ x.val

theorem ValidObj.active {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : RawObj} (hx : ValidObj c st crit v₀ hcl x) :
    ActiveNode st crit (rawProj v₀ x) := by
  induction hx with
  | root hact _ => exact hact
  | nom _ hr _ _ => exact hr
  | child _ _ hedge ih =>
    obtain ⟨e, he, _, rfl, _⟩ := hedge
    exact hcl.activeOut _ ih e he

/-- Canonical root element corresponding to `v₀` in `UnravelObj`. -/
noncomputable def rootObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) : UnravelObj c st crit v₀ hcl := by
  classical
  by_cases hnom : hasPosNom c st v₀
  · exact ⟨.nom (nomCanon c st crit v₀ hcl hv₀ hnom),
      .nom _ (nomCanon_spec c hcl hv₀ hnom).1 (nomCanon_spec c hcl hv₀ hnom).2.1
        (nomCanon_idem c hcl hv₀ hnom)⟩
  · exact ⟨.root, .root hv₀ hnom⟩

/-- Raw (pre-RBox/chain closure) object-property edges in the tree unravelling. -/
def rawRel (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (r : Sabrina.ALC.OrientedRole)
    (x y : UnravelObj c st crit v₀ hcl) : Prop :=
  -- 1. Self-loop
  (x = y ∧ ∃ ρ ∈ st.loops.getD (objProj x) {}, c.role ρ = r) ∨
  -- 2. Forward tree edge
  (∃ g k w, y.val = .child x.val g k w ∧
    ∃ e ∈ (st.out.getD (objProj x) #[]).toList, e.group = g ∧ k < e.count ∧ c.role e.role = r) ∨
  -- 3. Backward tree edge
  (∃ g k u, x.val = .child y.val g k u ∧
    ∃ e ∈ (st.out.getD (objProj y) #[]).toList, e.group = g ∧ k < e.count ∧ c.role e.role = flipRole r) ∨
  -- 4. Forward nominal edge
  (∃ rnom, y.val = .nom rnom ∧
    ∃ e, ∃ (he : e ∈ (st.out.getD (objProj x) #[]).toList),
      (∃ (hnom : hasPosNom c st e.target),
        nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnom = rnom) ∧
      c.role e.role = r) ∨
  -- 5. Backward nominal edge
  (∃ rnom, x.val = .nom rnom ∧
    ∃ e, ∃ (he : e ∈ (st.out.getD (objProj y) #[]).toList),
      (∃ (hnom : hasPosNom c st e.target),
        nomCanon c st crit e.target hcl (hcl.activeOut _ y.2.active e he) hnom = rnom) ∧
      c.role e.role = flipRole r)

/-- Path of object-property edges for an arbitrary relation `R`. -/
def relPath {α : Type} (R : Sabrina.ALC.OrientedRole → α → α → Prop) :
    List Sabrina.ALC.OrientedRole → α → α → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, R r x z ∧ relPath R rs z y

/-- Step-indexed closure of `rawRel` under converse, `p.rules`, and `p.chains`. -/
def ClosedRelStep (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) :
    Nat → Sabrina.ALC.OrientedRole → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop
  | 0, r, x, y => rawRel c st crit v₀ hcl r x y
  | n + 1, r, x, y =>
      ClosedRelStep c st crit v₀ hcl n r x y ∨
      ClosedRelStep c st crit v₀ hcl n (flipRole r) y x ∨
      (∃ r₁, (r₁, r) ∈ p.rules ∧ ClosedRelStep c st crit v₀ hcl n r₁ x y) ∨
      (∃ ch ∈ p.chains, r = (ch.head, false) ∧
        relPath (ClosedRelStep c st crit v₀ hcl n) ch.body x y)

/-- Full object-property relation: least closure of `rawRel` under converse, `p.rules`, and `p.chains`. -/
def ClosedRel (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (r : Sabrina.ALC.OrientedRole)
    (x y : UnravelObj c st crit v₀ hcl) : Prop :=
  ∃ n, ClosedRelStep c st crit v₀ hcl n r x y

/-- Per-node solved data edges from `solveDataCSP`. -/
noncomputable def nodeDataSol (c : CoreTBox p) (st : State) (v : Nat) : List DataEdge :=
  let ds := nodeData c.table st v
  if ds.isEmpty then []
  else (solveDataCSP (mkSubjectsDataCSP p [(0, ds)] [])).getD []

/-- Interpretation of individuals in the unravelling: every individual with an active nominal node
    maps to its canonical nominal object; unmentioned individuals default to `rootObj`. -/
noncomputable def unravelInd (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) (a : Individual) :
    UnravelObj c st crit v₀ hcl := by
  classical
  exact if h : ∃ j r, c.table.lookup (.nom a true) = some j ∧ st.nodeOf[j]? = some r ∧ ActiveNode st crit r then
    let j := Classical.choose h
    let hr := Classical.choose_spec h
    let r := Classical.choose hr
    let hspec := Classical.choose_spec hr
    have hnomR : hasPosNom c st r := by
      have hjlt : j < c.table.concepts.size := Table.lt_of_getElem? (Table.lookup_spec hspec.1)
      have hjMem : j ∈ st.labels.getD r {} := by
        have hrep := (hcl.nodeOfWf j r hspec.2.1).2
        rw [← hrep]; exact hcl.repInLabels r hspec.2.2
      exact ⟨j, hjMem, hjlt, a, c.concept_eq_of_getElem? (Table.lookup_spec hspec.1)⟩
    ⟨.nom (nomCanon c st crit r hcl hspec.2.2 hnomR),
      .nom _ (nomCanon_spec c hcl hspec.2.2 hnomR).1 (nomCanon_spec c hcl hspec.2.2 hnomR).2.1
        (nomCanon_idem c hcl hspec.2.2 hnomR)⟩
  else
    rootObj c st crit v₀ hcl hv₀

/-- The unravelled OWL 2 Direct Semantics interpretation over `Datatypes.datatypeMap`. -/
noncomputable def unravelInterp (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) :
    Interpretation datatypeMap where
  Object := UnravelObj c st crit v₀ hcl
  objectNonempty := ⟨rootObj c st crit v₀ hcl hv₀⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes r x :=
    if r = thing then True
    else if r = nothing then False
    else ∃ j ∈ st.labels.getD (objProj x) {}, c.concept j = .lit r true
  objectProperties r x y :=
    if r = topObjectProperty then True
    else if r = bottomObjectProperty then False
    else ClosedRel c st crit v₀ hcl (r, false) x y
  dataProperties r x y :=
    if r = topDataProperty then True
    else if r = bottomDataProperty then False
    else ∃ v : Value, y = some v ∧ (r, 0, v) ∈ nodeDataSol c st (objProj x)
  individuals := unravelInd c st crit v₀ hcl hv₀
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue l := decodeLiteral l
  lexicalAgreement := fun _ _ h => h
  named x := ∃ a : IRI, unravelInd c st crit v₀ hcl hv₀ (.named a) = x
  namedIndividual a := ⟨a, rfl⟩
  thingExt := by simp
  nothingExt := by
    have h : nothing ≠ thing := by decide
    simp [h]
  topObjectExt := by simp
  bottomObjectExt := by
    have h : bottomObjectProperty ≠ topObjectProperty := by decide
    simp [h]
  topDataExt := by simp
  bottomDataExt := by
    have h : bottomDataProperty ≠ topDataProperty := by decide
    simp [h]
  literalDatatypeExt := fun _ => .inl rfl
  datatypeAgreement := fun r hr y => by
    have hne : r ≠ literalDatatype := fun heq => datatypeMap.literal_not_builtin (heq ▸ hr)
    simp [hne]
    exact Iff.rfl

end Sabrina.OWL2.SatGraph.Verification
