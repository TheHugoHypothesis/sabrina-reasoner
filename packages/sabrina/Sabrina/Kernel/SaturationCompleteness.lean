import Sabrina.Kernel.SaturationSoundness

/-!
# Completeness of global saturation — Unravelling Lemma

Follows Steigmiller & Glimm, *Pay-As-You-Go Description Logic Reasoning by Coupling Tableau
and Saturation Procedures* (JAIR 54, 2015), §3.3 Definition 13 & Lemma 14:

- `solveDataCSP_edge_origin`: every data edge produced by `solveDataCSP` lies on a
  `subDataStar`-superproperty of some lower bound in the CSP.
- `RoleSubStar` & `AffectedRole`: semantic role hierarchy and chain-affected roles.
- `SatClosed c st crit`: closure specification of a saturated graph on its non-critical,
  non-clashed subgraph.
- `UnravelObj` / `unravelInterp`: tree unravelling with canonical nominal collapse,
  equality-group multiplicity copies (`0 ≤ k < e.count`), RBox+chain closure `ClosedRel`,
  and per-node `solveDataCSP` data realizations.
- `unravel_models`: for any non-critical, non-clashed node `v₀`, the unravelled interpretation
  models `p`, realizes every label of `v₀`, and agrees with `st.labels[v₀]` on all core named
  classes.
-/

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 1. Semantic role hierarchy and canonical table invariant -/

abbrev flipRole (r : Sabrina.ALC.OrientedRole) : Sabrina.ALC.OrientedRole := (r.1, !r.2)

theorem flipRole_flip (r : Sabrina.ALC.OrientedRole) : flipRole (flipRole r) = r := by
  rcases r with ⟨_, _ | _⟩ <;> rfl

/-- Reflexive-transitive-converse closure of `p.rules`. -/
inductive RoleSubStar (p : Problem) : Sabrina.ALC.OrientedRole → Sabrina.ALC.OrientedRole → Prop
  | refl (r) : RoleSubStar p r r
  | step {r₁ r₂ r₃} : RoleSubStar p r₁ r₂ → (r₂, r₃) ∈ p.rules → RoleSubStar p r₁ r₃
  | stepConv {r₁ r₂ r₃} : RoleSubStar p r₁ r₂ →
      (flipRole r₂, flipRole r₃) ∈ p.rules → RoleSubStar p r₁ r₃

theorem RoleSubStar.trans {p : Problem} {r₁ r₂ r₃ : Sabrina.ALC.OrientedRole}
    (h12 : RoleSubStar p r₁ r₂) (h23 : RoleSubStar p r₂ r₃) : RoleSubStar p r₁ r₃ := by
  induction h23 with
  | refl => exact h12
  | step _ hmem ih => exact .step ih hmem
  | stepConv _ hmem ih => exact .stepConv ih hmem

theorem RoleSubStar.flip {p : Problem} {r₁ r₂ : Sabrina.ALC.OrientedRole}
    (h : RoleSubStar p r₁ r₂) : RoleSubStar p (flipRole r₁) (flipRole r₂) := by
  induction h with
  | refl => exact .refl _
  | step _ hmem ih => exact .stepConv ih (by simpa [flipRole_flip] using hmem)
  | stepConv _ hmem ih => exact .step ih hmem

/-- A role is chain-affected when some role chain head (or its converse) is below it. -/
def AffectedRole (p : Problem) (r : Sabrina.ALC.OrientedRole) : Prop :=
  ∃ ch ∈ p.chains, RoleSubStar p (ch.head, false) r ∨ RoleSubStar p (ch.head, true) r

theorem AffectedRole.flip {p : Problem} {r : Sabrina.ALC.OrientedRole}
    (h : AffectedRole p r) : AffectedRole p (flipRole r) := by
  obtain ⟨ch, hch, hsub | hsub⟩ := h
  · exact ⟨ch, hch, .inr hsub.flip⟩
  · exact ⟨ch, hch, .inl hsub.flip⟩

theorem AffectedRole.of_sub {p : Problem} {r₁ r₂ : Sabrina.ALC.OrientedRole}
    (h : AffectedRole p r₁) (hsub : RoleSubStar p r₁ r₂) : AffectedRole p r₂ := by
  obtain ⟨ch, hch, h1 | h1⟩ := h
  · exact ⟨ch, hch, .inl (h1.trans hsub)⟩
  · exact ⟨ch, hch, .inr (h1.trans hsub)⟩

/-- Canonical interning invariant: distinct ids decode to distinct concepts and roles,
    and `lookup` / `lookupRole` are complete on all interned entries. -/
structure TableCanon (t : Table) : Prop where
  lookupComplete : ∀ j (h : j < t.concepts.size), t.lookup (t.concepts[j]'h) = some j
  lookupRoleComplete : ∀ r (h : r < t.roles.size), t.lookupRole (t.roles[r]'h) = some r

theorem TableCanon.concept_inj {t : Table} (hc : TableCanon t) {a b : Nat}
    (ha : a < t.concepts.size) (hb : b < t.concepts.size)
    (heq : t.concepts.getD a .top = t.concepts.getD b .top) : a = b := by
  have ha' : t.concepts.getD a .top = t.concepts[a]'ha := by
    simp [Array.getD_eq_getD_getElem?, ha]
  have hb' : t.concepts.getD b .top = t.concepts[b]'hb := by
    simp [Array.getD_eq_getD_getElem?, hb]
  rw [ha', hb'] at heq
  have h1 := hc.lookupComplete a ha
  have h2 := hc.lookupComplete b hb
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem TableCanon.role_inj {t : Table} (hc : TableCanon t) {a b : Nat}
    (ha : a < t.roles.size) (hb : b < t.roles.size)
    (heq : t.roles.getD a ("", false) = t.roles.getD b ("", false)) : a = b := by
  have ha' : t.roles.getD a ("", false) = t.roles[a]'ha := by
    simp [Array.getD_eq_getD_getElem?, ha]
  have hb' : t.roles.getD b ("", false) = t.roles[b]'hb := by
    simp [Array.getD_eq_getD_getElem?, hb]
  rw [ha', hb'] at heq
  have h1 := hc.lookupRoleComplete a ha
  have h2 := hc.lookupRoleComplete b hb
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem superRoles_of_roleSubStar (c : CoreTBox p) (hcan : TableCanon c.table)
    {a b : Nat} (ha : a < c.table.roles.size) (hb : b < c.table.roles.size)
    (hsub : RoleSubStar p (c.role a) (c.role b)) :
    b ∈ (c.index.superRoles.getD a #[]).toList := by
  suffices h : ∀ r₁ r₂, RoleSubStar p r₁ r₂ →
      ∀ a b, a < c.table.roles.size → b < c.table.roles.size →
        c.role a = r₁ → c.role b = r₂ →
        b ∈ (c.index.superRoles.getD a #[]).toList by
    exact h _ _ hsub a b ha hb rfl rfl
  intro r₁ r₂ hsub
  induction hsub with
  | refl =>
    intro a b ha hb hra hrb
    have heq : a = b := hcan.role_inj ha hb (hra.trans hrb.symm)
    subst heq
    exact c.index_superRoles_refl ha
  | @step r₂' r₃' _ hmem ih =>
    intro a b ha hb hra hrb
    obtain ⟨e, heMem, he1, he2⟩ := c.rulesComplete _ hmem
    have h1lt : e.1 < c.table.roles.size := Table.lt_of_getElem? he1
    have h2lt : e.2 < c.table.roles.size := Table.lt_of_getElem? he2
    have h1eq : c.role e.1 = r₂' := c.role_eq_of_getElem? he1
    have h2eq : c.role e.2 = r₃' := c.role_eq_of_getElem? he2
    have hbe : e.2 = b := hcan.role_inj h2lt hb (h2eq.trans hrb.symm)
    subst hbe
    exact c.index_superRoles_trans ha (ih a e.1 ha h1lt hra h1eq) (c.index_superRoles_rule heMem).1
  | @stepConv r₂' r₃' _ hmem ih =>
    intro a b ha hb hra hrb
    obtain ⟨e, heMem, he1, he2⟩ := c.rulesComplete _ hmem
    have h1lt : e.1 < c.table.roles.size := Table.lt_of_getElem? he1
    have h2lt : e.2 < c.table.roles.size := Table.lt_of_getElem? he2
    have hinv1 := c.index_inverse_sound h1lt
    have hinv2 := c.index_inverse_sound h2lt
    have h1eq : c.role e.1 = flipRole r₂' := c.role_eq_of_getElem? he1
    have h2eq : c.role e.2 = flipRole r₃' := c.role_eq_of_getElem? he2
    have h1role : c.role (c.index.inverse.getD e.1 e.1) = r₂' := by
      have := hinv1.2
      change c.role (c.index.inverse.getD e.1 e.1) = flipRole (c.role e.1) at this
      rw [this, h1eq, flipRole_flip]
    have h2role : c.role (c.index.inverse.getD e.2 e.2) = r₃' := by
      have := hinv2.2
      change c.role (c.index.inverse.getD e.2 e.2) = flipRole (c.role e.2) at this
      rw [this, h2eq, flipRole_flip]
    have hbe : c.index.inverse.getD e.2 e.2 = b := hcan.role_inj hinv2.1 hb (h2role.trans hrb.symm)
    rw [← hbe]
    exact c.index_superRoles_trans ha (ih a _ ha hinv1.1 hra h1role) (c.index_superRoles_rule heMem).2

/-! ### 3. Core-problem conditions and `SatClosed` specification -/

/-- Well-formed core OWL 2 DL problem conditions assumed by the unravelling lemma:
    no keys, role chains of length ≥ 2, and all interned/problem IRIs are core (non-reserved). -/
structure CoreProblem (c : CoreTBox p) : Prop where
  canon : TableCanon c.table
  noKeys : p.keys = []
  chainsGe2 : ∀ ch ∈ p.chains, ch.body.length ≥ 2
  chainsInterned : ∀ ch ∈ p.chains,
    (c.table.lookupRole (ch.head, false)).isSome ∧
    (ch.body.mapM (fun r => c.table.lookupRole r)).isSome
  rolesCore : ∀ r, r < c.table.roles.size → isCoreObjPropIRI (c.role r).1 = true
  rulesCore : ∀ rs ∈ p.rules, isCoreObjPropIRI rs.1.1 = true ∧ isCoreObjPropIRI rs.2.1 = true
  chainsCore : ∀ ch ∈ p.chains,
    isCoreObjPropIRI ch.head = true ∧ ∀ r ∈ ch.body, isCoreObjPropIRI r.1 = true
  charsCore :
    (∀ r ∈ p.chars.reflexive, isCoreObjPropIRI r = true ∧ (c.table.lookupRole (r, false)).isSome) ∧
    (∀ r ∈ p.chars.irreflexive, isCoreObjPropIRI r = true ∧ (c.table.lookupRole (r, false)).isSome) ∧
    (∀ r ∈ p.chars.asymmetric, isCoreObjPropIRI r = true ∧ (c.table.lookupRole (r, false)).isSome) ∧
    (∀ rs ∈ p.chars.disjoint, isCoreObjPropIRI rs.1.1 = true ∧ isCoreObjPropIRI rs.2.1 = true ∧
      (c.table.lookupRole rs.1).isSome ∧ (c.table.lookupRole rs.2).isSome)
  dataCore :
    (∀ rs ∈ p.subData, isCoreDataPropIRI rs.1 = true ∧ isCoreDataPropIRI rs.2 = true) ∧
    (∀ rs ∈ p.disjointData, isCoreDataPropIRI rs.1 = true ∧ isCoreDataPropIRI rs.2 = true) ∧
    (∀ r ∈ p.funcData, isCoreDataPropIRI r = true) ∧
    (∀ rd ∈ p.dataRanges, isCoreDataPropIRI rd.1 = true ∧ rd.2.isSROIQD = true)
  conceptsCore : ∀ j, j < c.table.concepts.size →
    match c.concept j with
    | .lit a _ => isCoreClassIRI a = true
    | .self r _ => isCoreObjPropIRI r.1 = true ∧ (c.table.lookupRole r).isSome
    | .dataSome dp _ | .dataAll dp _ | .dataMin _ dp _ | .dataMax _ dp _ => isCoreDataPropIRI dp = true
    | .dataValue dp _ _ => isCoreDataPropIRI dp = true
    | _ => True
  aboxCore :
    (∀ rab ∈ p.objAssertions, isCoreObjPropIRI rab.1 = true) ∧
    (∀ rab ∈ p.negObjAssertions, isCoreObjPropIRI rab.1 = true ∧ (c.table.lookupRole (rab.1, false)).isSome) ∧
    (∀ ral ∈ p.dataAssertions, isCoreDataPropIRI ral.1 = true) ∧
    (∀ ral ∈ p.negDataAssertions, isCoreDataPropIRI ral.1 = true)
  noNegDataAnte : negativeDataAntecedent c c.index = false

/-- A TBox antecedent is refuted at active node `v` if it is a conjunction containing
    a positive sub-antecedent that is absent from `st.labels[v]`. -/
inductive ConjRefuted (c : CoreTBox p) (st : State) (v : Nat) : Nat → Prop
  | posAbsent {k} :
      k < c.table.concepts.size →
      isUnsupportedAntecedent c.table (k + 1) k = false →
      k ∉ st.labels.getD v {} →
      ConjRefuted c st v k
  | dualPresent {k nk} :
      nk < c.table.concepts.size →
      c.concept nk = (c.concept k).dual →
      nk ∈ st.labels.getD v {} →
      ConjRefuted c st v k
  | conjL {k l r} :
      k < c.table.nodes.size →
      c.table.nodes.getD k .top = .conj l r →
      ConjRefuted c st v l →
      ConjRefuted c st v k
  | conjR {k l r} :
      k < c.table.nodes.size →
      c.table.nodes.getD k .top = .conj l r →
      ConjRefuted c st v r →
      ConjRefuted c st v k

/-- Positive TBox antecedent subterm relation (descends through `.conj`, `.disj`, `.some`, `.min 1`). -/
inductive PosSubterm (t : Table) : Nat → Nat → Prop
  | refl (k) : PosSubterm t k k
  | conjL {a l r k} : t.nodes.getD a .top = .conj l r → PosSubterm t l k → PosSubterm t a k
  | conjR {a l r k} : t.nodes.getD a .top = .conj l r → PosSubterm t r k → PosSubterm t a k
  | disjL {a l r k} : t.nodes.getD a .top = .disj l r → PosSubterm t l k → PosSubterm t a k
  | disjR {a l r k} : t.nodes.getD a .top = .disj l r → PosSubterm t r k → PosSubterm t a k
  | someF {a r f k} : t.nodes.getD a .top = .some r f → PosSubterm t f k → PosSubterm t a k
  | min1F {a r f k} : t.nodes.getD a .top = .min 1 r f → PosSubterm t f k → PosSubterm t a k

/-- A node `v` carries at least one positive nominal label. -/
def hasPosNom (c : CoreTBox p) (st : State) (v : Nat) : Prop :=
  ∃ j ∈ st.labels.getD v {}, j < c.table.concepts.size ∧ ∃ a, c.concept j = .nom a true

/-- Helper: a node is active (in bounds, non-critical, non-clashed). -/
def ActiveNode (st : State) (crit : Array Bool) (v : Nat) : Prop :=
  v < st.rep.size ∧ crit.getD v false = false ∧ st.clashed.getD v false = false

/-- One directed step in the saturation graph from `v` to `u` along role id `ρ`.
    `fwd = true` for an outgoing edge, `fwd = false` for an incoming edge or self-loop. -/
def GraphStep (c : CoreTBox p) (st : State) (v : Nat) (fwd : Bool) (ρ u : Nat) : Prop :=
  (fwd = true ∧ ∃ e ∈ (st.out.getD v #[]).toList, e.role = ρ ∧ e.target = u) ∨
  (fwd = false ∧ ∃ ρ_in, (ρ_in, u) ∈ (st.inn.getD v #[]).toList ∧
    ρ = c.index.inverse.getD ρ_in ρ_in) ∨
  (fwd = false ∧ u = v ∧ ρ ∈ st.loops.getD v {})

/-- Reverse directed step from `u'` to `u` along role id `a` (exact transpose of `rawRel`
    on active non-nominal sources). -/
def RevGraphStep (c : CoreTBox p) (st : State) (u' a u : Nat) : Prop :=
  ((a, u) ∈ (st.inn.getD u' #[]).toList) ∨
  (∃ e ∈ (st.out.getD u' #[]).toList, e.target = u ∧ c.index.inverse.getD e.role e.role = a) ∨
  (u = u' ∧ a ∈ st.loops.getD u' {})

/-- Reachability in `RoleAuto` via `auto.step`. -/
inductive AutoReach (auto : RoleAuto) : Nat → Nat → Prop where
  | refl (q : Nat) : AutoReach auto q q
  | step {q q1 a q2 : Nat} :
      AutoReach auto q q1 → (auto.step.getD q1 {})[a]? = some q2 → AutoReach auto q q2

/-- Single fold step for computing the canonical nominal representative of a node. -/
def canonNomStep (c : CoreTBox p) (st : State) (crit : Array Bool) (acc : Option Nat) (j : Nat) :
    Option Nat :=
  if decide (j < c.table.concepts.size) then
    match c.concept j with
    | .nom _ true =>
      match st.nodeOf[j]? with
      | some r =>
        if decide (r < st.rep.size) && !crit.getD r false && !st.clashed.getD r false then
          some (match acc with | none => r | some cur => min cur r)
        else acc
      | none => acc
    | _ => acc
  else acc

/-- Computable canonical nominal representative of node `v` in `(st, crit)`: the least active
    representative `r` of a positive nominal label in `st.labelList[v]`, or `v` itself if none. -/
def canonNom (c : CoreTBox p) (st : State) (crit : Array Bool) (v : Nat) : Nat :=
  ((st.labelList.getD v #[]).foldl (canonNomStep c st crit) none).getD v

/-- Exact nominal-collapsed directed step from canonical node `u` to canonical node `u'`
    along role id `a` (exact projection of all 5 cases of `rawRel`). -/
def CanonGraphStep (c : CoreTBox p) (st : State) (crit : Array Bool) (u a u' : Nat) : Prop :=
  (u' = u ∧ a ∈ st.loops.getD u {}) ∨
  (∃ e ∈ (st.out.getD u #[]).toList,
    ActiveNode st crit e.target ∧ e.role = a ∧ canonNom c st crit e.target = u') ∨
  (∃ w ρ_in, ActiveNode st crit w ∧ canonNom c st crit w = u ∧
    (ρ_in, u') ∈ (st.inn.getD w #[]).toList ∧ c.index.inverse.getD ρ_in ρ_in = a)

/-- Exact transpose of `CanonGraphStep`: reverse directed step from canonical node `u'` to `u`
    along role id `a`. -/
def CanonRevGraphStep (c : CoreTBox p) (st : State) (crit : Array Bool) (u' a u : Nat) : Prop :=
  (u = u' ∧ a ∈ st.loops.getD u' {}) ∨
  (∃ w, ActiveNode st crit w ∧ canonNom c st crit w = u' ∧
    (a, u) ∈ (st.inn.getD w #[]).toList) ∨
  (∃ e ∈ (st.out.getD u' #[]).toList,
    ActiveNode st crit e.target ∧ canonNom c st crit e.target = u ∧
    c.index.inverse.getD e.role e.role = a)

/-- Co-inductive safe-set closure of universal `∀ρ'.g` at node `v` under a certified `RoleAuto`
    over exact nominal-collapsed graph steps. -/
def AutoAllClosed (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (v ρ' g : Nat) : Prop :=
  ∃ R : Nat → Nat → Prop,
    R (canonNom c st crit v) (auto.init.getD ρ' 0) ∧
    (∀ u q, R u q → auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
    (∀ u q, R u q → ∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
      CanonGraphStep c st crit u a u' →
      ∀ q', (auto.step.getD q {})[a]? = some q' → R u' q')

/-- Backward-closed refutation certificate showing no active nominal-collapsed path in `RoleAuto`
    from `(canonNom v, init[r])` can witness `∃r.f`. -/
def AutoExistClosed (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (v r f : Nat) : Prop :=
  ∃ B : Nat → Nat → Prop,
    ¬ B (canonNom c st crit v) (auto.init.getD r 0) ∧
    (∀ u q, ActiveNode st crit u → canonNom c st crit u = u →
      AutoReach auto (auto.init.getD r 0) q →
      auto.nullable.getD q false = true → f ∈ st.labels.getD u {} → B u q) ∧
    (∀ u u' a q q', ActiveNode st crit u → canonNom c st crit u = u →
      ActiveNode st crit u' → canonNom c st crit u' = u' →
      AutoReach auto (auto.init.getD r 0) q →
      CanonRevGraphStep c st crit u' a u → (auto.step.getD q {})[a]? = some q' →
      B u' q' → B u q)

/-- No role chain in `p.chains` composes with another chain: every chain either has a
    completely simple (non-affected) body, or is a standalone transitivity axiom `h ∘ h ⊑ h`
    with no other chain below `h` or `h⁻`. -/
def NonComposedChains (p : Problem) : Prop :=
  ∀ ch ∈ p.chains,
    (ch.body = [(ch.head, false), (ch.head, false)] ∧
      ∀ ch' ∈ p.chains, ch' ≠ ch →
        ¬ RoleSubStar p (ch'.head, false) (ch.head, false) ∧
        ¬ RoleSubStar p (ch'.head, true) (ch.head, false)) ∨
    (∀ b ∈ ch.body, ¬ AffectedRole p b)

/-- Predecessor witnessing of `∃ρ.f` at a non-nominal node `v`: every active predecessor `u`
    (via an incoming edge `(ρ', u)`) carries `f`, and `ρ` is a super-role of `ρ'⁻`. In the tree
    unravelling every copy of `v` other than the root is a child of a copy of such a `u`, so the
    parent witnesses `∃ρ.f`; the root case is excluded by `RootSomeOk`. -/
def PredSome (c : CoreTBox p) (st : State) (crit : Array Bool) (v ρ f : Nat) : Prop :=
  ¬ hasPosNom c st v ∧
  (∃ ρ' u, (ρ', u) ∈ (st.inn.getD v #[]).toList ∧ ActiveNode st crit u) ∧
  ∀ ρ' u, (ρ', u) ∈ (st.inn.getD v #[]).toList → ActiveNode st crit u →
    ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ' ρ') #[]).toList ∧
    f ∈ st.labels.getD u {}

/-- Successor / self-loop witnessing of `≥ n ρ.f` at `v` (the `minClosed` conditions without a
    predecessor). -/
abbrev MinOld (c : CoreTBox p) (st : State) (crit : Array Bool) (v n ρ f : Nat) : Prop :=
    (n = 1 ∧ ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
    (n = 1 ∧ ∃ e ∈ (st.out.getD v #[]).toList,
      ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
    (∃ e ∈ (st.out.getD v #[]).toList,
      e.role = ρ ∧ e.filler = f ∧ e.count ≥ n) ∨
    (∃ es esNom : List WitnessEdge,
      (es.map (·.group)).Nodup ∧
      (∀ e ∈ es, e ∈ (st.out.getD v #[]).toList ∧
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
        f ∈ st.labels.getD e.target {} ∧
        ¬ hasPosNom c st e.target) ∧
      (esNom.map (fun e => canonNom c st crit e.target)).Nodup ∧
      (∀ e ∈ esNom, e ∈ (st.out.getD v #[]).toList ∧
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
        f ∈ st.labels.getD e.target {} ∧
        hasPosNom c st e.target) ∧
      (es.foldl (fun acc e => acc + e.count) 0) + esNom.length ≥ n)

/-- Predecessor witnessing of `≥ n ρ.f` at `v`: the parent witnesses one copy (`PredSome`) and a
    single out-edge with a non-nominal target supplies the remaining `n - 1` tree copies. -/
def PredMin (c : CoreTBox p) (st : State) (crit : Array Bool) (v n ρ f : Nat) : Prop :=
  PredSome c st crit v ρ f ∧
  (n ≤ 1 ∨ ∃ e ∈ (st.out.getD v #[]).toList,
    ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {} ∧
    ¬ hasPosNom c st e.target ∧ n ≤ e.count + 1)

/-- A positive data antecedent is refuted at a subject whose data-CSP solution witnesses it
    nowhere: `∃dp.{l}` when no `dp` edge goes to the value of `l`, and `∃dp.R` when no `dp`
    edge goes to a value in `R` (any other antecedent: not refuted here). -/
def dataSolRefutes (a : Concept) (sol : List DataEdge) : Bool :=
  match a with
  | .dataValue dp lit true =>
    match decodeLiteral lit with
    | some val => !sol.contains (dp, 0, val)
    | none => true
  | .dataSome dp dr =>
    dr.isSROIQD && sol.all fun e => e.1 != dp || e.2.1 != 0 || !evalDataRange dr e.2.2
  | _ => false

/-- Local closure specification of a saturated graph `(st, crit)` on its active
    (non-critical, non-clashed) subgraph. -/
structure SatClosed (c : CoreTBox p) (st : State) (crit : Array Bool) : Prop where
  -- 1. Sizes & label sync
  labelsSize : st.labels.size = st.rep.size
  labelListSize : st.labelList.size = st.rep.size
  outSize : st.out.size = st.rep.size
  innSize : st.inn.size = st.rep.size
  loopsSize : st.loops.size = st.rep.size
  clashedSize : st.clashed.size = st.rep.size
  critSize : crit.size = st.rep.size
  nodeOfWf : ∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k
  labelInBounds : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size
  repInLabels : ∀ v, ActiveNode st crit v → st.rep.getD v 0 ∈ st.labels.getD v {}
  topInLabels : ∀ v, ActiveNode st crit v → ∀ j, c.table.lookup .top = some j → j ∈ st.labels.getD v {}
  labelListIff : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}
  -- 2. Edges, groups, and backward closure of criticality / clashes
  outWf : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
    e.target < st.rep.size ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
    (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {}
  groupTargetEq : ∀ v, ActiveNode st crit v →
    ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
      e₁.group = e₂.group → e₁.target = e₂.target
  activeOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
    ActiveNode st crit e.target
  -- 3. Loops & role characteristics
  loopsWf : ∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {}, ρ < c.table.roles.size
  loopsUpClosed : ∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {},
    ∀ s ∈ (c.index.superRoles.getD ρ #[]).toList, s ∈ st.loops.getD v {}
  loopsInvClosed : ∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {},
    c.index.inverse.getD ρ ρ ∈ st.loops.getD v {}
  loopsReflexive : ∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.reflexive, ∀ ρ,
    c.table.lookupRole (r, false) = some ρ → ρ ∈ st.loops.getD v {}
  loopsIrref : ∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.irreflexive, ∀ ρ,
    c.table.lookupRole (r, false) = some ρ → ρ ∉ st.loops.getD v {}
  loopsAsym : ∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.asymmetric, ∀ ρ,
    c.table.lookupRole (r, false) = some ρ → ρ ∉ st.loops.getD v {}
  loopsDisj : ∀ v, ActiveNode st crit v → ∀ rs ∈ p.chars.disjoint, ∀ a b,
    c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
    ¬ (a ∈ st.loops.getD v {} ∧ b ∈ st.loops.getD v {})
  edgeAsym : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
    ∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
    ¬ (ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
       c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList)
  edgeDisj : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
    ∀ rs ∈ p.chars.disjoint, ∀ a b,
    c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
    ¬ (a ∈ (c.index.superRoles.getD e.role #[]).toList ∧
       b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
    ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e.role #[]).toList ∧
       c.index.inverse.getD b b ∈ (c.index.superRoles.getD e.role #[]).toList)
  groupCharNoConflict : ∀ v, ActiveNode st crit v →
    ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
      e₁.group = e₂.group → e₁ ≠ e₂ →
      (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
        ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
      (∀ rs ∈ p.chars.disjoint, ∀ a b,
        c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
        ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
        ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList))
  nomEdgeNoChar :
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      hasPosNom c st v → hasPosNom c st e.target →
      canonNom c st crit v = canonNom c st crit e.target →
      (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
        ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
      (∀ rs ∈ p.chars.disjoint, ∀ a b,
        c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
        a ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        b ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        c.index.inverse.getD a a ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        c.index.inverse.getD b b ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
      (∀ r ∈ p.chars.irreflexive, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
        ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
      (∀ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos) →
        ∀ ρ, c.table.lookupRole r = some ρ →
        ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
        c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList)) ∧
    (∀ v, ActiveNode st crit v →
      ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
      hasPosNom c st e₁.target → hasPosNom c st e₂.target →
      canonNom c st crit e₁.target = canonNom c st crit e₂.target →
      (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
        ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
      (∀ rs ∈ p.chars.disjoint, ∀ a b,
        c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
        ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
        ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList))) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      hasPosNom c st e.target →
      ∀ u, ActiveNode st crit u → hasPosNom c st u →
      canonNom c st crit u = canonNom c st crit e.target →
      ∀ e_in ∈ (st.out.getD u #[]).toList, e_in.target = v →
      (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
        ¬ (ρ ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
           ρ ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
        ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
           c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
      (∀ rs ∈ p.chars.disjoint, ∀ a b,
        c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
        ¬ (a ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
           c.index.inverse.getD b b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
        ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
           b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
        ¬ (b ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
           c.index.inverse.getD a a ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
        ¬ (c.index.inverse.getD b b ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
           a ∈ (c.index.superRoles.getD e.role #[]).toList))) ∧
    (∀ v₁, ActiveNode st crit v₁ → hasPosNom c st v₁ →
      ∀ e₁ ∈ (st.out.getD v₁ #[]).toList, hasPosNom c st e₁.target →
      ∀ v₂, ActiveNode st crit v₂ → hasPosNom c st v₂ →
      ∀ e₂ ∈ (st.out.getD v₂ #[]).toList, hasPosNom c st e₂.target →
      canonNom c st crit v₁ = canonNom c st crit e₂.target →
      canonNom c st crit e₁.target = canonNom c st crit v₂ →
      (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
        ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
        ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
      (∀ rs ∈ p.chars.disjoint, ∀ a b,
        c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
        ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
        ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
           b ∈ (c.index.superRoles.getD e₂.role #[]).toList)))
  nonSimpleChar : ∀ v, ActiveNode st crit v →
    ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
     (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
     (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
     (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
       (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
    st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}
  -- 4. Label-expansion closure on active nodes
  noBottom : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, c.concept j ≠ .bottom
  noComplement : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ k ∈ st.labels.getD v {},
    c.concept k ≠ (c.concept j).dual
  conjClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
    c.table.nodes.getD j .top = .conj l r → l ∈ st.labels.getD v {} ∧ r ∈ st.labels.getD v {}
  disjClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
    c.table.nodes.getD j .top = .disj l r →
    labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size l = true ∨
    labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size r = true
  someClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ f,
    c.table.nodes.getD j .top = .some ρ f →
    (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
    (∃ e ∈ (st.out.getD v #[]).toList,
      ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
    PredSome c st crit v ρ f
  minClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ n ρ f,
    c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
    MinOld c st crit v n ρ f ∨ PredMin c st crit v n ρ f
  allClosedLoop : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
    c.table.nodes.getD j .top = .all ρ' g → ρ' ∈ st.loops.getD v {} → g ∈ st.labels.getD v {}
  allClosedOut : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
    c.table.nodes.getD j .top = .all ρ' g →
    ∀ e ∈ (st.out.getD v #[]).toList,
      ρ' ∈ (c.index.superRoles.getD e.role #[]).toList →
      labeledAlternative c.table (st.labels.getD e.target {}) c.table.nodes.size g = true
  allClosedInn : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
    c.table.nodes.getD j .top = .all ρ' g →
    ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
      ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList → g ∈ st.labels.getD u {}
  allChainClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
    c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
    (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
    (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
    (¬ hasPosNom c st v ∧ NonComposedChains p ∧
     ∀ ch ∈ p.chains, ∀ b : Bool,
       RoleSubStar p (ch.head, b) (c.role ρ') →
       let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
       ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
         (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
            RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
         (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
          ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
            ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
            rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))
  maxNotAffected : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
    c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)
  maxBound : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
    c.table.nodes.getD j .top = .max m s d →
    mergeCandidates c c.index st v s d ≤ m
  maxLoopDecided : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
    c.table.nodes.getD j .top = .max m s d →
    s ∈ st.loops.getD v {} →
    d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual
  maxOutDecided : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
    c.table.nodes.getD j .top = .max m s d →
    ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
      d ∈ st.labels.getD e.target {} ∨
      ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual
  maxTightParent : ∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
    ¬ hasPosNom c st e.target →
    ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      mergeCandidates c c.index st e.target s d = m →
      c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
      d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual
  selfPosClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
    c.table.nodes.getD j .top = .atom (.self r true) →
    ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {}
  selfNegClosed : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
    c.table.nodes.getD j .top = .atom (.self r false) →
    ¬ AffectedRole p r ∧ ∀ ρ, c.table.lookupRole r = some ρ → ρ ∉ st.loops.getD v {}
  atomValid : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ c',
    c.table.nodes.getD j .top = .atom c' →
    match c' with
    | .self .. | .nom .. | .dataSome .. | .dataAll ..
    | .dataValue .. | .dataMin .. | .dataMax .. => True
    | _ => False
  -- 5. Nominals (Coo, Co⩽, Condition 5)
  nomCoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
    c.table.nodes.getD j .top = .atom (.nom a true) →
    ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
      (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {})
  nomCoLe : ∀ v, ActiveNode st crit v → hasPosNom c st v →
    ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      (∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
        s ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList →
        hasPosNom c st u ∧
        (∃ j0 ∈ st.labels.getD v {}, ∃ a0, c.table.nodes.getD j0 .top = .atom (.nom a0 true) ∧
          st.nodeOf[j0]? = some v) ∧
        (∀ jn ∈ st.labels.getD v {}, ∀ a r, c.table.nodes.getD jn .top = .atom (.nom a true) →
          st.nodeOf[jn]? = some r → v ≤ r) ∧
        ∃ e' ∈ (st.out.getD v #[]).toList,
          s ∈ (c.index.superRoles.getD e'.role #[]).toList ∧
          (e'.target = u ∨
            ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
              jn ∈ st.labels.getD e'.target {})) ∧
      (∀ ρ ∈ st.loops.getD v {}, s ∉ (c.index.superRoles.getD ρ #[]).toList) ∧
      (st.out.getD v #[]).foldl
        (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ m
  nomNegHasNode : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
    c.table.nodes.getD j .top = .atom (.nom a false) →
    ∃ jpos r, c.table.lookup (.nom a true) = some jpos ∧ st.nodeOf[jpos]? = some r ∧ ActiveNode st crit r
  nomTargetCountOne : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
    hasPosNom c st e.target → e.count ≤ 1
  -- 6. Data CSP & positive data antecedents
  dataCSPClosed : ∀ v, ActiveNode st crit v →
    nodeData c.table st v ≠ [] →
    (mkSubjectsDataCSP p [(0, nodeData c.table st v)] []).isSROIQD = true ∧
    (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).isSome = true
  dataAnteClosed : ∀ v, ActiveNode st crit v →
    ∀ k, k < c.table.concepts.size →
    (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
    isDataConcept (c.concept k) = true →
    k ∉ st.labels.getD v {} →
    (∀ d ∈ nodeData c.table st v, ∀ low, dataLower d = some low →
      dataImplies p low (c.concept k) = some false) ∨
    dataSolRefutes (c.concept k)
      ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).getD []) = true
  -- 7. TBox antecedent closure on active nodes
  tboxAnteHandled : ∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList,
    isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 = false ∨
    e.2 ∈ st.labels.getD v {} ∨
    ConjRefuted c st v e.1
  tboxTold : ∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList,
    e.1 ∈ st.labels.getD v {} → e.2 ∈ st.labels.getD v {}
  tboxConj : ∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
    ∀ l r, c.table.nodes.getD k .top = .conj l r →
    (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
    l ∈ st.labels.getD v {} → r ∈ st.labels.getD v {} → k ∈ st.labels.getD v {}
  tboxDisj : ∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
    ∀ l r, c.table.nodes.getD k .top = .disj l r →
    (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
    (l ∈ st.labels.getD v {} ∨ r ∈ st.labels.getD v {}) → k ∈ st.labels.getD v {}
  tboxExist : ∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
    ∀ r f, (c.table.nodes.getD k .top = .some r f ∨ c.table.nodes.getD k .top = .min 1 r f) →
    (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
    ((∃ ρ ∈ st.loops.getD v {}, r ∈ (c.index.superRoles.getD ρ #[]).toList ∧ f ∈ st.labels.getD v {}) ∨
     (∃ e ∈ (st.out.getD v #[]).toList, r ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
     ((∃ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList ∧
         r ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList ∧
         f ∈ st.labels.getD u {}) ∧
       ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f) ∨
     (AffectedRole p (c.role r) ∧
       (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) ∧
       ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f)) →
    k ∈ st.labels.getD v {}
  tboxSelf : ∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
    ∀ r, c.table.nodes.getD k .top = .atom (.self r true) →
    ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {} → k ∈ st.labels.getD v {}
  tboxNomSeeded : ∀ k, k < c.table.nodes.size →
    (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
    ∀ a, c.table.nodes.getD k .top = .atom (.nom a true) →
    ∃ r, st.nodeOf[k]? = some r ∧ ActiveNode st crit r
  -- 8. ABox consistency & assertion closure
  aboxLabels : ∀ ac ∈ (aboxSeeds p).labels,
    ∃ j v l, c.table.lookup (.nom ac.1 true) = some j ∧ st.nodeOf[j]? = some v ∧
      ActiveNode st crit v ∧ c.table.lookup ac.2 = some l ∧ l ∈ st.labels.getD v {}
  aboxDiffInds : ∀ ab ∈ p.diffInds,
    ∃ ja va jb vb,
      c.table.lookup (.nom ab.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
      c.table.lookup (.nom ab.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
      jb ∉ st.labels.getD va {}
  aboxNegObj : ∀ rab ∈ p.negObjAssertions,
    p.chains = [] ∧
    ∃ ja va jb vb ρ,
      c.table.lookup (.nom rab.2.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
      c.table.lookup (.nom rab.2.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
      c.table.lookupRole (rab.1, false) = some ρ ∧
      (∀ (jc u : Nat), st.nodeOf[jc]? = some u → ActiveNode st crit u → ja ∈ st.labels.getD u {} →
        ¬ (ρ ∈ st.loops.getD u {} ∧ jb ∈ st.labels.getD u {}) ∧
        ∀ e ∈ (st.out.getD u #[]).toList,
          ¬ (ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ jb ∈ st.labels.getD e.target {})) ∧
      (∀ (jd u : Nat), st.nodeOf[jd]? = some u → ActiveNode st crit u → jb ∈ st.labels.getD u {} →
        ∀ e ∈ (st.out.getD u #[]).toList,
          ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
             ja ∈ st.labels.getD e.target {}))

/-- Root condition for the tree unravelling at `v₀`: every existential label of `v₀` is witnessed
    by a self-loop or an outgoing edge (the root has no parent, so `PredSome` cannot be used there). -/
def RootSomeOk (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat) : Prop :=
  (∀ j ∈ st.labels.getD v₀ {}, ∀ ρ f, c.table.nodes.getD j .top = .some ρ f →
    (ρ ∈ st.loops.getD v₀ {} ∧ f ∈ st.labels.getD v₀ {}) ∨
    ∃ e ∈ (st.out.getD v₀ #[]).toList,
      ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∧
  (∀ j ∈ st.labels.getD v₀ {}, ∀ n ρ f, c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
    MinOld c st crit v₀ n ρ f)

/-- A node without active predecessors satisfies the root condition (`PredSome` / `PredMin` need an
    active parent). -/
theorem rootSomeOk_of_noActiveInn {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    (hno : ∀ ρ' u, (ρ', u) ∈ (st.inn.getD v₀ #[]).toList → ¬ ActiveNode st crit u) :
    RootSomeOk c st crit v₀ := by
  refine ⟨fun j hj ρ f hnd => ?_, fun j hj n ρ f hnd hn => ?_⟩
  · rcases hcl.someClosed v₀ hv₀ j hj ρ f hnd with hA | hB | ⟨_, ⟨ρ', u, hin, hu⟩, _⟩
    · exact .inl hA
    · exact .inr hB
    · exact absurd hu (hno ρ' u hin)
  · rcases hcl.minClosed v₀ hv₀ j hj n ρ f hnd hn with hold | ⟨⟨_, ⟨ρ', u, hin, hu⟩, _⟩, _⟩
    · exact hold
    · exact absurd hu (hno ρ' u hin)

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

private noncomputable def minNat {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_min_nat h)

private theorem minNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (minNat h) :=
  (Classical.choose_spec (exists_min_nat h)).1

private theorem minNat_le {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : P k) :
    minNat h ≤ k :=
  (Classical.choose_spec (exists_min_nat h)).2 k hk

private theorem nomCanon_exists (c : CoreTBox p) {st : State} {crit : Array Bool}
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
private def IsNomCand (c : CoreTBox p) (st : State) (crit : Array Bool) (j r : Nat) : Prop :=
  j < c.table.concepts.size ∧ (∃ a, c.concept j = .nom a true) ∧
  st.nodeOf[j]? = some r ∧ ActiveNode st crit r

private theorem canonNomStep_spec (c : CoreTBox p) {st : State} {crit : Array Bool}
    (acc : Option Nat) (j : Nat) :
    (canonNomStep c st crit acc j = acc ∧ ∀ r, ¬ IsNomCand c st crit j r) ∨
    (∃ r, IsNomCand c st crit j r ∧
      canonNomStep c st crit acc j = some (match acc with | none => r | some cur => min cur r)) := by
  unfold canonNomStep
  by_cases hj : j < c.table.concepts.size
  · simp only [hj, decide_true, ↓reduceIte]
    cases hc : c.concept j with
    | nom a pos =>
      cases pos with
      | false =>
        left; exact ⟨rfl, fun r ⟨_, ⟨a', h⟩, _, _⟩ => by rw [hc] at h; cases h⟩
      | true =>
        cases hno : st.nodeOf[j]? with
        | none =>
          left; exact ⟨rfl, fun r ⟨_, _, h, _⟩ => by rw [hno] at h; cases h⟩
        | some r =>
          by_cases hact : (decide (r < st.rep.size) && !crit.getD r false && !st.clashed.getD r false) = true
          · right
            simp only [hact, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hact
            exact ⟨r, ⟨hj, ⟨a, hc⟩, hno, hact.1.1, hact.1.2, hact.2⟩, rfl⟩
          · left
            simp only [hact, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, fun r' ⟨_, _, hno', hr'⟩ => ?_⟩
            have hrEq : r = r' := Option.some.inj (hno.symm.trans hno')
            subst hrEq
            apply hact
            simp [hr'.1, hr'.2.1, hr'.2.2]
    | _ =>
      left; exact ⟨rfl, fun r ⟨_, ⟨a', h⟩, _, _⟩ => by rw [hc] at h; cases h⟩
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    left; exact ⟨trivial, fun r ⟨h, _, _, _⟩ => hj h⟩

private theorem foldl_canonNomStep_spec (c : CoreTBox p) {st : State} {crit : Array Bool}
    (l : List Nat) (acc : Option Nat) :
    (l.foldl (canonNomStep c st crit) acc = none →
      acc = none ∧ ∀ j ∈ l, ∀ r, ¬ IsNomCand c st crit j r) ∧
    (∀ m, l.foldl (canonNomStep c st crit) acc = some m →
      (acc = some m ∨ ∃ j ∈ l, IsNomCand c st crit j m) ∧
      (∀ x, acc = some x → m ≤ x) ∧
      (∀ j ∈ l, ∀ r, IsNomCand c st crit j r → m ≤ r)) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun m h => ?_⟩
    exact ⟨.inl h, fun x hx => by rw [hx] at h; exact Nat.le_of_eq (Option.some.inj h).symm,
      fun _ hm => by cases hm⟩
  | cons j rest ih =>
    simp only [List.foldl_cons]
    rcases canonNomStep_spec c acc j with ⟨hstep, hnoc⟩ | ⟨r₀, hc₀, hstep⟩
    · rw [hstep]
      obtain ⟨hnone, hsome⟩ := ih acc
      refine ⟨fun h => ?_, fun m h => ?_⟩
      · obtain ⟨ha, hall⟩ := hnone h
        refine ⟨ha, fun j' hj' r hcand => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact hnoc r hcand
        · exact hall j' hmem r hcand
      · obtain ⟨hsrc, hleAcc, hleAll⟩ := hsome m h
        refine ⟨hsrc.elim .inl (fun ⟨j', hj', hc⟩ => .inr ⟨j', List.mem_cons_of_mem _ hj', hc⟩),
          hleAcc, fun j' hj' r hcand => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact absurd hcand (hnoc r)
        · exact hleAll j' hmem r hcand
    · rw [hstep]
      let acc' := match acc with | none => r₀ | some cur => min cur r₀
      obtain ⟨hnone, hsome⟩ := ih (some acc')
      refine ⟨(fun h => False.elim (by cases (hnone h).1)), fun m h => ?_⟩
      obtain ⟨hsrc, hleAcc', hleAll⟩ := hsome m h
      have hmLeAcc' : m ≤ acc' := hleAcc' acc' rfl
      refine ⟨?_, ?_, ?_⟩
      · rcases hsrc with hEq | ⟨j', hj', hc⟩
        · have hmEq : acc' = m := Option.some.inj hEq
          cases acc with
          | none =>
            simp only [acc'] at hmEq; subst hmEq
            exact .inr ⟨j, List.mem_cons_self .., hc₀⟩
          | some cur =>
            simp only [acc'] at hmEq
            by_cases hle : cur ≤ r₀
            · rw [Nat.min_eq_left hle] at hmEq; subst hmEq; exact .inl rfl
            · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at hmEq; subst hmEq
              exact .inr ⟨j, List.mem_cons_self .., hc₀⟩
        · exact .inr ⟨j', List.mem_cons_of_mem _ hj', hc⟩
      · intro x hx
        dsimp only [acc'] at hmLeAcc'
        rw [hx] at hmLeAcc'
        exact Nat.le_trans hmLeAcc' (Nat.min_le_left x r₀)
      · intro j' hj' r hcand
        rcases List.mem_cons.mp hj' with rfl | hmem
        · have hrEq : r = r₀ := Option.some.inj (hcand.2.2.1.symm.trans hc₀.2.2.1)
          subst hrEq
          cases acc with
          | none => exact hmLeAcc'
          | some cur => exact Nat.le_trans hmLeAcc' (Nat.min_le_right cur r)
        · exact hleAll j' hmem r hcand

theorem canonNom_eq_self_of_noNom (c : CoreTBox p) {st : State} {crit : Array Bool} {v : Nat}
    (hll : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hno : ¬ hasPosNom c st v) :
    canonNom c st crit v = v := by
  unfold canonNom
  rw [← Array.foldl_toList]
  cases hfold : (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none with
  | none => rfl
  | some m =>
    obtain ⟨hsrc, _, _⟩ := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).2 m hfold
    rcases hsrc with hnone | ⟨j, hj, hcand⟩
    · cases hnone
    · exact absurd ⟨j, (hll j).mp hj, hcand.1, hcand.2.1⟩ hno

theorem canonNom_spec_of_nomCoo (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    {v : Nat} (hv : ActiveNode st crit v) :
    let r := canonNom c st crit v
    ActiveNode st crit r ∧
    (hasPosNom c st v ↔ hasPosNom c st r) ∧
    (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}) ∧
    canonNom c st crit r = r := by
  have hndOf : ∀ j, j < c.table.concepts.size → ∀ a, c.concept j = .nom a true →
      c.table.nodes.getD j .top = .atom (.nom a true) := by
    intro j hjlt a hca
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hcj : c.table.concepts[j] = .nom a true := by
      simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hca
    rw [hcj] at hok
    cases hn : c.table.nodes[j] <;> simp [hn] at hok
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
    all_goals obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
  by_cases hnom : hasPosNom c st v
  · obtain ⟨j0, hj0, hj0lt, a0, hca0⟩ := hnom
    obtain ⟨r0, hno0, hr0Act, _⟩ := hcoo v hv j0 hj0 a0 (hndOf j0 hj0lt a0 hca0)
    have hfoldSome : ∃ m, (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none = some m := by
      cases hf : (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none with
      | some m => exact ⟨m, rfl⟩
      | none =>
        have hnoc := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).1 hf
        exact absurd ⟨hj0lt, ⟨a0, hca0⟩, hno0, hr0Act⟩ (hnoc.2 j0 ((hll v hv j0).mpr hj0) r0)
    obtain ⟨m, hm⟩ := hfoldSome
    have hcanEq : canonNom c st crit v = m := by
      unfold canonNom; rw [← Array.foldl_toList, hm]; rfl
    obtain ⟨hsrc, _, hmin⟩ := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).2 m hm
    rcases hsrc with hnone | ⟨jm, hjm, hcandM⟩
    · cases hnone
    · obtain ⟨am, hcam⟩ := hcandM.2.1
      have hjmLab : jm ∈ st.labels.getD v {} := (hll v hv jm).mp hjm
      obtain ⟨r', hno', hr'Act, hlabEq⟩ := hcoo v hv jm hjmLab am (hndOf jm hcandM.1 am hcam)
      have hmEqR : m = r' := Option.some.inj (hcandM.2.2.1.symm.trans hno')
      subst hmEqR
      have hnomM : hasPosNom c st m := ⟨jm, (hlabEq jm).mp hjmLab, hcandM.1, am, hcam⟩
      have hidem : canonNom c st crit m = m := by
        unfold canonNom; rw [← Array.foldl_toList]
        cases hfm : (st.labelList.getD m #[]).toList.foldl (canonNomStep c st crit) none with
        | none =>
          have hnoc := (foldl_canonNomStep_spec c (st.labelList.getD m #[]).toList none).1 hfm
          exact absurd hcandM (hnoc.2 jm ((hll m hr'Act jm).mpr ((hlabEq jm).mp hjmLab)) m)
        | some m2 =>
          obtain ⟨hsrc2, _, hmin2⟩ := (foldl_canonNomStep_spec c (st.labelList.getD m #[]).toList none).2 m2 hfm
          rcases hsrc2 with hnone | ⟨j2, hj2, hcand2⟩
          · cases hnone
          · have hle1 : m ≤ m2 := hmin j2 ((hll v hv j2).mpr ((hlabEq j2).mpr ((hll m hr'Act j2).mp hj2))) m2 hcand2
            have hle2 : m2 ≤ m := hmin2 jm ((hll m hr'Act jm).mpr ((hlabEq jm).mp hjmLab)) m hcandM
            exact Nat.le_antisymm hle2 hle1
      rw [hcanEq]
      exact ⟨hr'Act, ⟨fun _ => hnomM, fun _ => ⟨j0, hj0, hj0lt, a0, hca0⟩⟩, hlabEq, hidem⟩
  · have hcanEq : canonNom c st crit v = v := canonNom_eq_self_of_noNom c (hll v hv) hnom
    rw [hcanEq]
    exact ⟨hv, Iff.rfl, fun _ => Iff.rfl, hcanEq⟩

theorem canonNom_eq_nomCanon (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    canonNom c st crit v = nomCanon c st crit v hcl hv hnom := by
  unfold canonNom nomCanon
  rw [← Array.foldl_toList]
  have hspec := minNat_spec (nomCanon_exists c hcl hv hnom)
  obtain ⟨j0, hj0, hj0lt, ha0, hno0, hr0Act⟩ := hspec
  cases hf : (st.labelList.getD v #[]).toList.foldl (canonNomStep c st crit) none with
  | none =>
    have hnoc := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).1 hf
    exact absurd ⟨hj0lt, ha0, hno0, hr0Act⟩ (hnoc.2 j0 ((hcl.labelListIff v hv j0).mpr hj0) _)
  | some m =>
    obtain ⟨hsrc, _, hmin⟩ := (foldl_canonNomStep_spec c (st.labelList.getD v #[]).toList none).2 m hf
    rcases hsrc with hnone | ⟨jm, hjm, hcandM⟩
    · cases hnone
    · apply Nat.le_antisymm
      · exact hmin j0 ((hcl.labelListIff v hv j0).mpr hj0) _ ⟨hj0lt, ha0, hno0, hr0Act⟩
      · exact minNat_le (nomCanon_exists c hcl hv hnom)
          ⟨jm, (hcl.labelListIff v hv jm).mp hjm, hcandM.1, hcandM.2.1, hcandM.2.2.1, hcandM.2.2.2⟩

/-- Bridge lemma: an old-style `AutoAllClosed` witness (blocking nominals at non-dead-end states)
    yields a new nominal-collapsed `AutoAllClosed` witness. -/
theorem autoAllClosed_of_noNom (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} (hcert : RoleAutoCert c auto)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    {v ρ' g : Nat} (hv : ActiveNode st crit v) (hρ' : ρ' < c.table.roles.size)
    (R : Nat → Nat → Prop)
    (hstart : R v (auto.init.getD ρ' 0))
    (hnoNom : ∀ u q, R u q → hasPosNom c st u → (auto.stepList.getD q #[]).isEmpty = true)
    (hacc : ∀ u q, R u q → auto.nullable.getD q false = true → g ∈ st.labels.getD u {})
    (hstep : ∀ u q, R u q → ∀ fwd a u', ActiveNode st crit u' → GraphStep c st u fwd a u' →
      ∀ q', (auto.step.getD q {})[a]? = some q' → R u' q') :
    AutoAllClosed c st crit auto v ρ' g := by
  refine ⟨fun u q => q < auto.numStates ∧
    ((u = canonNom c st crit v ∧ R v q) ∨
     (R u q ∧ canonNom c st crit u = u) ∨
     (∃ w, ActiveNode st crit w ∧ canonNom c st crit w = u ∧ hasPosNom c st w ∧ R w q)),
    ⟨hcert.wf.initLt ρ' hρ', .inl ⟨rfl, hstart⟩⟩, ?_, ?_⟩
  · intro u q ⟨_, hR⟩ hnull
    rcases hR with ⟨rfl, hRv⟩ | ⟨hRu, _⟩ | ⟨w, hwAct, rfl, _, hRw⟩
    · exact ((canonNom_spec_of_nomCoo c hll hcoo hv).2.2.1 g).mp (hacc v q hRv hnull)
    · exact hacc u q hRu hnull
    · exact ((canonNom_spec_of_nomCoo c hll hcoo hwAct).2.2.1 g).mp (hacc w q hRw hnull)
  · intro u q ⟨hqlt, hR⟩ a u' hu'Act hu'Can hgs q' hstq
    obtain ⟨hlist, hq'lt⟩ := hcert.wf.stepMemList q hqlt a q' hstq
    have hne : (auto.stepList.getD q #[]).isEmpty = false := by
      cases hemp : (auto.stepList.getD q #[]).isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at hlist; simp at hlist
    have ⟨hRu, hnoNomU⟩ : R u q ∧ ¬ hasPosNom c st u := by
      rcases hR with ⟨rfl, hRv⟩ | ⟨hRu, _⟩ | ⟨w, _, _, hnomW, hRw⟩
      · have hnoV : ¬ hasPosNom c st v := fun hnom => by
          rw [hnoNom v q hRv hnom] at hne; cases hne
        have hcanV : canonNom c st crit v = v := canonNom_eq_self_of_noNom c (hll v hv) hnoV
        rw [hcanV]; exact ⟨hRv, hnoV⟩
      · exact ⟨hRu, fun hnom => by rw [hnoNom u q hRu hnom] at hne; cases hne⟩
      · exact absurd (hnoNom w q hRw hnomW) (by rw [hne]; decide)
    refine ⟨hq'lt, ?_⟩
    rcases hgs with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
    · exact .inr (.inl ⟨hstep u' q hRu false a u' hu'Act (.inr (.inr ⟨rfl, rfl, hlo⟩)) q' hstq, hu'Can⟩)
    · have hRt := hstep u q hRu true e.role e.target htAct (.inl ⟨rfl, e, he, rfl, rfl⟩) q' hstq
      by_cases hnomT : hasPosNom c st e.target
      · exact .inr (.inr ⟨e.target, htAct, rfl, hnomT, hRt⟩)
      · have hcanT : canonNom c st crit e.target = e.target :=
          canonNom_eq_self_of_noNom c (hll e.target htAct) hnomT
        rw [hcanT]; exact .inr (.inl ⟨hRt, hcanT⟩)
    · have hnoW : ¬ hasPosNom c st w := fun hnomW => by
        have hnomU := (canonNom_spec_of_nomCoo c hll hcoo hwAct).2.1.mp hnomW
        rw [hwCan] at hnomU; exact hnoNomU hnomU
      have hwEq : w = u := (canonNom_eq_self_of_noNom c (hll w hwAct) hnoW).symm.trans hwCan
      subst hwEq
      exact .inr (.inl ⟨hstep w q hRu false _ u' hu'Act (.inr (.inl ⟨rfl, ρ_in, hin, rfl⟩)) q' hstq, hu'Can⟩)

/-- Bridge lemma: an old-style `AutoExistClosed` witness (marking nominals bad at non-dead-end states)
    yields a new nominal-collapsed `AutoExistClosed` witness. -/
theorem autoExistClosed_of_noNom (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} (hcert : RoleAutoCert c auto)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    {v r f : Nat} (hv : ActiveNode st crit v) (hr : r < c.table.roles.size)
    (B : Nat → Nat → Prop)
    (hnotB : ¬ B v (auto.init.getD r 0))
    (hnomB : ∀ u q, ActiveNode st crit u → AutoReach auto (auto.init.getD r 0) q →
      hasPosNom c st u → (auto.stepList.getD q #[]).isEmpty = false → B u q)
    (haccB : ∀ u q, ActiveNode st crit u → AutoReach auto (auto.init.getD r 0) q →
      auto.nullable.getD q false = true → f ∈ st.labels.getD u {} → B u q)
    (hstepB : ∀ u u' a q q', ActiveNode st crit u → ActiveNode st crit u' →
      AutoReach auto (auto.init.getD r 0) q →
      RevGraphStep c st u' a u → (auto.step.getD q {})[a]? = some q' →
      B u' q' → B u q) :
    AutoExistClosed c st crit auto v r f := by
  have hreachLt : ∀ q, AutoReach auto (auto.init.getD r 0) q → q < auto.numStates := by
    intro q hqr
    induction hqr with
    | refl => exact hcert.wf.initLt r hr
    | step _ hst ih => exact (hcert.wf.stepMemList _ ih _ _ hst).2
  let B' : Nat → Nat → Prop := fun u q =>
    if (auto.stepList.getD q #[]).isEmpty then
      auto.nullable.getD q false = true ∧ f ∈ st.labels.getD u {}
    else B u q
  have hq0Ne : (auto.stepList.getD (auto.init.getD r 0) #[]).isEmpty = false := by
    have hsingle := hcert.single r hr
    cases hsingle with
    | @cons _ _ q' _ hstA _ =>
      obtain ⟨hlist, _⟩ := hcert.wf.stepMemList _ (hcert.wf.initLt r hr) r q' hstA
      cases hemp : (auto.stepList.getD (auto.init.getD r 0) #[]).isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at hlist; simp at hlist
  have hnoNomV : ¬ hasPosNom c st v := fun hnom =>
    hnotB (hnomB v (auto.init.getD r 0) hv (.refl _) hnom hq0Ne)
  refine ⟨B', ?_, ?_, ?_⟩
  · rw [canonNom_eq_self_of_noNom c (hll v hv) hnoNomV]
    simp only [B', hq0Ne, Bool.false_eq_true, ↓reduceIte]
    exact hnotB
  · intro u q hu _ hqr hnull hfU
    simp only [B']
    split
    · exact ⟨hnull, hfU⟩
    · exact haccB u q hu hqr hnull hfU
  · intro u u' a q q' hu _ hu' _ hqr hrev hst hB'
    have hqlt := hreachLt q hqr
    obtain ⟨hlist, _⟩ := hcert.wf.stepMemList q hqlt a q' hst
    have hqNe : (auto.stepList.getD q #[]).isEmpty = false := by
      cases hemp : (auto.stepList.getD q #[]).isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at hlist; simp at hlist
    simp only [B', hqNe, Bool.false_eq_true, ↓reduceIte]
    by_cases hnomU : hasPosNom c st u
    · exact hnomB u q hu hqr hnomU hqNe
    · have hqr' : AutoReach auto (auto.init.getD r 0) q' := .step hqr hst
      have hBu' : B u' q' := by
        simp only [B'] at hB'
        split at hB'
        · exact haccB u' q' hu' hqr' hB'.1 hB'.2
        · exact hB'
      rcases hrev with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, htCan, rfl⟩
      · exact hstepB u u a q q' hu hu' hqr (.inr (.inr ⟨rfl, hlo⟩)) hst hBu'
      · have hBw : B w q' := by
          by_cases hnomW : hasPosNom c st w
          · cases hemp' : (auto.stepList.getD q' #[]).isEmpty with
            | false => exact hnomB w q' hwAct hqr' hnomW hemp'
            | true =>
              simp only [B', hemp', ↓reduceIte] at hB'
              have hlabEq := (canonNom_spec_of_nomCoo c hll hcoo hwAct).2.2.1 f
              rw [hwCan] at hlabEq
              exact haccB w q' hwAct hqr' hB'.1 (hlabEq.mpr hB'.2)
          · have hwEq : w = u' := (canonNom_eq_self_of_noNom c (hll w hwAct) hnomW).symm.trans hwCan
            subst hwEq; exact hBu'
        exact hstepB u w a q q' hu hwAct hqr (.inl hin) hst hBw
      · have hnoT : ¬ hasPosNom c st e.target := fun hnomT => by
          have hnomU' := (canonNom_spec_of_nomCoo c hll hcoo htAct).2.1.mp hnomT
          rw [htCan] at hnomU'; exact hnomU hnomU'
        have htEq : e.target = u := (canonNom_eq_self_of_noNom c (hll e.target htAct) hnoT).symm.trans htCan
        exact hstepB u u' (c.index.inverse.getD e.role e.role) q q' hu hu' hqr
          (.inr (.inl ⟨e, he, htEq, rfl⟩)) hst hBu'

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

theorem ValidObj.hasPosNom_iff {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : RawObj} (hx : ValidObj c st crit v₀ hcl x) :
    hasPosNom c st (rawProj v₀ x) ↔ ∃ r, x = .nom r := by
  cases hx with
  | root _ hno => exact ⟨fun h => absurd h hno, fun ⟨_, heq⟩ => by cases heq⟩
  | nom r _ hnom _ => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => hnom⟩
  | child _ hno _ => exact ⟨fun h => absurd h hno, fun ⟨_, heq⟩ => by cases heq⟩

theorem ValidObj.canonNom_eq {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : RawObj} (hx : ValidObj c st crit v₀ hcl x) :
    canonNom c st crit (rawProj v₀ x) = rawProj v₀ x := by
  cases hx with
  | root hact hno => exact canonNom_eq_self_of_noNom c (hcl.labelListIff _ hact) hno
  | nom r hr hnom hcan => exact (canonNom_eq_nomCanon c hcl hr hnom).trans hcan
  | child hp hno hedge =>
    obtain ⟨e, he, _, rfl, _⟩ := hedge
    exact canonNom_eq_self_of_noNom c (hcl.labelListIff _ (hcl.activeOut _ hp.active e he)) hno

theorem objProj_canonNom {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (x : UnravelObj c st crit v₀ hcl) :
    canonNom c st crit (objProj x) = objProj x :=
  x.2.canonNom_eq

/-- Canonical root element corresponding to `v₀` in `UnravelObj`. -/
noncomputable def rootObj (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) : UnravelObj c st crit v₀ hcl := by
  classical
  by_cases hnom : hasPosNom c st v₀
  · exact ⟨.nom (nomCanon c st crit v₀ hcl hv₀ hnom),
      .nom _ (nomCanon_spec c hcl hv₀ hnom).1 (nomCanon_spec c hcl hv₀ hnom).2.1
        (nomCanon_idem c hcl hv₀ hnom)⟩
  · exact ⟨.root, .root hv₀ hnom⟩

theorem rootObj_labels_iff (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀) (k : Nat) :
    k ∈ st.labels.getD (objProj (rootObj c st crit v₀ hcl hv₀)) {} ↔ k ∈ st.labels.getD v₀ {} := by
  classical
  unfold rootObj objProj
  by_cases hnom : hasPosNom c st v₀
  · simp only [hnom, ↓reduceDIte, rawProj]
    exact (nomCanon_spec c hcl hv₀ hnom).2.2 k |>.symm
  · simp only [hnom, ↓reduceDIte, rawProj]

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

/-! ### 4. `ClosedRel`, universal propagation, and role characteristics -/

private theorem flipWord_length (w : List Sabrina.ALC.OrientedRole) :
    (RoleChains.TransitivePaths.flipWord w).length = w.length := by
  simp [RoleChains.TransitivePaths.flipWord]

private theorem flipWord_flipWord (w : List Sabrina.ALC.OrientedRole) :
    RoleChains.TransitivePaths.flipWord (RoleChains.TransitivePaths.flipWord w) = w := by
  unfold RoleChains.TransitivePaths.flipWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : Sabrina.ALC.converse ∘ Sabrina.ALC.converse = id := by
    funext r; rcases r with ⟨_, _ | _⟩ <;> rfl
  simp [hcomp]

private theorem mem_flipWord {w : List Sabrina.ALC.OrientedRole} {r : Sabrina.ALC.OrientedRole} :
    r ∈ RoleChains.TransitivePaths.flipWord w ↔ flipRole r ∈ w := by
  simp only [RoleChains.TransitivePaths.flipWord, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have : flipRole (Sabrina.ALC.converse a) = a := flipRole_flip a
    rwa [this]
  · intro h
    exact ⟨flipRole r, h, flipRole_flip r⟩

private theorem flipWord_cons (r : Sabrina.ALC.OrientedRole) (rs : List Sabrina.ALC.OrientedRole) :
    RoleChains.TransitivePaths.flipWord (r :: rs) =
      RoleChains.TransitivePaths.flipWord rs ++ [flipRole r] := by
  simp [RoleChains.TransitivePaths.flipWord, Sabrina.ALC.converse]

private theorem relPath_mono {α : Type} {R₁ R₂ : Sabrina.ALC.OrientedRole → α → α → Prop}
    (hmono : ∀ r x y, R₁ r x y → R₂ r x y) :
    ∀ {w x y}, relPath R₁ w x y → relPath R₂ w x y
  | [], _, _, h => h
  | _ :: _, _, _, ⟨z, hz, hrest⟩ => ⟨z, hmono _ _ _ hz, relPath_mono hmono hrest⟩

private theorem relPath_append {α : Type} {R : Sabrina.ALC.OrientedRole → α → α → Prop} :
    ∀ {w₁ w₂ x y z}, relPath R w₁ x y → relPath R w₂ y z → relPath R (w₁ ++ w₂) x z
  | [], _, _, _, _, rfl, h2 => h2
  | _ :: _, _, _, _, _, ⟨u, hu, hrest⟩, h2 => ⟨u, hu, relPath_append hrest h2⟩

private theorem relPath_flip {α : Type} {R : Sabrina.ALC.OrientedRole → α → α → Prop}
    (hsym : ∀ r x y, R r x y → R (flipRole r) y x) :
    ∀ {w x y}, relPath R w x y → relPath R (RoleChains.TransitivePaths.flipWord w) y x
  | [], _, _, rfl => rfl
  | r :: rs, _, _, ⟨z, hz, hrest⟩ => by
    rw [flipWord_cons]
    exact relPath_append (relPath_flip hsym hrest) ⟨_, hsym r _ _ hz, rfl⟩

private theorem relPath_exists_step_bound {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} :
    ∀ {w x y}, relPath (ClosedRel c st crit v₀ hcl) w x y →
      ∃ N, relPath (ClosedRelStep c st crit v₀ hcl N) w x y := by
  have hstepMono : ∀ {m n r x y}, m ≤ n →
      ClosedRelStep c st crit v₀ hcl m r x y → ClosedRelStep c st crit v₀ hcl n r x y := by
    intro m n r x y hle h
    induction hle with
    | refl => exact h
    | step _ ih => exact .inl ih
  intro w
  induction w with
  | nil => intro x y h; exact ⟨0, h⟩
  | cons r rs ih =>
    intro x y ⟨z, ⟨n₁, h1⟩, hrest⟩
    obtain ⟨n₂, h2⟩ := ih hrest
    refine ⟨max n₁ n₂, z, hstepMono (Nat.le_max_left ..) h1, ?_⟩
    exact relPath_mono (fun _ _ _ h => hstepMono (Nat.le_max_right ..) h) h2

theorem ClosedRelStep.mono {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {m n : Nat} (hle : m ≤ n)
    {r : Sabrina.ALC.OrientedRole} {x y : UnravelObj c st crit v₀ hcl}
    (h : ClosedRelStep c st crit v₀ hcl m r x y) :
    ClosedRelStep c st crit v₀ hcl n r x y := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem ClosedRel.base {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r x y}
    (h : rawRel c st crit v₀ hcl r x y) : ClosedRel c st crit v₀ hcl r x y :=
  ⟨0, h⟩

theorem ClosedRel.symm {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r x y}
    (h : ClosedRel c st crit v₀ hcl r x y) : ClosedRel c st crit v₀ hcl (flipRole r) y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, .inr (.inl (by simpa [flipRole_flip] using hn))⟩

theorem ClosedRel.symm_iff {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r x y} :
    ClosedRel c st crit v₀ hcl r x y ↔ ClosedRel c st crit v₀ hcl (flipRole r) y x :=
  ⟨ClosedRel.symm, fun h => by simpa [flipRole_flip] using h.symm⟩

theorem ClosedRel.rule {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r₁ r₂ x y}
    (hmem : (r₁, r₂) ∈ p.rules) (h : ClosedRel c st crit v₀ hcl r₁ x y) :
    ClosedRel c st crit v₀ hcl r₂ x y := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, .inr (.inr (.inl ⟨r₁, hmem, hn⟩))⟩

theorem ClosedRel.chain {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {ch x y}
    (hmem : ch ∈ p.chains) (hp : relPath (ClosedRel c st crit v₀ hcl) ch.body x y) :
    ClosedRel c st crit v₀ hcl (ch.head, false) x y := by
  obtain ⟨N, hN⟩ := relPath_exists_step_bound hp
  exact ⟨N + 1, .inr (.inr (.inr ⟨ch, hmem, rfl, hN⟩))⟩

theorem ClosedRel.of_roleSubStar {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r₁ r₂ x y}
    (hsub : RoleSubStar p r₁ r₂) (h : ClosedRel c st crit v₀ hcl r₁ x y) :
    ClosedRel c st crit v₀ hcl r₂ x y := by
  induction hsub with
  | refl => exact h
  | step _ hmem ih => exact .rule hmem ih
  | stepConv _ hmem ih =>
    have h1 := ClosedRel.rule hmem ih.symm
    simpa [flipRole_flip] using h1.symm

theorem rawRel_symm {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r : Sabrina.ALC.OrientedRole}
    {x y : UnravelObj c st crit v₀ hcl}
    (h : rawRel c st crit v₀ hcl r x y) :
    rawRel c st crit v₀ hcl (flipRole r) y x := by
  rcases h with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, hk, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, hk, hcr⟩ | ⟨rnom, hy, e, he, hnom, hcr⟩ |
    ⟨rnom, hx, e, he, hnom, hcr⟩
  · left
    refine ⟨rfl, c.index.inverse.getD ρ ρ, hcl.loopsInvClosed _ x.2.active ρ hρ, ?_⟩
    have hinv := (c.index_inverse_sound (hcl.loopsWf _ x.2.active ρ hρ)).2
    change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at hinv
    rw [hinv, hcr]
  · right; right; left
    exact ⟨g, k, w, hy, e, he, hg, hk, by rw [flipRole_flip, hcr]⟩
  · right; left
    exact ⟨g, k, u, hx, e, he, hg, hk, hcr⟩
  · right; right; right; right
    exact ⟨rnom, hy, e, he, hnom, by rw [flipRole_flip, hcr]⟩
  · right; right; right; left
    exact ⟨rnom, hx, e, he, hnom, hcr⟩

theorem holdsOriented_unravel_iff {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {r : Sabrina.ALC.OrientedRole} (hcore : isCoreObjPropIRI r.1 = true)
    (x y : UnravelObj c st crit v₀ hcl) :
    holdsOriented (unravelInterp c st crit v₀ hcl hv₀) r x y ↔
      ClosedRel c st crit v₀ hcl r x y := by
  have ⟨hnt, hnb⟩ : r.1 ≠ topObjectProperty ∧ r.1 ≠ bottomObjectProperty := by
    unfold isCoreObjPropIRI at hcore
    simp only [Bool.and_eq_true, bne_iff_ne] at hcore
    exact hcore
  rcases r with ⟨name, _ | _⟩
  · simp [holdsOriented, unravelInterp, hnt, hnb]
  · simp only [holdsOriented, unravelInterp, hnt, hnb, ↓reduceIte]
    exact ClosedRel.symm_iff

theorem closedRel_of_not_affected {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {r : Sabrina.ALC.OrientedRole}
    (hna : ¬ AffectedRole p r) {x y : UnravelObj c st crit v₀ hcl}
    (h : ClosedRel c st crit v₀ hcl r x y) :
    ∃ r₀, rawRel c st crit v₀ hcl r₀ x y ∧ RoleSubStar p r₀ r := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing r x y with
  | zero => exact ⟨r, hn, .refl r⟩
  | succ n ih =>
    rcases hn with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch, hch, rfl, _⟩
    · exact ih hna h1
    · have hna' : ¬ AffectedRole p (flipRole r) := fun ha => hna (by simpa [flipRole_flip] using ha.flip)
      obtain ⟨r₀, hraw, hsub⟩ := ih hna' h2
      exact ⟨flipRole r₀, rawRel_symm hraw, by simpa [flipRole_flip] using hsub.flip⟩
    · have hna₁ : ¬ AffectedRole p r₁ := fun ha => hna (ha.of_sub (.step (.refl _) hmem))
      obtain ⟨r₀, hraw, hsub⟩ := ih hna₁ h3
      exact ⟨r₀, hraw, .step hsub hmem⟩
    · exact absurd ⟨ch, hch, .inl (.refl _)⟩ hna

theorem closedRel_has_raw_step {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : Sabrina.ALC.OrientedRole} {x y : UnravelObj c st crit v₀ hcl}
    (h : ClosedRel c st crit v₀ hcl r x y) :
    ∃ r' z, rawRel c st crit v₀ hcl r' x z := by
  suffices hall : ∀ n r x y, ClosedRelStep c st crit v₀ hcl n r x y →
      (∃ r' z, rawRel c st crit v₀ hcl r' x z) ∧ (∃ r' z, rawRel c st crit v₀ hcl r' y z) by
    obtain ⟨n, hn⟩ := h
    exact (hall n r x y hn).1
  intro n
  induction n with
  | zero =>
    intro r x y hraw
    exact ⟨⟨r, y, hraw⟩, ⟨flipRole r, x, rawRel_symm hraw⟩⟩
  | succ n ih =>
    intro r x y hstep
    rcases hstep with h1 | h2 | ⟨r₁, _, h3⟩ | ⟨ch, hch, _, hpath⟩
    · exact ih _ _ _ h1
    · exact ⟨(ih _ _ _ h2).2, (ih _ _ _ h2).1⟩
    · exact ih _ _ _ h3
    · have hlen := hcore.chainsGe2 ch hch
      cases hbody : ch.body with
      | nil => rw [hbody] at hlen; simp at hlen
      | cons a rest =>
        rw [hbody] at hpath
        obtain ⟨z, hz, hrest⟩ := hpath
        refine ⟨(ih a x z hz).1, ?_⟩
        -- Also get raw step from `y` by walking to the last step of `rest`
        have hlast : ∀ (w : List Sabrina.ALC.OrientedRole) (u v : UnravelObj c st crit v₀ hcl),
            w ≠ [] → relPath (ClosedRelStep c st crit v₀ hcl n) w u v →
            ∃ r' z', rawRel c st crit v₀ hcl r' v z' := by
          intro w
          induction w with
          | nil => intro _ _ hne; exact absurd rfl hne
          | cons b bs ihbs =>
            intro u v _ ⟨w₁, hw₁, hbs⟩
            cases bs with
            | nil =>
              cases hbs
              exact (ih b u v hw₁).2
            | cons b' bs' => exact ihbs w₁ v (by simp) hbs
        exact hlast (a :: rest) x y (by simp) ⟨z, hz, hrest⟩

private theorem rawRel_child_target_eq {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {g k w : Nat}
    (hy : y.val = .child x.val g k w)
    {e : WitnessEdge} (he : e ∈ (st.out.getD (objProj x) #[]).toList) (hg : e.group = g) :
    e.target = objProj y := by
  have hyVal := y.2
  rw [hy] at hyVal
  cases hyVal with
  | child _ _ hedge =>
    obtain ⟨e₀, he₀, hg₀, ht₀, _⟩ := hedge
    have heq := hcl.groupTargetEq _ x.2.active e he e₀ he₀ (hg.trans hg₀.symm)
    simp only [objProj, hy, rawProj]
    exact heq.trans ht₀

private theorem rawRel_no_incident_false {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hempty : ∀ w, ActiveNode st crit w →
      (∀ k, k ∈ st.labels.getD w {} ↔ k ∈ st.labels.getD (objProj x) {}) →
      st.out.getD w #[] = #[] ∧ st.inn.getD w #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD w {})
    (hraw : rawRel c st crit v₀ hcl r x y) : False := by
  have hx0 := hempty (objProj x) x.2.active (fun _ => Iff.rfl)
  rcases hraw with ⟨rfl, ρ, hρ, _⟩ | ⟨g, k, w, _, e, he, _, _, _⟩ |
    ⟨g, k, u, hx, e, he, hg, _, _⟩ | ⟨rnom, _, e, he, _, _⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
  · exact hx0.2.2 ρ hρ
  · rw [hx0.1] at he; simp at he
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hinn := (hcl.outWf _ y.2.active e he).2.2.2.1
    rw [ht, hx0.2.1] at hinn; simp at hinn
  · rw [hx0.1] at he; simp at he
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hsp := nomCanon_spec c hcl hwAct hnom
    have hlabEq : ∀ k, k ∈ st.labels.getD e.target {} ↔ k ∈ st.labels.getD (objProj x) {} := by
      intro k
      have h1 := hsp.2.2 k
      simp only [objProj, hx, rawProj, ← hcanon]
      exact h1
    have hwEmpty := hempty e.target hwAct hlabEq
    have hinn := (hcl.outWf _ y.2.active e he).2.2.2.1
    rw [hwEmpty.2.1] at hinn; simp at hinn

private theorem rawRel_to_graphStep {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hnoX : ¬ hasPosNom c st (objProj x))
    (hraw : rawRel c st crit v₀ hcl r x y) :
    (∃ fwd ρ, GraphStep c st (objProj x) fwd ρ (objProj y) ∧ c.role ρ = r) ∨
    (∃ ρ w, GraphStep c st (objProj x) true ρ w ∧ hasPosNom c st w ∧ c.role ρ = r) := by
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, _⟩, hcr⟩ |
    ⟨rnom, hx, _, _, _, _⟩
  · exact .inl ⟨false, ρ, .inr (.inr ⟨rfl, rfl, hρ⟩), hcr⟩
  · have ht := rawRel_child_target_eq hy he hg
    exact .inl ⟨true, e.role, .inl ⟨rfl, e, he, rfl, ht⟩, hcr⟩
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have hinn := hwf.2.2.2.1
    rw [ht] at hinn
    have hinv := (c.index_inverse_sound hwf.2.1).2
    refine .inl ⟨false, c.index.inverse.getD e.role e.role, .inr (.inl ⟨rfl, e.role, hinn, rfl⟩), ?_⟩
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at hinv
    rw [hinv, hcr, flipRole_flip]
  · exact .inr ⟨e.role, e.target, .inl ⟨rfl, e, he, rfl, rfl⟩, hnom, hcr⟩
  · exact absurd ((x.2.hasPosNom_iff).mpr ⟨rnom, hx⟩) hnoX

private theorem labeledAlternative_of_mem {t : Table} {lab : Std.HashSet Nat} {fuel k : Nat}
    (hk : k ∈ lab) : labeledAlternative t lab fuel k = true := by
  cases fuel with
  | zero => exact Std.HashSet.contains_iff_mem.mpr hk
  | succ f =>
    unfold labeledAlternative
    rw [Std.HashSet.contains_iff_mem.mpr hk]; rfl

private theorem labeledAlternative_eq_of_mem_iff {t : Table} {s₁ s₂ : Std.HashSet Nat}
    (hiff : ∀ k, k ∈ s₁ ↔ k ∈ s₂) :
    ∀ fuel k, labeledAlternative t s₁ fuel k = labeledAlternative t s₂ fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k; unfold labeledAlternative
    exact Bool.eq_iff_iff.mpr (by rw [Std.HashSet.contains_iff_mem, Std.HashSet.contains_iff_mem]; exact hiff k)
  | succ f ih =>
    intro k; unfold labeledAlternative
    have hc : s₁.contains k = s₂.contains k :=
      Bool.eq_iff_iff.mpr (by rw [Std.HashSet.contains_iff_mem, Std.HashSet.contains_iff_mem]; exact hiff k)
    rw [hc]
    cases t.nodes[k]? with
    | some nd =>
      cases nd with
      | disj l r => simp only [ih l, ih r]
      | _ => rfl
    | none => rfl

private theorem all_of_rawRel_roleSubStar {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {x y : UnravelObj c st crit v₀ hcl} {j ρ' g : Nat}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .all ρ' g)
    {r₀ : Sabrina.ALC.OrientedRole}
    (hraw : rawRel c st crit v₀ hcl r₀ x y)
    (hsub : RoleSubStar p r₀ (c.role ρ')) :
    labeledAlternative c.table (st.labels.getD (objProj y) {}) c.table.nodes.size g = true := by
  have hρ'lt : ρ' < c.table.roles.size := by
    have hjlt := hcl.labelInBounds _ x.2.active j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .all ρ' g := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    obtain ⟨_, rr, _, hrr, _, _⟩ := hok
    exact Table.lt_of_getElem? hrr
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨grp, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨grp, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, hcr⟩
  · have hρlt := hcl.loopsWf _ x.2.active ρ hρ
    have hsup := superRoles_of_roleSubStar c hcore.canon hρlt hρ'lt (hcr.symm ▸ hsub)
    exact labeledAlternative_of_mem
      (hcl.allClosedLoop _ x.2.active j hj ρ' g hnd (hcl.loopsUpClosed _ x.2.active ρ hρ ρ' hsup))
  · have ht := rawRel_child_target_eq hy he hg
    have hwf := hcl.outWf _ x.2.active e he
    have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρ'lt (hcr.symm ▸ hsub)
    have hmem := hcl.allClosedOut _ x.2.active j hj ρ' g hnd e he hsup
    rwa [ht] at hmem
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have hinn := hwf.2.2.2.1
    rw [ht] at hinn
    have hinv := c.index_inverse_sound hwf.2.1
    have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
      have h2 := hinv.2
      change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
      rw [h2, hcr, flipRole_flip]
    have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρ'lt (hinvRole.symm ▸ hsub)
    exact labeledAlternative_of_mem (hcl.allClosedInn _ x.2.active j hj ρ' g hnd e.role (objProj y) hinn hsup)
  · have hwf := hcl.outWf _ x.2.active e he
    have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρ'lt (hcr.symm ▸ hsub)
    have hmem := hcl.allClosedOut _ x.2.active j hj ρ' g hnd e he hsup
    have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnom
    simp only [objProj, hy, rawProj, ← hcanon]
    rw [← labeledAlternative_eq_of_mem_iff hsp.2.2]
    exact hmem
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hwf := hcl.outWf _ y.2.active e he
    have hsp := nomCanon_spec c hcl hwAct hnom
    have hjW : j ∈ st.labels.getD e.target {} := by
      simp only [objProj, hx, rawProj, ← hcanon] at hj
      exact (hsp.2.2 j).mpr hj
    have hinv := c.index_inverse_sound hwf.2.1
    have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
      have h2 := hinv.2
      change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
      rw [h2, hcr, flipRole_flip]
    have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρ'lt (hinvRole.symm ▸ hsub)
    exact labeledAlternative_of_mem (hcl.allClosedInn _ hwAct j hjW ρ' g hnd e.role (objProj y) hwf.2.2.2.1 hsup)

private theorem closedRel_of_trans_only {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {ch : RoleChains.Chain}
    (hbody : ch.body = [(ch.head, false), (ch.head, false)])
    (huniq : ∀ ch' ∈ p.chains, ch' ≠ ch →
      ¬ RoleSubStar p (ch'.head, false) (ch.head, false) ∧
      ¬ RoleSubStar p (ch'.head, true) (ch.head, false)) :
    ∀ n (b : Bool) r x y,
      RoleSubStar p r (ch.head, b) →
      ClosedRelStep c st crit v₀ hcl n r x y →
      (∃ r₀, rawRel c st crit v₀ hcl r₀ x y ∧ RoleSubStar p r₀ r) ∨
      (∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
        (∀ r' ∈ w, RoleSubStar p r' (ch.head, b)) ∧
        relPath (rawRel c st crit v₀ hcl) w x y) := by
  intro n
  induction n with
  | zero =>
    intro b r x y _ hraw
    exact .inl ⟨r, hraw, .refl r⟩
  | succ n ih =>
    intro b r x y hsub hstep
    rcases hstep with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch', hch', rfl, hpath⟩
    · exact ih b r x y hsub h1
    · have hsub' : RoleSubStar p (flipRole r) (ch.head, !b) := hsub.flip
      rcases ih (!b) (flipRole r) y x hsub' h2 with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
      · exact .inl ⟨flipRole r₀, rawRel_symm hraw, by simpa [flipRole_flip] using hs.flip⟩
      · refine .inr ⟨RoleChains.TransitivePaths.flipWord w, by rw [flipWord_length]; exact hlen, ?_,
          relPath_flip (fun _ _ _ => rawRel_symm) hp⟩
        intro r' hr'
        have hf := hw (flipRole r') (mem_flipWord.mp hr')
        have := hf.flip
        simpa [flipRole, flipRole_flip] using this
    · have hsub₁ : RoleSubStar p r₁ (ch.head, b) :=
        (RoleSubStar.step (.refl r₁) hmem).trans hsub
      rcases ih b r₁ x y hsub₁ h3 with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
      · exact .inl ⟨r₀, hraw, .step hs hmem⟩
      · exact .inr ⟨w, hlen, hw, hp⟩
    · have heq : ch' = ch := Classical.byContradiction fun hne => by
        have hu := huniq ch' hch' hne
        cases b with
        | false => exact hu.1 hsub
        | true =>
          have hf := hsub.flip
          exact hu.2 (by simpa [flipRole] using hf)
      subst heq
      rw [hbody] at hpath
      obtain ⟨z, hxz, z₂, hzy, rfl⟩ := hpath
      have h1 := ih b (ch'.head, false) x z hsub hxz
      have h2 := ih b (ch'.head, false) z z₂ hsub hzy
      have toPath : ∀ {u v : UnravelObj c st crit v₀ hcl},
          ((∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ (ch'.head, false)) ∨
           (∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
             (∀ r' ∈ w, RoleSubStar p r' (ch'.head, b)) ∧
             relPath (rawRel c st crit v₀ hcl) w u v)) →
          ∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 1 ∧
            (∀ r' ∈ w, RoleSubStar p r' (ch'.head, b)) ∧
            relPath (rawRel c st crit v₀ hcl) w u v := by
        intro u v h
        rcases h with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
        · exact ⟨[r₀], by simp, fun r' hr' => by cases List.mem_singleton.mp hr'; exact hs.trans hsub,
            ⟨v, hraw, rfl⟩⟩
        · exact ⟨w, by omega, hw, hp⟩
      obtain ⟨w₁, hl₁, hw₁, hp₁⟩ := toPath h1
      obtain ⟨w₂, hl₂, hw₂, hp₂⟩ := toPath h2
      refine .inr ⟨w₁ ++ w₂, by simp; omega, ?_, relPath_append hp₁ hp₂⟩
      intro r' hr'
      rcases List.mem_append.mp hr' with hm | hm
      · exact hw₁ r' hm
      · exact hw₂ r' hm

private theorem closedRel_decomp {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hnc : NonComposedChains p) :
    ∀ n r x y, ClosedRelStep c st crit v₀ hcl n r x y →
      (∃ r₀, rawRel c st crit v₀ hcl r₀ x y ∧ RoleSubStar p r₀ r) ∨
      (∃ ch ∈ p.chains, ∃ b : Bool, RoleSubStar p (ch.head, b) r ∧
        ((ch.body = [(ch.head, false), (ch.head, false)] ∧
          ∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
            (∀ r' ∈ w, RoleSubStar p r' (ch.head, b)) ∧
            relPath (rawRel c st crit v₀ hcl) w x y) ∨
         ((∀ a ∈ ch.body, ¬ AffectedRole p a) ∧
          relPath (fun a u v => ∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ a)
            (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body) x y))) := by
  intro n
  induction n with
  | zero => intro r x y hraw; exact .inl ⟨r, hraw, .refl r⟩
  | succ n ih =>
    intro r x y hstep
    rcases hstep with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch, hch, rfl, hpath⟩
    · exact ih r x y h1
    · rcases ih (flipRole r) y x h2 with ⟨r₀, hraw, hs⟩ | ⟨ch, hch, b, hsub, hcase⟩
      · exact .inl ⟨flipRole r₀, rawRel_symm hraw, by simpa [flipRole_flip] using hs.flip⟩
      · refine .inr ⟨ch, hch, !b, by simpa [flipRole, flipRole_flip] using hsub.flip, ?_⟩
        rcases hcase with ⟨hbody, w, hlen, hw, hp⟩ | ⟨hna, hp⟩
        · refine .inl ⟨hbody, RoleChains.TransitivePaths.flipWord w,
            by rw [flipWord_length]; exact hlen, ?_, relPath_flip (fun _ _ _ => rawRel_symm) hp⟩
          intro r' hr'
          have hf := hw (flipRole r') (mem_flipWord.mp hr')
          simpa [flipRole, flipRole_flip] using hf.flip
        · refine .inr ⟨hna, ?_⟩
          have hsym : ∀ a u v,
              (∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ a) →
              (∃ r₀, rawRel c st crit v₀ hcl r₀ v u ∧ RoleSubStar p r₀ (flipRole a)) := by
            rintro a u v ⟨r₀, hraw, hs⟩
            exact ⟨flipRole r₀, rawRel_symm hraw, hs.flip⟩
          have hfp := relPath_flip hsym hp
          cases b <;> simpa [flipWord_flipWord] using hfp
    · rcases ih r₁ x y h3 with ⟨r₀, hraw, hs⟩ | ⟨ch, hch, b, hsub, hcase⟩
      · exact .inl ⟨r₀, hraw, .step hs hmem⟩
      · exact .inr ⟨ch, hch, b, .step hsub hmem, hcase⟩
    · refine .inr ⟨ch, hch, false, .refl _, ?_⟩
      rcases hnc ch hch with ⟨hbody, huniq⟩ | hna
      · rw [hbody] at hpath
        obtain ⟨z, hxz, z₂, hzy, rfl⟩ := hpath
        have h1 := closedRel_of_trans_only hbody huniq n false (ch.head, false) x z (.refl _) hxz
        have h2 := closedRel_of_trans_only hbody huniq n false (ch.head, false) z z₂ (.refl _) hzy
        have toPath : ∀ {u v : UnravelObj c st crit v₀ hcl},
            ((∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ (ch.head, false)) ∨
             (∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 2 ∧
               (∀ r' ∈ w, RoleSubStar p r' (ch.head, false)) ∧
               relPath (rawRel c st crit v₀ hcl) w u v)) →
            ∃ w : List Sabrina.ALC.OrientedRole, w.length ≥ 1 ∧
              (∀ r' ∈ w, RoleSubStar p r' (ch.head, false)) ∧
              relPath (rawRel c st crit v₀ hcl) w u v := by
          intro u v h
          rcases h with ⟨r₀, hraw, hs⟩ | ⟨w, hlen, hw, hp⟩
          · exact ⟨[r₀], by simp, fun r' hr' => by cases List.mem_singleton.mp hr'; exact hs,
              ⟨v, hraw, rfl⟩⟩
          · exact ⟨w, by omega, hw, hp⟩
        obtain ⟨w₁, hl₁, hw₁, hp₁⟩ := toPath h1
        obtain ⟨w₂, hl₂, hw₂, hp₂⟩ := toPath h2
        refine .inl ⟨hbody, w₁ ++ w₂, by simp; omega, ?_, relPath_append hp₁ hp₂⟩
        intro r' hr'
        rcases List.mem_append.mp hr' with hm | hm
        · exact hw₁ r' hm
        · exact hw₂ r' hm
      · refine .inr ⟨hna, ?_⟩
        have hlift : ∀ (w : List Sabrina.ALC.OrientedRole) (u v : UnravelObj c st crit v₀ hcl),
            (∀ a ∈ w, ¬ AffectedRole p a) →
            relPath (ClosedRelStep c st crit v₀ hcl n) w u v →
            relPath (fun a u v => ∃ r₀, rawRel c st crit v₀ hcl r₀ u v ∧ RoleSubStar p r₀ a) w u v := by
          intro w
          induction w with
          | nil => intro _ _ _ h; exact h
          | cons a rest ihw =>
            intro u v hnaW ⟨z, hz, hrest⟩
            exact ⟨z, closedRel_of_not_affected (hnaW a (List.mem_cons_self ..)) ⟨n, hz⟩,
              ihw z v (fun a' ha' => hnaW a' (List.mem_cons_of_mem _ ha')) hrest⟩
        exact hlift ch.body x y hna hpath

/-- Raw-edge path labeled by a list of interned role IDs. -/
private def rawIdPath (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat)
    (hcl : SatClosed c st crit) :
    List Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop
  | [], x, y => x = y
  | a :: rest, x, y =>
      ∃ z, a < c.table.roles.size ∧ rawRel c st crit v₀ hcl (c.role a) x z ∧
        rawIdPath c st crit v₀ hcl rest z y

private theorem rawIdPath_append {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {u v : List Nat} {x y z : UnravelObj c st crit v₀ hcl}
    (hu : rawIdPath c st crit v₀ hcl u x y) (hv : rawIdPath c st crit v₀ hcl v y z) :
    rawIdPath c st crit v₀ hcl (u ++ v) x z := by
  induction u generalizing x with
  | nil => cases hu; exact hv
  | cons a rest ih =>
    obtain ⟨w, halt, hraw, hrest⟩ := hu
    exact ⟨w, halt, hraw, ih hrest⟩

private theorem mapM_lookupRole_spec_sc {t : Table} {bs : List Sabrina.ALC.OrientedRole} {ws : List Nat}
    (h : bs.mapM (t.lookupRole ·) = some ws) :
    (∀ r ∈ ws, r < t.roles.size) ∧ ws.map (fun r => t.roles.getD r ("", false)) = bs := by
  induction bs generalizing ws with
  | nil => simp [List.mapM_nil, pure] at h; subst h; simp
  | cons a tl ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : t.lookupRole a with
    | none => simp [ha] at h
    | some ir =>
      simp only [ha] at h
      cases htl : tl.mapM (t.lookupRole ·) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, pure, Option.some.injEq] at h; subst h
        obtain ⟨hlt, hmap⟩ := ih htl
        have hspec := Table.lookupRole_spec ha
        refine ⟨fun r hr => ?_, ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hm
          · exact Table.lt_of_getElem? hspec
          · exact hlt r hm
        · rw [List.map_cons, hmap]; simp [Array.getD_eq_getD_getElem?, hspec]

/-- Fundamental automaton completeness lemma for `ClosedRel`: under a certified `RoleAuto`,
    every `ClosedRel (c.role ρ) x y` is witnessed by a nonempty raw-edge path accepted from
    `auto.init[ρ]`. -/
private theorem closedRel_to_autoWord {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ : Nat} (hρ : ρ < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl} (hrel : ClosedRel c st crit v₀ hcl (c.role ρ) x y) :
    ∃ w : List Nat, w ≠ [] ∧ AutoWord auto (auto.init.getD ρ 0) w ∧
      rawIdPath c st crit v₀ hcl w x y := by
  have hmain : ∀ n r x y, ClosedRelStep c st crit v₀ hcl n r x y →
      (∀ ir, ir < c.table.roles.size → c.role ir = r →
        ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD ir 0) w ∧ rawIdPath c st crit v₀ hcl w x y) ∧
      (∀ ir', ir' < c.table.roles.size → c.role ir' = flipRole r →
        ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD ir' 0) w ∧ rawIdPath c st crit v₀ hcl w y x) := by
    intro n
    induction n with
    | zero =>
      intro r x y hraw
      refine ⟨fun ir hir hcr => ?_, fun ir' hir' hcr' => ?_⟩
      · exact ⟨[ir], by simp, hcert.single ir hir, ⟨y, hir, hcr.symm ▸ hraw, rfl⟩⟩
      · exact ⟨[ir'], by simp, hcert.single ir' hir', ⟨x, hir', hcr'.symm ▸ rawRel_symm hraw, rfl⟩⟩
    | succ n ih =>
      intro r x y hstep
      rcases hstep with h1 | h2 | ⟨r₁, hmem, h3⟩ | ⟨ch, hch, rfl, hpath⟩
      · exact ih r x y h1
      · have ⟨hf, hb⟩ := ih (flipRole r) y x h2
        refine ⟨fun ir hir hcr => hb ir hir (by rw [flipRole_flip]; exact hcr),
                fun ir' hir' hcr' => hf ir' hir' hcr'⟩
      · obtain ⟨e, _, he1, he2⟩ := c.rulesComplete (r₁, r) hmem
        have hlt1 : e.1 < c.table.roles.size := Table.lt_of_getElem? he1
        have hlt2 : e.2 < c.table.roles.size := Table.lt_of_getElem? he2
        have hlk1 : c.table.lookupRole r₁ = some e.1 := by
          have := hcore.canon.lookupRoleComplete e.1 hlt1
          rw [Array.getElem?_eq_getElem hlt1] at he1; cases he1; exact this
        have hlk2 : c.table.lookupRole r = some e.2 := by
          have := hcore.canon.lookupRoleComplete e.2 hlt2
          rw [Array.getElem?_eq_getElem hlt2] at he2; cases he2; exact this
        have ⟨hsubF, hsubB⟩ := hcert.sub (r₁, r) hmem e.1 e.2 hlk1 hlk2
        have ⟨hf, hb⟩ := ih r₁ x y h3
        refine ⟨fun ir hir hcr => ?_, fun ir' hir' hcr' => ?_⟩
        · have heq : ir = e.2 := hcore.canon.role_inj hir hlt2 (hcr.trans (c.role_eq_of_getElem? he2).symm)
          subst heq
          obtain ⟨w, hne, haw, hp⟩ := hf e.1 hlt1 (c.role_eq_of_getElem? he1)
          exact ⟨w, hne, hsubF w haw, hp⟩
        · have hinv1 := c.index_inverse_sound hlt1
          have hinv2 := c.index_inverse_sound hlt2
          have hcr1 : c.role (c.index.inverse.getD e.1 e.1) = flipRole r₁ := by
            have h2' := hinv1.2
            change c.role (c.index.inverse.getD e.1 e.1) = flipRole (c.role e.1) at h2'
            rw [h2', c.role_eq_of_getElem? he1]
          have hcr2 : c.role (c.index.inverse.getD e.2 e.2) = flipRole r := by
            have h2' := hinv2.2
            change c.role (c.index.inverse.getD e.2 e.2) = flipRole (c.role e.2) at h2'
            rw [h2', c.role_eq_of_getElem? he2]
          have heq : ir' = c.index.inverse.getD e.2 e.2 :=
            hcore.canon.role_inj hir' hinv2.1 (hcr'.trans hcr2.symm)
          subst heq
          obtain ⟨w, hne, haw, hp⟩ := hb _ hinv1.1 hcr1
          exact ⟨w, hne, hsubB w haw, hp⟩
      · obtain ⟨hihSome, hwsSome⟩ := hcore.chainsInterned ch hch
        cases hih : c.table.lookupRole (ch.head, false) with
        | none => rw [hih] at hihSome; cases hihSome
        | some ihId =>
          cases hws : ch.body.mapM (c.table.lookupRole ·) with
          | none => rw [hws] at hwsSome; cases hwsSome
          | some ws =>
            have hihSpec := Table.lookupRole_spec hih
            have hihLt : ihId < c.table.roles.size := Table.lt_of_getElem? hihSpec
            have hihEq : c.role ihId = (ch.head, false) := c.role_eq_of_getElem? hihSpec
            obtain ⟨hwsLt, hwsMap⟩ := mapM_lookupRole_spec_sc hws
            -- Generic list-lifting helper for both forward and converse chains.
            let natPath : (Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop) →
                List Nat → UnravelObj c st crit v₀ hcl → UnravelObj c st crit v₀ hcl → Prop :=
              fun R => List.rec (fun u v => u = v) (fun a _ ih u v => ∃ z, R a u z ∧ ih z v)
            have hlift : ∀ (ids : List Nat) (u v : UnravelObj c st crit v₀ hcl),
                (∀ a ∈ ids, a < c.table.roles.size) →
                natPath (fun r0 p q => ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD r0 0) w ∧
                  rawIdPath c st crit v₀ hcl w p q) ids u v →
                ∃ us : List (List Nat), us.length = ids.length ∧
                  (ids ≠ [] → us.flatten ≠ []) ∧
                  (∀ k (hk : k < us.length),
                    AutoWord auto (auto.init.getD (ids.toArray.getD k 0) 0) us[k]) ∧
                  rawIdPath c st crit v₀ hcl us.flatten u v := by
              intro ids
              induction ids with
              | nil =>
                intro u v _ hp
                cases hp
                exact ⟨[], rfl, fun h => absurd rfl h, fun k hk => by simp at hk, rfl⟩
              | cons a rest ihL =>
                intro u v hlt ⟨z, ⟨w0, hw0Ne, hw0A, hw0P⟩, hrest⟩
                obtain ⟨utail, hlen, _, hutA, hutP⟩ := ihL z v
                  (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hrest
                refine ⟨w0 :: utail, by simp [hlen], fun _ => by
                  cases w0 with | nil => exact absurd rfl hw0Ne | cons _ _ => simp, ?_,
                  rawIdPath_append hw0P hutP⟩
                intro k hk
                cases k with
                | zero => simpa [Array.getD_eq_getD_getElem?] using hw0A
                | succ k' =>
                  have hk' : k' < utail.length := by simp at hk; omega
                  have h1 := hutA k' hk'
                  have hgd : (a :: rest).toArray.getD (k' + 1) 0 = rest.toArray.getD k' 0 := by
                    simp [Array.getD_eq_getD_getElem?]
                  simpa [hgd] using h1
            have hlenGe2 := hcore.chainsGe2 ch hch
            refine ⟨fun ir hir hcr => ?_, fun ir' hir' hcr' => ?_⟩
            · have heq : ir = ihId := hcore.canon.role_inj hir hihLt (hcr.trans hihEq.symm)
              rw [heq]
              have hrelW : ∀ (ids : List Nat) (u v : UnravelObj c st crit v₀ hcl),
                  (∀ a ∈ ids, a < c.table.roles.size) →
                  relPath (ClosedRelStep c st crit v₀ hcl n) (ids.map c.role) u v →
                  natPath (fun r0 p q => ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD r0 0) w ∧
                    rawIdPath c st crit v₀ hcl w p q) ids u v := by
                intro ids
                induction ids with
                | nil => intro u v _ hp; exact hp
                | cons a rest ihR =>
                  intro u v hlt ⟨z, hz, hrest⟩
                  exact ⟨z, (ih _ u z hz).1 a (hlt a (List.mem_cons_self ..)) rfl,
                    ihR z v (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hrest⟩
              have hp1 : relPath (ClosedRelStep c st crit v₀ hcl n) (ws.map c.role) x y := by
                have hmeq : ws.map c.role = ch.body := hwsMap
                rwa [hmeq]
              obtain ⟨us, hlen, hneF, husA, husP⟩ := hlift ws x y hwsLt (hrelW ws x y hwsLt hp1)
              have hwsNe : ws ≠ [] := by
                intro hnil; rw [hnil] at hwsMap; rw [← hwsMap] at hlenGe2; simp at hlenGe2
              exact ⟨us.flatten, hneF hwsNe, hcert.chainFwd ch hch ihId ws hih hws us hlen husA, husP⟩
            · have hinvIh := c.index_inverse_sound hihLt
              have hinvEq : c.role (c.index.inverse.getD ihId ihId) = flipRole (ch.head, false) := by
                have h2' := hinvIh.2
                change c.role (c.index.inverse.getD ihId ihId) = flipRole (c.role ihId) at h2'
                rw [h2', hihEq]
              have heq : ir' = c.index.inverse.getD ihId ihId :=
                hcore.canon.role_inj hir' hinvIh.1 (hcr'.trans hinvEq.symm)
              rw [heq]
              let conv := ws.reverse.map fun r0 => c.index.inverse.getD r0 r0
              have hconvLt : ∀ a ∈ conv, a < c.table.roles.size := by
                intro a ha
                obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp ha
                exact (c.index_inverse_sound (hwsLt r0 (List.mem_reverse.mp hr0))).1
              have hflipAux : ∀ {w u v}, relPath (ClosedRelStep c st crit v₀ hcl n) w u v →
                  relPath (fun r0 a b => ClosedRelStep c st crit v₀ hcl n (flipRole r0) b a)
                    (RoleChains.TransitivePaths.flipWord w) v u := by
                intro w
                induction w with
                | nil => intro u v hp; exact hp.symm
                | cons r0 rs ihF =>
                  intro u v ⟨z, hz, hrest⟩
                  have hfw : RoleChains.TransitivePaths.flipWord (r0 :: rs) =
                      RoleChains.TransitivePaths.flipWord rs ++ [flipRole r0] := by
                    simp [RoleChains.TransitivePaths.flipWord, ALC.converse, flipRole]
                  rw [hfw]
                  exact relPath_append (ihF hrest) ⟨u, by simpa [flipRole_flip] using hz, rfl⟩
              have hflipPath := hflipAux hpath
              have hconvMap : conv.map c.role = RoleChains.TransitivePaths.flipWord ch.body := by
                have hmeq : ws.map c.role = ch.body := hwsMap
                rw [← hmeq]
                unfold RoleChains.TransitivePaths.flipWord conv
                rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
                congr 1; apply List.map_congr_left
                intro r0 hr0; exact (c.index_inverse_sound (hwsLt r0 hr0)).2
              have hrelC : ∀ (ids : List Nat) (u v : UnravelObj c st crit v₀ hcl),
                  (∀ a ∈ ids, a < c.table.roles.size) →
                  relPath (fun r0 u v => ClosedRelStep c st crit v₀ hcl n (flipRole r0) v u) (ids.map c.role) u v →
                  natPath (fun r0 p q => ∃ w, w ≠ [] ∧ AutoWord auto (auto.init.getD r0 0) w ∧
                    rawIdPath c st crit v₀ hcl w p q) ids u v := by
                intro ids
                induction ids with
                | nil => intro u v _ hp; exact hp
                | cons a rest ihR =>
                  intro u v hlt ⟨z, hz, hrest⟩
                  exact ⟨z, (ih _ z u hz).2 a (hlt a (List.mem_cons_self ..)) (by simp [flipRole_flip]),
                    ihR z v (fun b hb => hlt b (List.mem_cons_of_mem _ hb)) hrest⟩
              have hp1 : relPath (fun r0 u v => ClosedRelStep c st crit v₀ hcl n (flipRole r0) v u)
                  (conv.map c.role) y x := by
                rwa [hconvMap]
              obtain ⟨us, hlen, hneF, husA, husP⟩ := hlift conv y x hconvLt (hrelC conv y x hconvLt hp1)
              have hconvNe : conv ≠ [] := by
                intro hnil
                have hsz : conv.length = 0 := by rw [hnil]; rfl
                have : ws.length = 0 := by simpa [conv] using hsz
                have hmeq : ws.map c.role = ch.body := hwsMap
                have : ch.body.length = 0 := by rw [← hmeq, List.length_map]; exact this
                omega
              exact ⟨us.flatten, hneF hconvNe, hcert.chainRev ch hch ihId ws hih hws us hlen husA, husP⟩
  obtain ⟨n, hn⟩ := hrel
  exact (hmain n (c.role ρ) x y hn).1 ρ hρ rfl

private theorem rawRel_to_canonGraphStep {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hraw : rawRel c st crit v₀ hcl r x y) :
    ∃ ρ, ρ < c.table.roles.size ∧
      CanonGraphStep c st crit (objProj x) ρ (objProj y) ∧ c.role ρ = r := by
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, hcr⟩
  · exact ⟨ρ, hcl.loopsWf _ x.2.active ρ hρ, .inl ⟨rfl, hρ⟩, hcr⟩
  · have ht := rawRel_child_target_eq hy he hg
    have hwf := hcl.outWf _ x.2.active e he
    have htAct := hcl.activeOut _ x.2.active e he
    have htCan : canonNom c st crit e.target = objProj y := by
      rw [ht]; exact y.2.canonNom_eq
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨e, he, htAct, rfl, htCan⟩), hcr⟩
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have hinn := hwf.2.2.2.1; rw [ht] at hinn
    have hinv := c.index_inverse_sound hwf.2.1
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨objProj x, e.role, x.2.active, x.2.canonNom_eq, hinn, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]
  · have hwAct := hcl.activeOut _ x.2.active e he
    have hwf := hcl.outWf _ x.2.active e he
    have htCan : canonNom c st crit e.target = objProj y := by
      simp only [objProj, hy, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨e, he, hwAct, rfl, htCan⟩), hcr⟩
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hwf := hcl.outWf _ y.2.active e he
    have hinv := c.index_inverse_sound hwf.2.1
    have hwCan : canonNom c st crit e.target = objProj x := by
      simp only [objProj, hx, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨e.target, e.role, hwAct, hwCan, hwf.2.2.2.1, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]

private theorem rawRel_to_canonRevGraphStep {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {r : Sabrina.ALC.OrientedRole}
    (hraw : rawRel c st crit v₀ hcl r x y) :
    ∃ ρ, ρ < c.table.roles.size ∧
      CanonRevGraphStep c st crit (objProj y) ρ (objProj x) ∧ c.role ρ = r := by
  rcases hraw with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hy, e, he, hg, _, hcr⟩ |
    ⟨g, k, u, hx, e, he, hg, _, hcr⟩ | ⟨rnom, hy, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
    ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, hcr⟩
  · exact ⟨ρ, hcl.loopsWf _ x.2.active ρ hρ, .inl ⟨rfl, hρ⟩, hcr⟩
  · have ht := rawRel_child_target_eq hy he hg
    have hwf := hcl.outWf _ x.2.active e he
    have hinn := hwf.2.2.2.1; rw [ht] at hinn
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨objProj y, y.2.active, y.2.canonNom_eq, hinn⟩), hcr⟩
  · have ht := rawRel_child_target_eq (x := y) (y := x) hx he hg
    have hwf := hcl.outWf _ y.2.active e he
    have htAct := hcl.activeOut _ y.2.active e he
    have htCan : canonNom c st crit e.target = objProj x := by
      rw [ht]; exact x.2.canonNom_eq
    have hinv := c.index_inverse_sound hwf.2.1
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨e, he, htAct, htCan, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]
  · have hwAct := hcl.activeOut _ x.2.active e he
    have hwf := hcl.outWf _ x.2.active e he
    have hwCan : canonNom c st crit e.target = objProj y := by
      simp only [objProj, hy, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    exact ⟨e.role, hwf.2.1, .inr (.inl ⟨e.target, hwAct, hwCan, hwf.2.2.2.1⟩), hcr⟩
  · have hwAct := hcl.activeOut _ y.2.active e he
    have hwf := hcl.outWf _ y.2.active e he
    have hwCan : canonNom c st crit e.target = objProj x := by
      simp only [objProj, hx, rawProj]
      exact (canonNom_eq_nomCanon c hcl hwAct hnom).trans hcanon
    have hinv := c.index_inverse_sound hwf.2.1
    refine ⟨c.index.inverse.getD e.role e.role, hinv.1,
      .inr (.inr ⟨e, he, hwAct, hwCan, rfl⟩), ?_⟩
    have h2 := hinv.2
    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
    rw [h2, hcr, flipRole_flip]

private theorem autoAllClosed_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ' g : Nat} (hρ' : ρ' < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : AutoAllClosed c st crit auto (objProj x) ρ' g)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ') x y) :
    g ∈ st.labels.getD (objProj y) {} := by
  obtain ⟨R, hstart, hacc, hstep⟩ := hclosed
  rw [objProj_canonNom x] at hstart
  obtain ⟨w, _, haw0, hpath0⟩ := closedRel_to_autoWord hcore hcert hρ' hrel
  have hind : ∀ (w : List Nat) (q : Nat) (z : UnravelObj c st crit v₀ hcl),
      R (objProj z) q →
      AutoWord auto q w →
      rawIdPath c st crit v₀ hcl w z y →
      g ∈ st.labels.getD (objProj y) {} := by
    intro w
    induction w with
    | nil =>
      intro q z hR haw hp
      cases hp
      cases haw with
      | nil hnull => exact hacc (objProj y) q hR hnull
    | cons a rest ih =>
      intro q z hR haw hp
      cases haw with
      | @cons _ _ q' _ hstA haw' =>
        obtain ⟨z₁, haLt, hraw, hp'⟩ := hp
        obtain ⟨ρ₁, hρ₁Lt, hcgs, hcr⟩ := rawRel_to_canonGraphStep hraw
        have hρEq : ρ₁ = a := hcore.canon.role_inj hρ₁Lt haLt hcr
        subst hρEq
        exact ih q' z₁
          (hstep (objProj z) q hR ρ₁ (objProj z₁) z₁.2.active z₁.2.canonNom_eq hcgs q' hstA)
          haw' hp'
  exact hind w (auto.init.getD ρ' 0) x hstart haw0 hpath0

private theorem autoExistClosed_contradiction {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c) {auto : RoleAuto}
    (hcert : RoleAutoCert c auto) {ρ f : Nat} (hρ : ρ < c.table.roles.size)
    {x y : UnravelObj c st crit v₀ hcl}
    (hclosed : AutoExistClosed c st crit auto (objProj x) ρ f)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ) x y)
    (hf : f ∈ st.labels.getD (objProj y) {}) : False := by
  obtain ⟨B, hnotB, haccB, hstepB⟩ := hclosed
  rw [objProj_canonNom x] at hnotB
  obtain ⟨w, _, haw0, hpath0⟩ := closedRel_to_autoWord hcore hcert hρ hrel
  have hind : ∀ (w : List Nat) (q : Nat) (z : UnravelObj c st crit v₀ hcl),
      AutoReach auto (auto.init.getD ρ 0) q →
      AutoWord auto q w →
      rawIdPath c st crit v₀ hcl w z y →
      B (objProj z) q := by
    intro w
    induction w with
    | nil =>
      intro q z hreach haw hp
      cases hp
      cases haw with
      | nil hnull => exact haccB (objProj y) q y.2.active y.2.canonNom_eq hreach hnull hf
    | cons a rest ih =>
      intro q z hreach haw hp
      cases haw with
      | @cons _ _ q' _ hstA haw' =>
        obtain ⟨z₁, haLt, hraw, hp'⟩ := hp
        obtain ⟨ρ₁, hρ₁Lt, hcrgs, hcr⟩ := rawRel_to_canonRevGraphStep hraw
        have hρEq : ρ₁ = a := hcore.canon.role_inj hρ₁Lt haLt hcr
        subst hρEq
        exact hstepB (objProj z) (objProj z₁) ρ₁ q q'
          z.2.active z.2.canonNom_eq z₁.2.active z₁.2.canonNom_eq hreach hcrgs hstA
          (ih q' z₁ (.step hreach hstA) haw' hp')
  exact hnotB (hind w (auto.init.getD ρ 0) x (.refl _) haw0 hpath0)

theorem unravel_all_closed {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {x y : UnravelObj c st crit v₀ hcl} {j ρ' g : Nat}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .all ρ' g)
    (hrel : ClosedRel c st crit v₀ hcl (c.role ρ') x y) :
    labeledAlternative c.table (st.labels.getD (objProj y) {}) c.table.nodes.size g = true := by
  have hρ'lt : ρ' < c.table.roles.size := by
    have hjlt := hcl.labelInBounds _ x.2.active j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .all ρ' g := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    obtain ⟨_, rr, _, hrr, _, _⟩ := hok
    exact Table.lt_of_getElem? hrr
  by_cases haff : AffectedRole p (c.role ρ')
  · rcases hcl.allChainClosed _ x.2.active j hj ρ' g hnd haff with
      hempty | ⟨auto, hcert, hautoCl⟩ | ⟨hnoNomX, hnc, hchCl⟩
    · -- No incident edges on `objProj x`; only a backward nominal edge via another node `w` can exist
      have hempty' : st.out.getD (objProj x) #[] = #[] ∧
          st.inn.getD (objProj x) #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD (objProj x) {} := hempty
      obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hrel
      rcases hraw with ⟨rfl, ρ, hρ, _⟩ | ⟨_, _, _, _, e, he, _, _, _⟩ |
        ⟨_, _, _, hx, e, he, hg, _, _⟩ | ⟨_, _, e, he, _, _⟩ |
        ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
      · exact False.elim (hempty'.2.2 ρ hρ)
      · exact False.elim (by rw [hempty'.1] at he; simp at he)
      · exfalso
        have ht := rawRel_child_target_eq (x := z) (y := x) hx he hg
        have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
        rw [ht, hempty'.2.1] at hinn; simp at hinn
      · exact False.elim (by rw [hempty'.1] at he; simp at he)
      · have hwAct := hcl.activeOut _ z.2.active e he
        have hsp := nomCanon_spec c hcl hwAct hnom
        have hjW : j ∈ st.labels.getD e.target {} := by
          have : j ∈ st.labels.getD (nomCanon c st crit e.target hcl hwAct hnom) {} := by
            simpa only [objProj, hx, rawProj, ← hcanon] using hj
          exact (hsp.2.2 j).mpr this
        rcases hcl.allChainClosed e.target hwAct j hjW ρ' g hnd haff with
          hemptyW | ⟨auto, hcert, hautoW⟩ | ⟨hnoW, _, _⟩
        · exfalso
          have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
          rw [hemptyW.2.1] at hinn; simp at hinn
        · have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
            rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
            simp only [objProj, hx, rawProj]
          have hautoX : AutoAllClosed c st crit auto (objProj x) ρ' g := by
            unfold AutoAllClosed at hautoW ⊢; rwa [← hcanEq]
          exact labeledAlternative_of_mem (autoAllClosed_sound hcore hcert hρ'lt hautoX hrel)
        · exact False.elim (hnoW hnom)
    · exact labeledAlternative_of_mem (autoAllClosed_sound hcore hcert hρ'lt hautoCl hrel)
    · obtain ⟨n, hn⟩ := hrel
      rcases closedRel_decomp hnc n _ x y hn with
        ⟨r₀, hraw, hsub⟩ | ⟨ch, hch, b, hsub, hcase⟩
      · exact all_of_rawRel_roleSubStar hcore hj hnd hraw hsub
      · rcases hcase with ⟨hbody, w, hlen, hw, hp⟩ | ⟨_, hp⟩
        · -- Transitive chain `ch.body = [h, h]`: `w` has length ≥ 2, all `≤ (ch.head, b)`
          cases w with
          | nil => simp at hlen
          | cons r₁ ws =>
            cases ws with
            | nil => simp at hlen
            | cons r₂ rest =>
              obtain ⟨z₁, hraw₁, z₂, hraw₂, _⟩ := hp
              have hsub₁ := hw r₁ (List.mem_cons_self ..)
              have hsub₂ := hw r₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hword : (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body) =
                  [(ch.head, b), (ch.head, b)] := by
                rw [hbody]; cases b <;> simp [RoleChains.TransitivePaths.flipWord, Sabrina.ALC.converse]
              have ⟨hnoNom1, htwo⟩ := hchCl ch hch b hsub (ch.head, b) (ch.head, b) [] hword
              rcases rawRel_to_graphStep hnoNomX hraw₁ with
                ⟨fwd₁, ρ₁, hgs₁, hcr₁⟩ | ⟨ρ₁, w₁, hgs₁, hnom₁, hcr₁⟩
              · have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) :=
                  hnoNom1 fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                rcases rawRel_to_graphStep hnoNomZ₁ hraw₂ with
                  ⟨fwd₂, ρ₂, hgs₂, hcr₂⟩ | ⟨ρ₂, w₂, hgs₂, _, hcr₂⟩
                · exact absurd hbody (htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                    fwd₂ ρ₂ (objProj z₂) hgs₂ (hcr₂.symm ▸ hsub₂)).1
                · exact absurd hbody (htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                    true ρ₂ w₂ hgs₂ (hcr₂.symm ▸ hsub₂)).1
              · exact absurd hnom₁ (hnoNom1 true ρ₁ w₁ hgs₁ (hcr₁.symm ▸ hsub₁))
        · -- Simple-body chain
          have hlen : (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body).length ≥ 2 := by
            have := hcore.chainsGe2 ch hch
            cases b <;> simpa [flipWord_length] using this
          generalize hwordDef : (if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body) = word at hp hlen
          cases hweq : word with
          | nil => rw [hweq] at hlen; simp at hlen
          | cons r₁ ws =>
            cases ws with
            | nil => rw [hweq] at hlen; simp at hlen
            | cons r₂ rest =>
              rw [hweq] at hp
              obtain ⟨z₁, ⟨r₁', hraw₁, hsub₁⟩, z₂, ⟨r₂', hraw₂, hsub₂⟩, hrest⟩ := hp
              have ⟨hnoNom1, htwo⟩ := hchCl ch hch b hsub r₁ r₂ rest (hwordDef.trans hweq)
              rcases rawRel_to_graphStep hnoNomX hraw₁ with
                ⟨fwd₁, ρ₁, hgs₁, hcr₁⟩ | ⟨ρ₁, w₁, hgs₁, hnom₁, hcr₁⟩
              · have hnoNomZ₁ : ¬ hasPosNom c st (objProj z₁) :=
                  hnoNom1 fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                rcases rawRel_to_graphStep hnoNomZ₁ hraw₂ with
                  ⟨fwd₂, ρ₂, hgs₂, hcr₂⟩ | ⟨ρ₂, w₂, hgs₂, _, hcr₂⟩
                · obtain ⟨_, hrestNil, _, _, hgMem⟩ :=
                    htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                      fwd₂ ρ₂ (objProj z₂) hgs₂ (hcr₂.symm ▸ hsub₂)
                  subst hrestNil
                  cases hrest
                  exact labeledAlternative_of_mem hgMem
                · obtain ⟨_, _, _, hfwd2, _⟩ :=
                    htwo fwd₁ ρ₁ (objProj z₁) hgs₁ (hcr₁.symm ▸ hsub₁)
                      true ρ₂ w₂ hgs₂ (hcr₂.symm ▸ hsub₂)
                  cases hfwd2
              · exact absurd hnom₁ (hnoNom1 true ρ₁ w₁ hgs₁ (hcr₁.symm ▸ hsub₁))
  · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hrel
    exact all_of_rawRel_roleSubStar hcore hj hnd hraw hsub

/-! #### Role characteristics on `ClosedRel` -/

private theorem RawObj.sizeOf_child_gt (parent : RawObj) (g k w : Nat) :
    sizeOf parent < sizeOf (RawObj.child parent g k w) := by
  simp [RawObj.child.sizeOf_spec]; omega

private theorem RawObj.child_ne_self (x : RawObj) (g k w : Nat) :
    x ≠ RawObj.child x g k w := by
  intro h
  have hlt := RawObj.sizeOf_child_gt x g k w
  rw [← h] at hlt
  omega

private theorem RawObj.child_not_mutual {x y : RawObj} {g₁ k₁ w₁ g₂ k₂ w₂ : Nat}
    (h1 : y = .child x g₁ k₁ w₁) (h2 : x = .child y g₂ k₂ w₂) : False := by
  have hlt1 := RawObj.sizeOf_child_gt x g₁ k₁ w₁
  have hlt2 := RawObj.sizeOf_child_gt y g₂ k₂ w₂
  rw [← h1] at hlt1
  rw [← h2] at hlt2
  omega

theorem unravel_reflexive {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : IRI} (hr : r ∈ p.chars.reflexive) (x : UnravelObj c st crit v₀ hcl) :
    ClosedRel c st crit v₀ hcl (r, false) x x := by
  obtain ⟨_, hsome⟩ := hcore.charsCore.1 r hr
  cases hlk : c.table.lookupRole (r, false) with
  | none => rw [hlk] at hsome; simp at hsome
  | some ρ =>
    have hloop := hcl.loopsReflexive _ x.2.active r hr ρ hlk
    exact .base (.inl ⟨rfl, ρ, hloop, c.role_eq_of_getElem? (Table.lookupRole_spec hlk)⟩)

private theorem nom_validObj_canon {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x : UnravelObj c st crit v₀ hcl} {rnom : Nat}
    (hx : x.val = .nom rnom) :
    objProj x = rnom ∧ hasPosNom c st (objProj x) ∧ canonNom c st crit (objProj x) = rnom := by
  have hval := x.2
  rw [hx] at hval
  cases hval with
  | nom _ hact hnom hcan =>
    have hp : objProj x = rnom := by simp [objProj, hx, rawProj]
    exact ⟨hp, hp ▸ hnom, hp ▸ (canonNom_eq_nomCanon c hcl hact hnom).trans hcan⟩

private theorem child_edge_target {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {x y : UnravelObj c st crit v₀ hcl} {g k w : Nat}
    (hy : y.val = .child x.val g k w) {e : WitnessEdge}
    (he : e ∈ (st.out.getD (objProj x) #[]).toList) (hg : e.group = g) :
    e.target = objProj y := by
  have hval := y.2
  rw [hy] at hval
  cases hval with
  | child hp _ hedge =>
    obtain ⟨e₀, he₀, hg₀, hw₀, _⟩ := hedge
    have hp_eq : objProj y = w := by simp [objProj, hy, rawProj]
    rw [hp_eq, ← hw₀]
    exact hcl.groupTargetEq _ hp.active e he e₀ he₀ (hg.trans hg₀.symm)

theorem unravel_irreflexive {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : IRI} (hr : r ∈ p.chars.irreflexive) (x : UnravelObj c st crit v₀ hcl) :
    ¬ ClosedRel c st crit v₀ hcl (r, false) x x := by
  intro hrel
  by_cases haff : AffectedRole p (r, false)
  · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hrel
    exact rawRel_no_incident_false
      (fun w hw _ => hcl.nonSimpleChar w hw (.inl ⟨r, hr, haff⟩)) hraw
  · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hrel
    obtain ⟨_, hsome⟩ := hcore.charsCore.2.1 r hr
    cases hlk : c.table.lookupRole (r, false) with
    | none => rw [hlk] at hsome; simp at hsome
    | some ρ =>
      have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
      have hρeq : c.role ρ = (r, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
      rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨g, k, w, hx, _⟩ | ⟨g, k, u, hx, _⟩ |
        ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩ | ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩
      · have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
        exact hcl.loopsIrref _ x.2.active r hr ρ hlk (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
      · exact RawObj.child_ne_self x.val g k w hx
      · exact RawObj.child_ne_self x.val g k u hx
      · have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt
          (hcr.symm ▸ hρeq.symm ▸ hsub)
        obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
        have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
          hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
        exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.1 r hr ρ hlk).1 hsup
      · have hwf := hcl.outWf _ x.2.active e he
        have hinv := c.index_inverse_sound hρlt
        have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole (r, false) := by
          have h2 := hinv.2
          change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
          rw [h2, hρeq]
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
          (by rw [hcr, hinvEq]; exact hsub.flip)
        obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
        have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
          hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
        exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.1 r hr ρ hlk).2 hsup

theorem unravel_self_neg {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {x : UnravelObj c st crit v₀ hcl} {j : Nat} {r : Sabrina.ALC.OrientedRole}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .atom (.self r false)) :
    ¬ ClosedRel c st crit v₀ hcl r x x := by
  intro hrel
  have ⟨hna, hnoLoop⟩ := hcl.selfNegClosed _ x.2.active j hj r hnd
  obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected hna hrel
  have hjlt := hcl.labelInBounds _ x.2.active j hj
  have hcj : c.concept j = .self r false := by
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .atom (.self r false) := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt] using hok
  have hcc := hcore.conceptsCore j hjlt
  rw [hcj] at hcc
  dsimp only at hcc
  cases hlk : c.table.lookupRole r with
  | none => rw [hlk] at hcc; simp at hcc
  | some ρ =>
    have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
    have hρeq : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
    rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨g, k, w, hx, _⟩ | ⟨g, k, u, hx, _⟩ |
      ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩ | ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩
    · have hsup := superRoles_of_roleSubStar c hcore.canon
        (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
      exact hnoLoop ρ hlk (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
    · exact RawObj.child_ne_self x.val g k w hx
    · exact RawObj.child_ne_self x.val g k u hx
    · have hwf := hcl.outWf _ x.2.active e he
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt
        (hcr.symm ▸ hρeq.symm ▸ hsub)
      obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
      have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
        hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
      exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r false ⟨j, hjlt, hcj⟩ ρ hlk).1 hsup
    · have hwf := hcl.outWf _ x.2.active e he
      have hinv := c.index_inverse_sound hρlt
      have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole r := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
        rw [h2, hρeq]
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
        (by rw [hcr, hinvEq]; exact hsub.flip)
      obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
      have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
        hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
      exact ((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r false ⟨j, hjlt, hcj⟩ ρ hlk).2 hsup

theorem unravel_asymmetric {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {r : IRI} (hr : r ∈ p.chars.asymmetric) (x y : UnravelObj c st crit v₀ hcl) :
    ¬ (ClosedRel c st crit v₀ hcl (r, false) x y ∧ ClosedRel c st crit v₀ hcl (r, false) y x) := by
  rintro ⟨hxy, hyx⟩
  by_cases haff : AffectedRole p (r, false)
  · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hxy
    exact rawRel_no_incident_false
      (fun w hw _ => hcl.nonSimpleChar w hw (.inr (.inl ⟨r, hr, haff⟩))) hraw
  · obtain ⟨r₁, hraw₁, hsub₁⟩ := closedRel_of_not_affected haff hxy
    obtain ⟨r₂, hraw₂, hsub₂⟩ := closedRel_of_not_affected haff hyx
    -- Flip `hraw₂` so both are from `x` to `y`: `r₁ ≤ (r, false)` and `flipRole r₂ ≤ (r, true)`.
    have hraw₂' := rawRel_symm hraw₂
    obtain ⟨_, hsome⟩ := hcore.charsCore.2.2.1 r hr
    cases hlk : c.table.lookupRole (r, false) with
    | none => rw [hlk] at hsome; simp at hsome
    | some ρ =>
      have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
      have hρeq : c.role ρ = (r, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
      have hinv := c.index_inverse_sound hρlt
      have hinvEq : c.role (c.index.inverse.getD ρ ρ) = (r, true) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
        rw [h2, hρeq]; rfl
      have hsub₂' : RoleSubStar p (flipRole r₂) (r, true) := hsub₂.flip
      rcases hraw₁ with ⟨rfl, ρ₁, hρ₁, hcr₁⟩ | ⟨g₁, k₁, w₁, hy₁, e₁, he₁, hg₁, _, hcr₁⟩ |
        ⟨g₁, k₁, u₁, hx₁, e₁, he₁, hg₁, _, hcr₁⟩ | ⟨rnom₁, hy₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩ |
        ⟨rnom₁, hx₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩
      · -- `x = y` and `ρ₁ ∈ st.loops[objProj x]` with `c.role ρ₁ ≤ (r, false)`
        have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ₁ hρ₁) hρlt (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
        exact hcl.loopsAsym _ x.2.active r hr ρ hlk (hcl.loopsUpClosed _ x.2.active ρ₁ hρ₁ ρ hsup)
      · -- Forward tree edge `y.val = .child x.val g₁ k₁ w₁`
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
          ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, _⟩ | ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
        · exact RawObj.child_ne_self x.val g₁ k₁ w₁ (hxyEq ▸ hy₁)
        · rw [hy₁] at hy₂; injection hy₂ with _ hgeq _ _
          have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hρlt
            (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          by_cases heq : e₁ = e₂
          · subst heq; exact hcl.edgeAsym _ x.2.active e₁ he₁ r hr ρ hlk ⟨hsup₁, hsup₂⟩
          · exact (hcl.groupCharNoConflict _ x.2.active e₁ he₁ e₂ he₂ (hg₁.trans (hgeq.trans hg₂.symm)) heq).1
              r hr ρ hlk ⟨hsup₁, hsup₂⟩
        · exact RawObj.child_not_mutual hy₁ hx₂
        · rw [hy₁] at hy₂; cases hy₂
        · have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hρlt
            (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have htgt := child_edge_target hy₁ he₁ hg₁
          exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₂ he₂ hnom₂ _ x.2.active hnomX hcanEq e₁ he₁ htgt).1
            r hr ρ hlk).1 ⟨hsup₁, hsup₂⟩
      · -- Backward tree edge `x.val = .child y.val g₁ k₁ u₁`
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
          ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
          ⟨rnom₂, hx₂, _⟩
        · exact RawObj.child_ne_self y.val g₁ k₁ u₁ (hxyEq.symm ▸ hx₁)
        · exact RawObj.child_not_mutual hy₂ hx₁
        · rw [hx₁] at hx₂; injection hx₂ with _ hgeq _ _
          have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinv.1
            (by rw [hcr₁, hinvEq]; exact hsub₁.flip)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          by_cases heq : e₁ = e₂
          · subst heq; exact hcl.edgeAsym _ y.2.active e₁ he₁ r hr ρ hlk ⟨hsup₂, hsup₁⟩
          · exact (hcl.groupCharNoConflict _ y.2.active e₂ he₂ e₁ he₁
              (hg₂.trans (hgeq.symm.trans hg₁.symm)) (Ne.symm heq)).1 r hr ρ hlk ⟨hsup₂, hsup₁⟩
        · have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
          have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinv.1
            (by rw [hcr₁, hinvEq]; exact hsub₁.flip)
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
          have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
            hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have htgt := child_edge_target hx₁ he₁ hg₁
          exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₂ he₂ hnom₂ _ y.2.active hnomY hcanEq e₁ he₁ htgt).1
            r hr ρ hlk).2 ⟨hsup₁, hsup₂⟩
        · rw [hx₁] at hx₂; cases hx₂
      · -- Forward nominal edge from `x` to `y = .nom rnom₁`
        have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
        have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hρlt
          (hcr₁.symm ▸ hρeq.symm ▸ hsub₁)
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
          ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
          ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
        · subst hxyEq
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hy₁
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).1 r hr ρ hlk).1 hsup₁
        · rw [hy₁] at hy₂; cases hy₂
        · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
          have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₁.target :=
            hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          have htgt := child_edge_target hx₂ he₂ hg₂
          exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₁ he₁ hnom₁ _ y.2.active hnomY hcanEq e₂ he₂ htgt).1
            r hr ρ hlk).1 ⟨hsup₂, hsup₁⟩
        · rw [hy₁] at hy₂; injection hy₂ with hrnomEq; subst hrnomEq
          have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          have hcanEq : canonNom c st crit e₁.target = canonNom c st crit e₂.target :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          exact (hcl.nomEdgeNoChar.2.1 _ x.2.active e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq).1
            r hr ρ hlk ⟨hsup₁, hsup₂⟩
        · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
          have hcan1 : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj y) :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanY.symm
          exact ((hcl.nomEdgeNoChar.2.2.2 _ x.2.active hnomX e₁ he₁ hnom₁ _ y.2.active hnomY e₂ he₂ hnom₂ hcan1 hcan2).1
            r hr ρ hlk).1 ⟨hsup₁, hsup₂⟩
      · -- Backward nominal edge from `y` to `x = .nom rnom₁`
        have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
        have hsup₁ := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinv.1
          (by rw [hcr₁, hinvEq]; exact hsub₁.flip)
        rcases hraw₂' with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
          ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
          ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
        · subst hxyEq
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).1 r hr ρ hlk).2 hsup₁
        · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
          have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
            hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          have htgt := child_edge_target hy₂ he₂ hg₂
          exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₁ he₁ hnom₁ _ x.2.active hnomX hcanEq e₂ he₂ htgt).1
            r hr ρ hlk).2 ⟨hsup₂, hsup₁⟩
        · rw [hx₁] at hx₂; cases hx₂
        · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinv.1
            (hcr₂.symm ▸ hinvEq.symm ▸ hsub₂')
          obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
          obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
          have hcan1 : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
            hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
          have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj x) :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanX.symm
          exact ((hcl.nomEdgeNoChar.2.2.2 _ y.2.active hnomY e₁ he₁ hnom₁ _ x.2.active hnomX e₂ he₂ hnom₂ hcan1 hcan2).1
            r hr ρ hlk).2 ⟨hsup₁, hsup₂⟩
        · rw [hx₁] at hx₂; injection hx₂ with hrnomEq; subst hrnomEq
          have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
          have hsup₂ := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hρlt
            (by rw [hcr₂, flipRole_flip, hρeq]; exact hsub₂)
          have hcanEq : canonNom c st crit e₂.target = canonNom c st crit e₁.target :=
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).trans
            ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).symm
          exact (hcl.nomEdgeNoChar.2.1 _ y.2.active e₂ he₂ e₁ he₁ hnom₂ hnom₁ hcanEq).1
            r hr ρ hlk ⟨hsup₂, hsup₁⟩

theorem unravel_disjoint {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} (hcore : CoreProblem c)
    {rs : Sabrina.ALC.OrientedRole × Sabrina.ALC.OrientedRole} (hrs : rs ∈ p.chars.disjoint)
    (x y : UnravelObj c st crit v₀ hcl) :
    ¬ (ClosedRel c st crit v₀ hcl rs.1 x y ∧ ClosedRel c st crit v₀ hcl rs.2 x y) := by
  rintro ⟨h1, h2⟩
  by_cases haff : AffectedRole p rs.1 ∨ AffectedRole p rs.2
  · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore h1
    exact rawRel_no_incident_false
      (fun w hw _ => hcl.nonSimpleChar w hw (.inr (.inr (.inl ⟨rs, hrs, haff⟩)))) hraw
  · have hna₁ : ¬ AffectedRole p rs.1 := fun h => haff (.inl h)
    have hna₂ : ¬ AffectedRole p rs.2 := fun h => haff (.inr h)
    obtain ⟨r₁, hraw₁, hsub₁⟩ := closedRel_of_not_affected hna₁ h1
    obtain ⟨r₂, hraw₂, hsub₂⟩ := closedRel_of_not_affected hna₂ h2
    obtain ⟨_, _, hsomeA, hsomeB⟩ := hcore.charsCore.2.2.2 rs hrs
    cases hlkA : c.table.lookupRole rs.1 with
    | none => rw [hlkA] at hsomeA; simp at hsomeA
    | some a =>
      cases hlkB : c.table.lookupRole rs.2 with
      | none => rw [hlkB] at hsomeB; simp at hsomeB
      | some b =>
        have halt : a < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkA)
        have hblt : b < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkB)
        have haeq : c.role a = rs.1 := c.role_eq_of_getElem? (Table.lookupRole_spec hlkA)
        have hbeq : c.role b = rs.2 := c.role_eq_of_getElem? (Table.lookupRole_spec hlkB)
        have hinvA := c.index_inverse_sound halt
        have hinvB := c.index_inverse_sound hblt
        have hinvAeq : c.role (c.index.inverse.getD a a) = flipRole rs.1 := by
          have h2 := hinvA.2
          change c.role (c.index.inverse.getD a a) = flipRole (c.role a) at h2
          rw [h2, haeq]
        have hinvBeq : c.role (c.index.inverse.getD b b) = flipRole rs.2 := by
          have h2 := hinvB.2
          change c.role (c.index.inverse.getD b b) = flipRole (c.role b) at h2
          rw [h2, hbeq]
        rcases hraw₁ with ⟨rfl, ρ₁, hρ₁, hcr₁⟩ | ⟨g₁, k₁, w₁, hy₁, e₁, he₁, hg₁, _, hcr₁⟩ |
          ⟨g₁, k₁, u₁, hx₁, e₁, he₁, hg₁, _, hcr₁⟩ | ⟨rnom₁, hy₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩ |
          ⟨rnom₁, hx₁, e₁, he₁, ⟨hnom₁, hnc₁⟩, hcr₁⟩
        · -- Self-loop on `x = y`
          have hsupA := superRoles_of_roleSubStar c hcore.canon
            (hcl.loopsWf _ x.2.active ρ₁ hρ₁) halt (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
          have haLoop := hcl.loopsUpClosed _ x.2.active ρ₁ hρ₁ a hsupA
          rcases hraw₂ with ⟨_, ρ₂, hρ₂, hcr₂⟩ | ⟨g₂, k₂, w₂, hx₂, _⟩ | ⟨g₂, k₂, u₂, hx₂, _⟩ |
            ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ | ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · have hsupB := superRoles_of_roleSubStar c hcore.canon
              (hcl.loopsWf _ x.2.active ρ₂ hρ₂) hblt (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            exact hcl.loopsDisj _ x.2.active rs hrs a b hlkA hlkB
              ⟨haLoop, hcl.loopsUpClosed _ x.2.active ρ₂ hρ₂ b hsupB⟩
          · exact RawObj.child_ne_self x.val g₂ k₂ w₂ hx₂
          · exact RawObj.child_ne_self x.val g₂ k₂ u₂ hx₂
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₂ he₂ hnomX hnom₂ hcanEq).2.1 rs hrs a b hlkA hlkB).2.1 hsupB
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₂ he₂ hnomX hnom₂ hcanEq).2.1 rs hrs a b hlkA hlkB).2.2.2 hsupB
        · -- Forward tree edge `y.val = .child x.val g₁ k₁ w₁`
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
            ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, _⟩ | ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · exact RawObj.child_ne_self x.val g₁ k₁ w₁ (hxyEq ▸ hy₁)
          · rw [hy₁] at hy₂; injection hy₂ with _ hgeq _ _
            have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 halt
              (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            by_cases heq : e₁ = e₂
            · subst heq; exact (hcl.edgeDisj _ x.2.active e₁ he₁ rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
            · exact ((hcl.groupCharNoConflict _ x.2.active e₁ he₁ e₂ he₂
                (hg₁.trans (hgeq.trans hg₂.symm)) heq).2 rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
          · exact RawObj.child_not_mutual hy₁ hx₂
          · rw [hy₁] at hy₂; cases hy₂
          · have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 halt
              (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have htgt := child_edge_target hy₁ he₁ hg₁
            exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₂ he₂ hnom₂ _ x.2.active hnomX hcanEq e₁ he₁ htgt).2
              rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
        · -- Backward tree edge `x.val = .child y.val g₁ k₁ u₁`
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
            ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
            ⟨rnom₂, hx₂, _⟩
          · exact RawObj.child_ne_self y.val g₁ k₁ u₁ (hxyEq.symm ▸ hx₁)
          · exact RawObj.child_not_mutual hy₂ hx₁
          · rw [hx₁] at hx₂; injection hx₂ with _ hgeq _ _
            have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinvA.1
              (by rw [hcr₁, hinvAeq]; exact hsub₁.flip)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            by_cases heq : e₁ = e₂
            · subst heq; exact (hcl.edgeDisj _ y.2.active e₁ he₁ rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩
            · exact ((hcl.groupCharNoConflict _ y.2.active e₁ he₁ e₂ he₂
                (hg₁.trans (hgeq.trans hg₂.symm)) heq).2 rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩
          · have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
            have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinvA.1
              (by rw [hcr₁, hinvAeq]; exact hsub₁.flip)
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
            have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
              hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have htgt := child_edge_target hx₁ he₁ hg₁
            exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₂ he₂ hnom₂ _ y.2.active hnomY hcanEq e₁ he₁ htgt).2
              rs hrs a b hlkA hlkB).2.1 ⟨hsupA, hsupB⟩
          · rw [hx₁] at hx₂; cases hx₂
        · -- Forward nominal edge
          have hwf₁ := hcl.outWf _ x.2.active e₁ he₁
          have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 halt
            (hcr₁.symm ▸ haeq.symm ▸ hsub₁)
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, _⟩ |
            ⟨g₂, k₂, u₂, hx₂, e₂, he₂, hg₂, _, hcr₂⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
            ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · subst hxyEq
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hy₁
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).2.1 rs hrs a b hlkA hlkB).1 hsupA
          · rw [hy₁] at hy₂; cases hy₂
          · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
            have hcanEq : canonNom c st crit (objProj y) = canonNom c st crit e₁.target :=
              hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            have htgt := child_edge_target hx₂ he₂ hg₂
            exact ((hcl.nomEdgeNoChar.2.2.1 _ x.2.active e₁ he₁ hnom₁ _ y.2.active hnomY hcanEq e₂ he₂ htgt).2
              rs hrs a b hlkA hlkB).2.2.2 ⟨hsupB, hsupA⟩
          · rw [hy₁] at hy₂; injection hy₂ with hrnomEq; subst hrnomEq
            have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            have hcanEq : canonNom c st crit e₁.target = canonNom c st crit e₂.target :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.2.1 _ x.2.active e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq).2
              rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
          · have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₂
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₁
            have hcan1 : canonNom c st crit (objProj x) = canonNom c st crit e₂.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj y) :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanY.symm
            exact ((hcl.nomEdgeNoChar.2.2.2 _ x.2.active hnomX e₁ he₁ hnom₁ _ y.2.active hnomY e₂ he₂ hnom₂ hcan1 hcan2).2
              rs hrs a b hlkA hlkB).1 ⟨hsupA, hsupB⟩
        · -- Backward nominal edge
          have hwf₁ := hcl.outWf _ y.2.active e₁ he₁
          have hsupA := superRoles_of_roleSubStar c hcore.canon hwf₁.2.1 hinvA.1
            (by rw [hcr₁, hinvAeq]; exact hsub₁.flip)
          rcases hraw₂ with ⟨hxyEq, _⟩ | ⟨g₂, k₂, w₂, hy₂, e₂, he₂, hg₂, _, hcr₂⟩ |
            ⟨g₂, k₂, u₂, hx₂, _⟩ | ⟨rnom₂, hy₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩ |
            ⟨rnom₂, hx₂, e₂, he₂, ⟨hnom₂, hnc₂⟩, hcr₂⟩
          · subst hxyEq
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            exact ((hcl.nomEdgeNoChar.1 _ x.2.active e₁ he₁ hnomX hnom₁ hcanEq).2.1 rs hrs a b hlkA hlkB).2.2.1 hsupA
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
            have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e₁.target :=
              hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).symm
            have htgt := child_edge_target hy₂ he₂ hg₂
            exact ((hcl.nomEdgeNoChar.2.2.1 _ y.2.active e₁ he₁ hnom₁ _ x.2.active hnomX hcanEq e₂ he₂ htgt).2
              rs hrs a b hlkA hlkB).2.2.1 ⟨hsupB, hsupA⟩
          · rw [hx₁] at hx₂; cases hx₂
          · have hwf₂ := hcl.outWf _ x.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hblt
              (hcr₂.symm ▸ hbeq.symm ▸ hsub₂)
            obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx₁
            obtain ⟨_, hnomY, hcanY⟩ := nom_validObj_canon hy₂
            have hcan1 : canonNom c st crit (objProj y) = canonNom c st crit e₂.target :=
              hcanY.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            have hcan2 : canonNom c st crit e₁.target = canonNom c st crit (objProj x) :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).trans hcanX.symm
            exact ((hcl.nomEdgeNoChar.2.2.2 _ y.2.active hnomY e₁ he₁ hnom₁ _ x.2.active hnomX e₂ he₂ hnom₂ hcan1 hcan2).2
              rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩
          · rw [hx₁] at hx₂; injection hx₂ with hrnomEq; subst hrnomEq
            have hwf₂ := hcl.outWf _ y.2.active e₂ he₂
            have hsupB := superRoles_of_roleSubStar c hcore.canon hwf₂.2.1 hinvB.1
              (by rw [hcr₂, hinvBeq]; exact hsub₂.flip)
            have hcanEq : canonNom c st crit e₁.target = canonNom c st crit e₂.target :=
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₁ he₁) hnom₁).trans hnc₁).trans
              ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ y.2.active e₂ he₂) hnom₂).trans hnc₂).symm
            exact ((hcl.nomEdgeNoChar.2.1 _ y.2.active e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq).2
              rs hrs a b hlkA hlkB).2 ⟨hsupA, hsupB⟩

/-! ### 5. Cardinality (`AtLeast` / `AtMost`) and `mergeCandidates` -/

theorem roleSubStar_of_superRoles (c : CoreTBox p) {ρ s : Nat}
    (h : s ∈ (c.index.superRoles.getD ρ #[]).toList) :
    RoleSubStar p (c.role ρ) (c.role s) :=
  c.index_superRoles_rel (RoleSubStar p) RoleSubStar.refl
    (fun h1 h2 => h1.trans h2)
    (fun hmem => .step (.refl _) hmem)
    (fun hmem => .stepConv (.refl _) (by simpa [flipRole_flip] using hmem))
    h

/-- Object-quantifier nesting depth of a `Concept`; preserved identically by `Concept.dual`. -/
def objQuantDepth : Concept → Nat
  | .top | .bottom | .lit .. | .nom .. | .self ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMin .. | .dataMax .. => 0
  | .conj a b | .disj a b => max (objQuantDepth a) (objQuantDepth b)
  | .some _ c | .all _ c | .min _ _ c | .max _ _ c => 1 + objQuantDepth c

theorem objQuantDepth_dual : ∀ c : Concept, objQuantDepth c.dual = objQuantDepth c
  | .top | .bottom | .lit .. | .nom .. | .self ..
  | .dataSome .. | .dataAll .. | .dataValue .. | .dataMax .. => by
    simp [Concept.dual, objQuantDepth]
  | .dataMin n dp d => by cases n <;> simp [Concept.dual, objQuantDepth]
  | .conj a b => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual a, objQuantDepth_dual b]
  | .disj a b => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual a, objQuantDepth_dual b]
  | .some r c => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual c]
  | .all r c => by
    simp only [Concept.dual, objQuantDepth, objQuantDepth_dual c]
  | .min n r c => by
    cases n <;> simp [Concept.dual, objQuantDepth]
  | .max n r c => by
    simp [Concept.dual, objQuantDepth]

private theorem forIn_list_yield_eq_foldl {α β : Type} (xs : List α) (init : β) (f : α → β → β) :
    (forIn (m := Id) xs init fun a b => pure (.yield (f a b))) =
      xs.foldl (fun b a => f a b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [forIn, List.forIn'_cons, Pure.pure, Bind.bind, List.foldl_cons]
    exact ih (f a init)

private theorem list_nodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨hna, hndr⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hndr⟩
    intro hm
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    exact hna (hinj b a hfab ▸ hb)

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem length_flatMap_le_foldl {α β : Type} (g : α → List β) (f : α → Nat)
    (hbound : ∀ x, (g x).length ≤ f x) (xs : List α) :
    (xs.flatMap g).length ≤ xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f rest (f a)]
    have ha := hbound a
    omega

private theorem mergeCandidates_map_spec (c : CoreTBox p) (st : State) (v s d : Nat) :
    let groups : Std.HashMap Nat Nat := (st.out.getD v #[]).foldl (init := {}) fun groups edge =>
      if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
        groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
      else groups
    let self := if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0
    mergeCandidates c c.index st v s d =
      self + groups.toArray.toList.foldl (fun n entry => n + entry.2) 0 ∧
    (∀ e ∈ (st.out.getD v #[]).toList,
      (c.index.superRoles.getD e.role #[]).contains s = true →
      (st.labels.getD e.target {}).contains d = true →
      ∃ cnt, groups[e.group]? = some cnt ∧ e.count ≤ cnt) ∧
    (∀ g cnt, groups[g]? = some cnt →
      ∃ e ∈ (st.out.getD v #[]).toList,
        e.group = g ∧ (c.index.superRoles.getD e.role #[]).contains s = true ∧
        (st.labels.getD e.target {}).contains d = true ∧ e.count ≤ cnt) := by
  have heqMC :
      mergeCandidates c c.index st v s d =
        (if (st.loops.getD v {}).contains s && (st.labels.getD v {}).contains d then 1 else 0) +
        ((st.out.getD v #[]).foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
          if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
            groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
          else groups).toArray.toList.foldl (fun n entry => n + entry.2) 0 := by
    unfold mergeCandidates
    simp only [Id.run, Pure.pure, Bind.bind, ← Array.foldl_toList]
    rw [← Array.forIn_toList]
    have hstep :
        (forIn (m := Id) (st.out.getD v #[]).toList ({} : Std.HashMap Nat Nat) fun edge __s =>
          if ((c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d) = true then
            ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
          else ForInStep.yield __s) =
        (st.out.getD v #[]).toList.foldl (init := ({} : Std.HashMap Nat Nat)) fun groups edge =>
          if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
            groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
          else groups := by
      have hite : (fun (edge : WitnessEdge) (__s : Std.HashMap Nat Nat) =>
            if ((c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d) = true then
              ForInStep.yield (__s.alter edge.group fun old => some (max edge.count (old.getD 0)))
            else ForInStep.yield __s) =
          (fun edge __s => pure (f := Id) (ForInStep.yield (
            if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
              __s.alter edge.group (fun old => some (max edge.count (old.getD 0)))
            else __s))) := by
        funext edge __s; split <;> rfl
      rw [hite]
      exact forIn_list_yield_eq_foldl ..
    rw [hstep]
    exact foldl_add_shift Prod.snd _ _
  have hfold : ∀ (es : List WitnessEdge) (m : Std.HashMap Nat Nat),
      (∀ (g cnt : Nat), m[g]? = some cnt →
        ∃ e ∈ (st.out.getD v #[]).toList,
          e.group = g ∧ (c.index.superRoles.getD e.role #[]).contains s = true ∧
          (st.labels.getD e.target {}).contains d = true ∧ e.count ≤ cnt) →
      (∀ e ∈ es, e ∈ (st.out.getD v #[]).toList) →
      let m' := es.foldl (init := m) fun groups edge =>
        if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
          groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
        else groups
      (∀ (g cnt : Nat), m[g]? = some cnt → ∃ cnt', m'[g]? = some cnt' ∧ cnt ≤ cnt') ∧
      (∀ e ∈ es, (c.index.superRoles.getD e.role #[]).contains s = true →
        (st.labels.getD e.target {}).contains d = true →
        ∃ cnt, m'[e.group]? = some cnt ∧ e.count ≤ cnt) ∧
      (∀ (g cnt : Nat), m'[g]? = some cnt →
        ∃ e ∈ (st.out.getD v #[]).toList,
          e.group = g ∧ (c.index.superRoles.getD e.role #[]).contains s = true ∧
          (st.labels.getD e.target {}).contains d = true ∧ e.count ≤ cnt) := by
    intro es
    induction es with
    | nil =>
      intro m hm _
      exact ⟨fun g cnt h => ⟨cnt, h, Nat.le_refl _⟩, fun _ h => by simp at h, hm⟩
    | cons e rest ih =>
      intro m hm hsub
      simp only [List.foldl_cons]
      have heMem := hsub e (List.mem_cons_self ..)
      have hrestSub : ∀ e' ∈ rest, e' ∈ (st.out.getD v #[]).toList :=
        fun e' h => hsub e' (List.mem_cons_of_mem _ h)
      by_cases hcond : ((c.index.superRoles.getD e.role #[]).contains s &&
          (st.labels.getD e.target {}).contains d) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp hcond
        let m1 := m.alter e.group (fun old => some (max e.count (old.getD 0)))
        have hm1_get : ∀ g, m1[g]? =
            if g == e.group then some (max e.count (m[e.group]?.getD 0)) else m[g]? := by
          intro g
          dsimp only [m1]
          rw [Std.HashMap.getElem?_alter]
          by_cases hge : e.group == g
          · have heq : e.group = g := by simpa using hge
            subst heq
            simp
          · have hne : e.group ≠ g := by simpa using hge
            have hge' : (g == e.group) = false := beq_false_of_ne (Ne.symm hne)
            simp [hge, hge']
        have hm1_inv : ∀ g cnt, m1[g]? = some cnt →
            ∃ e' ∈ (st.out.getD v #[]).toList,
              e'.group = g ∧ (c.index.superRoles.getD e'.role #[]).contains s = true ∧
              (st.labels.getD e'.target {}).contains d = true ∧ e'.count ≤ cnt := by
          intro g cnt hget
          rw [hm1_get] at hget
          by_cases hge : g = e.group
          · subst hge
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
            exact ⟨e, heMem, rfl, hs, hd, hget ▸ Nat.le_max_left ..⟩
          · have hbf : (g == e.group) = false := beq_false_of_ne hge
            rw [hbf] at hget; simp only [Bool.false_eq_true, ↓reduceIte] at hget
            exact hm g cnt hget
        obtain ⟨hmono, hrestE, hinv⟩ := ih m1 hm1_inv hrestSub
        refine ⟨?_, ?_, hinv⟩
        · intro g cnt hg
          by_cases hge : g = e.group
          · subst hge
            have h1 : m1[e.group]? = some (max e.count (m[e.group]?.getD 0)) := by simp [hm1_get]
            obtain ⟨cnt', hcnt', hle⟩ := hmono e.group _ h1
            rw [hg, Option.getD_some] at hle
            exact ⟨cnt', hcnt', Nat.le_trans (Nat.le_max_right ..) hle⟩
          · have h1 : m1[g]? = some cnt := by
              rw [hm1_get, beq_false_of_ne hge]; exact hg
            exact hmono g cnt h1
        · intro e' he' hs' hd'
          rcases List.mem_cons.mp he' with rfl | hmemR
          · have h1 : m1[e'.group]? = some (max e'.count (m[e'.group]?.getD 0)) := by simp [hm1_get]
            obtain ⟨cnt', hcnt', hle⟩ := hmono e'.group _ h1
            exact ⟨cnt', hcnt', Nat.le_trans (Nat.le_max_left ..) hle⟩
          · exact hrestE e' hmemR hs' hd'
      · have hcf : ((c.index.superRoles.getD e.role #[]).contains s &&
            (st.labels.getD e.target {}).contains d) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hmono, hrestE, hinv⟩ := ih m hm hrestSub
        refine ⟨hmono, ?_, hinv⟩
        intro e' he' hs' hd'
        rcases List.mem_cons.mp he' with rfl | hmemR
        · exact absurd (Bool.and_eq_true_iff.mpr ⟨hs', hd'⟩) hcond
        · exact hrestE e' hmemR hs' hd'
  have hmain := hfold (st.out.getD v #[]).toList {} (fun _ _ h => by simp at h) (fun _ h => h)
  refine ⟨heqMC, ?_, ?_⟩
  · simpa [← Array.foldl_toList] using hmain.2.1
  · simpa [← Array.foldl_toList] using hmain.2.2

theorem unravel_atMost {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    {x : UnravelObj c st crit v₀ hcl} {j m s d : Nat}
    (hj : j ∈ st.labels.getD (objProj x) {})
    (hnd : c.table.nodes.getD j .top = .max m s d)
    (ih_nd : ∀ y : UnravelObj c st crit v₀ hcl,
      (∃ nd ∈ st.labels.getD (objProj y) {}, c.concept nd = (c.concept d).dual) →
      ¬ holds (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d)) :
    ¬ AtLeast (m + 1) (fun y =>
      ClosedRel c st crit v₀ hcl (c.role s) x y ∧
      holds (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d)) := by
  classical
  rintro ⟨xs, hlen, hndXs, hqual⟩
  have hna := hcl.maxNotAffected _ x.2.active j hj m s d hnd
  have hslt : s < c.table.roles.size := by
    have hjlt := hcl.labelInBounds _ x.2.active j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
    have hget : c.table.nodes[j] = .max m s d := by
      simpa [Array.getD_eq_getD_getElem?, hjN] using hnd
    rw [hget] at hok
    obtain ⟨_, rr, _, hrr, _, _⟩ := hok
    exact Table.lt_of_getElem? hrr
  have hinvS := c.index_inverse_sound hslt
  -- Case split on whether `x` is a nominal node or a non-nominal tree node.
  by_cases hnomX : hasPosNom c st (objProj x)
  · -- Case 1: `x` is a canonical nominal node `.nom r`
    obtain ⟨r, hxNom⟩ := (x.2.hasPosNom_iff).mp hnomX
    have hxProj : objProj x = r := by simp [objProj, hxNom, rawProj]
    have ⟨hnoInn, hnoLoop, hOutBound⟩ :=
      hcl.nomCoLe _ x.2.active hnomX j hj m s d hnd
    -- Build explicit upper-bound list `U_nom : List RawObj` of length ≤ `m`.
    let edgeObjs (e : WitnessEdge) : List RawObj :=
      if (c.index.superRoles.getD e.role #[]).contains s then
        if h : e ∈ (st.out.getD (objProj x) #[]).toList then
          if hnomE : hasPosNom c st e.target then
            [.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e h) hnomE)]
          else
            (List.range e.count).map fun k => .child x.val e.group k e.target
        else []
      else []
    let U : List RawObj := (st.out.getD (objProj x) #[]).toList.flatMap edgeObjs
    have hUlen : U.length ≤ m := by
      have hstep : ∀ e ∈ (st.out.getD (objProj x) #[]).toList,
          (edgeObjs e).length ≤
            if (c.index.superRoles.getD e.role #[]).contains s then e.count else 0 := by
        intro e he
        dsimp only [edgeObjs]
        by_cases hc : (c.index.superRoles.getD e.role #[]).contains s = true
        · simp only [hc, he, ↓reduceIte, ↓reduceDIte]
          by_cases hnomE : hasPosNom c st e.target
          · simp only [hnomE, ↓reduceDIte, List.length_singleton]
            exact (hcl.outWf _ x.2.active e he).2.2.1
          · simp [hnomE]
        · have hcf : (c.index.superRoles.getD e.role #[]).contains s = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.le_refl]
      have h1 : ∀ (es : List WitnessEdge),
          (∀ e ∈ es, (edgeObjs e).length ≤ if (c.index.superRoles.getD e.role #[]).contains s then e.count else 0) →
          (es.flatMap edgeObjs).length ≤
            es.foldl (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 := by
        intro es hes
        induction es with
        | nil => simp
        | cons e rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.foldl_cons]
          have hshift : ∀ (init : Nat) (ls : List WitnessEdge),
              ls.foldl (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) init =
              init + ls.foldl (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 := by
            intro init ls
            induction ls generalizing init with
            | nil => simp
            | cons a tl ihl =>
              simp only [List.foldl_cons]
              by_cases hca : (c.index.superRoles.getD a.role #[]).contains s = true
              · simp only [hca, ↓reduceIte, Nat.zero_add]
                rw [ihl (init + a.count), ihl a.count, Nat.add_assoc]
              · have hcaf : (c.index.superRoles.getD a.role #[]).contains s = false := Bool.eq_false_iff.mpr hca
                simp only [hcaf, Bool.false_eq_true, ↓reduceIte]
                exact ihl init
          have heB := hes e (List.mem_cons_self ..)
          have hrB := ih (fun e' h => hes e' (List.mem_cons_of_mem _ h))
          by_cases hce : (c.index.superRoles.getD e.role #[]).contains s = true
          · simp only [hce, ↓reduceIte, Nat.zero_add] at heB ⊢
            rw [hshift e.count rest]; omega
          · have hcef : (c.index.superRoles.getD e.role #[]).contains s = false := Bool.eq_false_iff.mpr hce
            simp only [hcef, Bool.false_eq_true, ↓reduceIte] at heB ⊢
            omega
      have hOutBound' : (st.out.getD (objProj x) #[]).foldl
          (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ m :=
        hOutBound
      have hbound' : (st.out.getD (objProj x) #[]).toList.foldl
          (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ m := by
        simpa [← Array.foldl_toList] using hOutBound'
      exact Nat.le_trans (h1 _ hstep) hbound'
    have hsubU : ∀ raw ∈ xs.map Subtype.val, raw ∈ U := by
      intro raw hraw
      obtain ⟨y, hyXs, rfl⟩ := List.mem_map.mp hraw
      obtain ⟨hrel, _⟩ := hqual y hyXs
      obtain ⟨r₀, hrawRel, hsub⟩ := closedRel_of_not_affected hna hrel
      rcases hrawRel with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hyChild, e, he, hg, hk, hcr⟩ |
        ⟨g, k, u, hxChild, _⟩ | ⟨rnom, hyNom, e, he, ⟨hnomE, hcanon⟩, hcr⟩ |
        ⟨rnom, hxN, e, he, ⟨hnomE, hcanon⟩, hcr⟩
      · have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ hρ) hslt (hcr.symm ▸ hsub)
        exact absurd hsup (hnoLoop ρ hρ)
      · have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hslt (hcr.symm ▸ hsub)
        have hcon : (c.index.superRoles.getD e.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup)
        have ht := rawRel_child_target_eq hyChild he hg
        have hnoNomT : ¬ hasPosNom c st e.target := by
          rw [ht]
          intro hn
          obtain ⟨r', hr'⟩ := (y.2.hasPosNom_iff).mp hn
          rw [hyChild] at hr'; cases hr'
        refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
        dsimp only [edgeObjs]
        simp only [hcon, he, hnoNomT, ↓reduceIte, ↓reduceDIte, List.mem_map, List.mem_range]
        refine ⟨k, hk, ?_⟩
        have hwEq : e.target = w := by simpa [objProj, hyChild, rawProj] using ht
        rw [hyChild, hwEq, hg]
      · rw [hxNom] at hxChild; cases hxChild
      · have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hslt (hcr.symm ▸ hsub)
        have hcon : (c.index.superRoles.getD e.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup)
        refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
        dsimp only [edgeObjs]
        simp only [hcon, he, hnomE, ↓reduceIte, ↓reduceDIte, List.mem_singleton]
        rw [hyNom, hcanon]
      · -- Backward nominal edge: `e.target` is active with `labels[e.target] = labels[r]`!
        have hwAct := hcl.activeOut _ y.2.active e he
        have hwf := hcl.outWf _ y.2.active e he
        have hsp := nomCanon_spec c hcl hwAct hnomE
        have hjW : j ∈ st.labels.getD e.target {} := by
          simp only [objProj, hxN, rawProj, ← hcanon] at hj
          exact (hsp.2.2 j).mpr hj
        have hnoInnW := (hcl.nomCoLe _ hwAct hnomE j hjW m s d hnd).1
        have hinvE := c.index_inverse_sound hwf.2.1
        have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
          have h2 := hinvE.2
          change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
          rw [h2, hcr, flipRole_flip]
        have hsup := superRoles_of_roleSubStar c hcore.canon hinvE.1 hslt (hinvRole.symm ▸ hsub)
        obtain ⟨hnomY, ⟨j0, hj0, a0, hnd0, hno0⟩, hminC, e', he', hsup', htgt'⟩ := hnoInnW e.role (objProj y) hwf.2.2.2.1 hsup
        have hcanEq : nomCanon c st crit e.target hcl hwAct hnomE = e.target := by
          have hms := minNat_spec (nomCanon_exists c hcl hwAct hnomE)
          obtain ⟨jn, hjn, hjnLt, ⟨an, hcanA⟩, hnoN, _⟩ := hms
          have hndN : c.table.nodes.getD jn .top = .atom (.nom an true) := by
            have hjN : jn < c.table.nodes.size := c.wf.size ▸ hjnLt
            have hok := c.wf.nodes jn hjN
            unfold Table.NodeOK at hok
            rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjnLt] at hok
            have hcj : c.table.concepts[jn] = .nom an true := by
              simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjnLt] using hcanA
            rw [hcj] at hok
            cases hn : c.table.nodes[jn] <;> simp [hn] at hok
            · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjN, hn]; simp [hok]
            all_goals obtain ⟨_, _, _, _, _, heq⟩ := hok; cases heq
          have hle1 : e.target ≤ nomCanon c st crit e.target hcl hwAct hnomE :=
            hminC jn hjn an _ hndN hnoN
          have hle2 : nomCanon c st crit e.target hcl hwAct hnomE ≤ e.target := by
            have hj0Lt : j0 < c.table.concepts.size := hcl.labelInBounds e.target hwAct j0 hj0
            have hcj0 : c.concept j0 = .nom a0 true := by
              have hj0N : j0 < c.table.nodes.size := c.wf.size ▸ hj0Lt
              have hok := c.wf.nodes j0 hj0N
              unfold Table.NodeOK at hok
              rw [Array.getElem?_eq_getElem hj0N, Array.getElem?_eq_getElem hj0Lt] at hok
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj0N, Option.getD_some] at hnd0
              dsimp only at hok
              rw [hnd0] at hok
              simpa [CoreTBox.concept, Array.getD_eq_getD_getElem?, hj0Lt] using hok
            exact minNat_le (nomCanon_exists c hcl hwAct hnomE) ⟨j0, hj0, hj0Lt, ⟨a0, hcj0⟩, hno0, hwAct⟩
          exact Nat.le_antisymm hle2 hle1
        have hxEq : objProj x = e.target := by
          simp only [objProj, hxN, rawProj, ← hcanon, hcanEq]
        have he'X : e' ∈ (st.out.getD (objProj x) #[]).toList := hxEq.symm ▸ he'
        have hcon' : (c.index.superRoles.getD e'.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup')
        obtain ⟨ry, hyNom⟩ := (y.2.hasPosNom_iff).mp hnomY
        have hyCan : nomCanon c st crit ry hcl (by simpa [objProj, hyNom, rawProj] using y.2.active)
            (by simpa [objProj, hyNom, rawProj] using hnomY) = ry := by
          rcases y with ⟨yRaw, hyV⟩
          dsimp only at hyNom
          subst hyNom
          cases hyV with
          | nom _ _ _ hc' => exact hc'
        have hlabIff : ∀ k, k ∈ st.labels.getD e'.target {} ↔ k ∈ st.labels.getD (objProj y) {} := by
          rcases htgt' with heq | ⟨jn, hjnY, an, hndJn, hjnT⟩
          · rw [heq]; exact fun _ => Iff.rfl
          · obtain ⟨ry1, hno1, _, hiff1⟩ := hcl.nomCoo (objProj y) y.2.active jn hjnY an hndJn
            obtain ⟨ry2, hno2, _, hiff2⟩ := hcl.nomCoo e'.target (hcl.activeOut _ x.2.active e' he'X) jn hjnT an hndJn
            have hreq : ry2 = ry1 := Option.some.inj (hno2.symm.trans hno1)
            subst hreq
            exact fun k => (hiff2 k).trans (hiff1 k).symm
        have hnomT' : hasPosNom c st e'.target := by
          obtain ⟨jn, hjn, hjLt, hnomJ⟩ := hnomY
          exact ⟨jn, (hlabIff jn).mpr hjn, hjLt, hnomJ⟩
        refine List.mem_flatMap.mpr ⟨e', he'X, ?_⟩
        dsimp only [edgeObjs]
        simp only [hcon', he'X, hnomT', ↓reduceIte, ↓reduceDIte, List.mem_singleton]
        have hcanT' : nomCanon c st crit e'.target hcl (hcl.activeOut _ x.2.active e' he'X) hnomT' = ry := by
          have := nomCanon_eq_of_labels_iff c hcl (hcl.activeOut _ x.2.active e' he'X)
            (by simpa [objProj, hyNom, rawProj] using y.2.active) hnomT'
            (by simpa [objProj, hyNom, rawProj] using hnomY)
            (by simpa [objProj, hyNom, rawProj] using hlabIff)
          exact this.trans hyCan
        rw [hyNom, hcanT']
    have hndMap : (xs.map Subtype.val).Nodup :=
      list_nodup_map_inj (fun _ _ h => Subtype.ext h) hndXs
    have hle := hndMap.length_le_of_subset hsubU
    rw [List.length_map, hlen] at hle
    omega
  · -- Case 2: `x` is non-nominal (`.root` or `.child parent g₀ k₀ w₀`)
    have hmcBound := hcl.maxBound _ x.2.active j hj m s d hnd
    have ⟨hmcEq, hmcMem, hmcOrig⟩ := mergeCandidates_map_spec c st (objProj x) s d
    let groups : Std.HashMap Nat Nat := (st.out.getD (objProj x) #[]).foldl (init := {}) fun groups edge =>
      if (c.index.superRoles.getD edge.role #[]).contains s && (st.labels.getD edge.target {}).contains d then
        groups.alter edge.group (fun old => some (max edge.count (old.getD 0)))
      else groups
    let groupObjs (entry : Nat × Nat) : List RawObj :=
      if h : ∃ e ∈ (st.out.getD (objProj x) #[]).toList, e.group = entry.1 then
        let e := Classical.choose h
        let he := (Classical.choose_spec h).1
        if hnomE : hasPosNom c st e.target then
          [.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE)]
        else
          (List.range entry.2).map fun k => .child x.val entry.1 k e.target
      else []
    let U_groups : List RawObj := groups.toArray.toList.flatMap groupObjs
    let U_self : List RawObj :=
      if (st.loops.getD (objProj x) {}).contains s && (st.labels.getD (objProj x) {}).contains d then
        [x.val]
      else []
    let U_parent : List RawObj :=
      match x.val with
      | .child parent _ _ _ => if mergeCandidates c c.index st (objProj x) s d < m then [parent] else []
      | _ => []
    let U : List RawObj := U_parent ++ U_self ++ U_groups
    have hUgroupsLen : U_groups.length ≤ groups.toArray.toList.foldl (fun n entry => n + entry.2) 0 := by
      have haux : ∀ (entries : List (Nat × Nat)),
          (∀ entry ∈ entries, entry ∈ groups.toArray.toList) →
          (entries.flatMap groupObjs).length ≤ entries.foldl (fun n entry => n + entry.2) 0 := by
        intro entries hentries
        induction entries with
        | nil => simp
        | cons entry rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift Prod.snd rest entry.2]
          have hmemA := hentries entry (List.mem_cons_self ..)
          have hget : groups[entry.1]? = some entry.2 := by
            rw [Std.HashMap.toList_toArray] at hmemA
            exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hmemA
          obtain ⟨e₀, he₀, hg₀, _, _, hcnt₀⟩ := hmcOrig entry.1 entry.2 hget
          have hcntPos : 1 ≤ entry.2 := Nat.le_trans (hcl.outWf _ x.2.active e₀ he₀).2.2.1 hcnt₀
          have hlenE : (groupObjs entry).length ≤ entry.2 := by
            dsimp only [groupObjs]
            split
            · split
              · simpa using hcntPos
              · simp
            · simp
          have hlenR := ih (fun a ha => hentries a (List.mem_cons_of_mem _ ha))
          omega
      exact haux groups.toArray.toList (fun _ h => h)
    have hUlen : U.length ≤ m := by
      have hmcBound' : mergeCandidates c c.index st (objProj x) s d ≤ m := hmcBound
      have hselfLen : U_self.length =
          if (st.loops.getD (objProj x) {}).contains s && (st.labels.getD (objProj x) {}).contains d then 1 else 0 := by
        dsimp only [U_self]; split <;> rfl
      have hparentLen : U_parent.length ≤
          if mergeCandidates c c.index st (objProj x) s d < m then 1 else 0 := by
        dsimp only [U_parent]
        cases hx : x.val with
        | root => simp
        | nom _ => simp
        | child _ _ _ _ =>
          by_cases hlt : mergeCandidates c c.index st (objProj x) s d < m
          · simp [hlt]
          · simp [hlt]
      have hUeq : U.length = U_parent.length + U_self.length + U_groups.length := by
        simp [U, List.length_append, Nat.add_assoc]
      have hmcEq' : mergeCandidates c c.index st (objProj x) s d =
          U_self.length + groups.toArray.toList.foldl (fun n entry => n + entry.2) 0 := by
        rw [hselfLen]; exact hmcEq
      by_cases hlt : mergeCandidates c c.index st (objProj x) s d < m
      · simp only [hlt, ↓reduceIte] at hparentLen; omega
      · simp only [hlt, ↓reduceIte] at hparentLen; omega
    have hsubU : ∀ raw ∈ xs.map Subtype.val, raw ∈ U := by
      intro raw hraw
      obtain ⟨y, hyXs, rfl⟩ := List.mem_map.mp hraw
      obtain ⟨hrel, hyD⟩ := hqual y hyXs
      obtain ⟨r₀, hrawRel, hsub⟩ := closedRel_of_not_affected hna hrel
      rcases hrawRel with ⟨rfl, ρ, hρ, hcr⟩ | ⟨g, k, w, hyChild, e, he, hg, hk, hcr⟩ |
        ⟨g, k, u, hxChild, e, he, hg, hk, hcr⟩ | ⟨rnom, hyNom, e, he, ⟨hnomE, hcanon⟩, hcr⟩ |
        ⟨rnom, hxN, _, _, _, _⟩
      · -- Self-loop on `x = y`
        have hsup := superRoles_of_roleSubStar c hcore.canon
          (hcl.loopsWf _ x.2.active ρ hρ) hslt (hcr.symm ▸ hsub)
        have hsLoop := hcl.loopsUpClosed _ x.2.active ρ hρ s hsup
        have hdMem : d ∈ st.labels.getD (objProj x) {} := by
          rcases hcl.maxLoopDecided _ x.2.active j hj m s d hnd hsLoop with hd | hndE
          · exact hd
          · exact absurd hyD (ih_nd x hndE)
        have hsC : (st.loops.getD (objProj x) {}).contains s = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hsLoop
        have hdC : (st.labels.getD (objProj x) {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        apply List.mem_append_left
        apply List.mem_append_right
        simp only [U_self, hsC, hdC, Bool.and_self, ↓reduceIte, List.mem_singleton]
      · -- Forward tree edge `y.val = .child x.val g k w`
        have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hslt (hcr.symm ▸ hsub)
        have ht := rawRel_child_target_eq hyChild he hg
        have hdMem : d ∈ st.labels.getD e.target {} := by
          rcases hcl.maxOutDecided _ x.2.active j hj m s d hnd e he hsup with hd | hndE
          · exact hd
          · rw [ht] at hndE; exact absurd hyD (ih_nd y hndE)
        have hsC : (c.index.superRoles.getD e.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup)
        have hdC : (st.labels.getD e.target {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        obtain ⟨cnt, hcntGet, hcntLe⟩ := hmcMem e he hsC hdC
        have hmemArr : (e.group, cnt) ∈ groups.toArray.toList := by
          rw [Std.HashMap.toList_toArray]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hcntGet
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(e.group, cnt), hmemArr, ?_⟩
        dsimp only [groupObjs]
        have hex : ∃ e' ∈ (st.out.getD (objProj x) #[]).toList, e'.group = e.group := ⟨e, he, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heCh := Classical.choose_spec hex
        have htEq : (Classical.choose hex).target = e.target :=
          hcl.groupTargetEq _ x.2.active _ heCh.1 e he heCh.2
        have hnoNomT : ¬ hasPosNom c st (Classical.choose hex).target := by
          rw [htEq, ht]
          intro hn
          obtain ⟨r', hr'⟩ := (y.2.hasPosNom_iff).mp hn
          rw [hyChild] at hr'; cases hr'
        simp only [hnoNomT, ↓reduceDIte, List.mem_map, List.mem_range]
        refine ⟨k, Nat.lt_of_lt_of_le hk hcntLe, ?_⟩
        have hwEq : e.target = w := by simpa [objProj, hyChild, rawProj] using ht
        rw [htEq, hwEq, hg, hyChild]
      · -- Backward tree edge `x.val = .child y.val g k u` (unique parent!)
        have hlt : mergeCandidates c c.index st (objProj x) s d < m := by
          by_cases heqM : mergeCandidates c c.index st (objProj x) s d = m
          · exfalso
            have ht := rawRel_child_target_eq (x := y) (y := x) hxChild he hg
            have hwf := hcl.outWf _ y.2.active e he
            have hinvRole : c.role (c.index.inverse.getD s s) = flipRole (c.role s) := hinvS.2
            have hsupInv := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinvS.1
              (by rw [hcr, hinvRole]; exact hsub.flip)
            have hjT : j ∈ st.labels.getD e.target {} := ht.symm ▸ hj
            have hmcT : mergeCandidates c c.index st e.target s d = m := ht.symm ▸ heqM
            have ⟨_, hndY⟩ := hcl.maxTightParent _ y.2.active e he (ht ▸ hnomX) j hjT m s d hnd hmcT hsupInv
            exact ih_nd y hndY hyD
          · have hmcBound' : mergeCandidates c c.index st (objProj x) s d ≤ m := hmcBound
            omega
        apply List.mem_append_left
        apply List.mem_append_left
        dsimp only [U_parent]
        rw [hxChild]
        simp [hlt]
      · -- Forward nominal edge `y.val = .nom rnom`
        have hwf := hcl.outWf _ x.2.active e he
        have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hslt (hcr.symm ▸ hsub)
        have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
        have hdMem : d ∈ st.labels.getD e.target {} := by
          rcases hcl.maxOutDecided _ x.2.active j hj m s d hnd e he hsup with hd | ⟨nd, hndMem, hndEq⟩
          · exact hd
          · exfalso
            have hndY : nd ∈ st.labels.getD (objProj y) {} := by
              simp only [objProj, hyNom, rawProj, ← hcanon]
              exact (hsp.2.2 nd).mp hndMem
            exact ih_nd y ⟨nd, hndY, hndEq⟩ hyD
        have hsC : (c.index.superRoles.getD e.role #[]).contains s = true :=
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hsup)
        have hdC : (st.labels.getD e.target {}).contains d = true := by
          rw [Std.HashSet.contains_iff_mem]; exact hdMem
        obtain ⟨cnt, hcntGet, _⟩ := hmcMem e he hsC hdC
        have hmemArr : (e.group, cnt) ∈ groups.toArray.toList := by
          rw [Std.HashMap.toList_toArray]
          exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hcntGet
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(e.group, cnt), hmemArr, ?_⟩
        dsimp only [groupObjs]
        have hex : ∃ e' ∈ (st.out.getD (objProj x) #[]).toList, e'.group = e.group := ⟨e, he, rfl⟩
        simp only [hex, ↓reduceDIte]
        have heCh := Classical.choose_spec hex
        have htEq : (Classical.choose hex).target = e.target :=
          hcl.groupTargetEq _ x.2.active _ heCh.1 e he heCh.2
        have hnomCh : hasPosNom c st (Classical.choose hex).target := htEq.symm ▸ hnomE
        simp only [hnomCh, ↓reduceDIte, List.mem_singleton]
        have hcanonEq : nomCanon c st crit (Classical.choose hex).target hcl
            (hcl.activeOut _ x.2.active _ heCh.1) hnomCh = rnom := by
          rw [← hcanon]
          exact nomCanon_eq_of_labels_iff c hcl _ _ _ _ (fun k => by rw [htEq])
        rw [hyNom, hcanonEq]
      · exact absurd ((x.2.hasPosNom_iff).mpr ⟨rnom, hxN⟩) hnomX
    have hndMap : (xs.map Subtype.val).Nodup :=
      list_nodup_map_inj (fun _ _ h => Subtype.ext h) hndXs
    have hle := hndMap.length_le_of_subset hsubU
    rw [List.length_map, hlen] at hle
    omega

/-! ### 6. Truth Lemma (`unravel_holds_label`) -/

private theorem nodeData_mem_of_label (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) {j : Nat}
    (hj : j ∈ st.labels.getD v {}) (hdata : isDataConcept (c.concept j) = true) :
    c.concept j ∈ nodeData c.table st v := by
  unfold nodeData
  have hjl : j ∈ (st.labelList.getD v #[]).toList := (hcl.labelListIff v hv j).mpr hj
  have hjlt := hcl.labelInBounds v hv j hj
  have hcj : c.table.concepts[j]? = some (c.concept j) := by
    rw [Array.getElem?_eq_getElem hjlt]
    simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
  exact List.mem_filterMap.mpr ⟨j, hjl, by simp [hcj, Option.filter, hdata]⟩

private theorem unravel_data_sol {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {x : UnravelObj c st crit v₀ hcl} (hne : nodeData c.table st (objProj x) ≠ []) :
    let ds := nodeData c.table st (objProj x)
    let csp := mkSubjectsDataCSP p [(0, ds)] []
    csp.isSROIQD = true ∧
    solveDataCSP csp = some (nodeDataSol c st (objProj x)) ∧
    ∀ dp, isCoreDataPropIRI dp = true → ∀ y : (unravelInterp c st crit v₀ hcl hv₀).Data,
      (unravelInterp c st crit v₀ hcl hv₀).dataProperties dp x y ↔
      solEdge (nodeDataSol c st (objProj x)) (unravelInterp c st crit v₀ hcl hv₀) dp 0 y := by
  have ⟨hsroiqd, his⟩ := hcl.dataCSPClosed _ x.2.active hne
  have his' : (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).isSome = true := his
  have hempty : (nodeData c.table st (objProj x)).isEmpty = false := by
    cases h : nodeData c.table st (objProj x) with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  cases hsol : solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []) with
  | none => rw [hsol] at his'; simp at his'
  | some sol =>
    have hsolEq : nodeDataSol c st (objProj x) = sol := by
      simp [nodeDataSol, hempty, hsol]
    refine ⟨hsroiqd, by rw [hsolEq]; exact hsol, ?_⟩
    intro dp hdp y
    have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
      unfold isCoreDataPropIRI at hdp
      simp only [Bool.and_eq_true, bne_iff_ne] at hdp
      exact hdp
    simp [unravelInterp, solEdge, hnt, hnb]
    exact Iff.rfl

private theorem unravel_ind_eq_of_lookup {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {a : Individual} {j r : Nat}
    (hlk : c.table.lookup (.nom a true) = some j)
    (hno : st.nodeOf[j]? = some r)
    (hrAct : ActiveNode st crit r) :
    ∃ (hnomR : hasPosNom c st r),
      (unravelInd c st crit v₀ hcl hv₀ a).val = .nom (nomCanon c st crit r hcl hrAct hnomR) := by
  classical
  have hex : ∃ j' r', c.table.lookup (.nom a true) = some j' ∧ st.nodeOf[j']? = some r' ∧ ActiveNode st crit r' :=
    ⟨j, r, hlk, hno, hrAct⟩
  have hnomR : hasPosNom c st r := by
    have hjlt : j < c.table.concepts.size := Table.lt_of_getElem? (Table.lookup_spec hlk)
    have hjMem : j ∈ st.labels.getD r {} := by
      have hrep := (hcl.nodeOfWf j r hno).2
      rw [← hrep]; exact hcl.repInLabels r hrAct
    exact ⟨j, hjMem, hjlt, a, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
  refine ⟨hnomR, ?_⟩
  unfold unravelInd
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  have hjEq : Classical.choose hex = j := Option.some.inj (hspec.1.symm.trans hlk)
  have hrEq : Classical.choose (Classical.choose_spec hex) = r := by
    have hno' : st.nodeOf[Classical.choose hex]? = some r := hjEq.symm ▸ hno
    exact Option.some.inj (hspec.2.1.symm.trans hno')
  congr 1
  exact nomCanon_eq_of_labels_iff c hcl _ _ _ _ (fun k => by rw [hrEq])

private theorem unravel_holds_of_labeledAlternative {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    {hcl : SatClosed c st crit} {hv₀ : ActiveNode st crit v₀}
    {x : UnravelObj c st crit v₀ hcl} {D J : Nat}
    (ih : ∀ k, k < c.table.concepts.size →
      objQuantDepth (c.concept k) ≤ D → k < J →
      k ∈ st.labels.getD (objProj x) {} →
      holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k)) :
    ∀ fuel k, k < c.table.concepts.size →
      objQuantDepth (c.concept k) ≤ D → k < J →
      labeledAlternative c.table (st.labels.getD (objProj x) {}) fuel k = true →
      holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hd hkj hlab
    unfold labeledAlternative at hlab
    exact ih k hk hd hkj (Std.HashSet.contains_iff_mem.mp hlab)
  | succ fuel ihf =>
    intro k hk hd hkj hlab
    unfold labeledAlternative at hlab
    rcases Bool.or_eq_true_iff.mp hlab with hmem | hmatch
    · exact ih k hk hd hkj (Std.HashSet.contains_iff_mem.mp hmem)
    · have hkN : k < c.table.nodes.size := c.wf.size ▸ hk
      have hok := c.wf.nodes k hkN
      unfold Table.NodeOK at hok
      rw [Array.getElem?_eq_getElem hkN, Array.getElem?_eq_getElem hk] at hok
      rw [Array.getElem?_eq_getElem hkN] at hmatch
      cases hnk : c.table.nodes[k] with
      | disj l r =>
        rw [hnk] at hok hmatch
        obtain ⟨hlk, hrk, cl, cr, hclGet, hcrGet, hckEq⟩ := hok
        have hlt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
        have hrt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
        have hcleq : c.concept l = cl := c.concept_eq_of_getElem? hclGet
        have hcreq : c.concept r = cr := c.concept_eq_of_getElem? hcrGet
        have hck : c.concept k = .disj (c.concept l) (c.concept r) := by
          have : c.concept k = c.table.concepts[k] := by
            simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hk]
          rw [this, hckEq, hcleq, hcreq]
        rw [hck] at hd ⊢
        simp only [objQuantDepth] at hd
        rcases Bool.or_eq_true_iff.mp hmatch with hl | hr
        · exact .inl (ihf l hlt (Nat.le_trans (Nat.le_max_left ..) hd) (Nat.lt_trans hlk hkj) hl)
        · exact .inr (ihf r hrt (Nat.le_trans (Nat.le_max_right ..) hd) (Nat.lt_trans hrk hkj) hr)
      | top | bottom | lit _ _ | conj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ | atom _ =>
        rw [hnk] at hmatch; simp at hmatch

/-- Truth Lemma: every label `j` recorded at an active unravelled object `x` holds at `x`
    in `unravelInterp`. -/
theorem unravel_holds_label {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀) :
    ∀ j, j < c.table.concepts.size →
      ∀ x : UnravelObj c st crit v₀ hcl,
        j ∈ st.labels.getD (objProj x) {} →
        holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept j) := by
  suffices hstrong : ∀ D, ∀ j, j < c.table.concepts.size → objQuantDepth (c.concept j) ≤ D →
      ∀ x : UnravelObj c st crit v₀ hcl, j ∈ st.labels.getD (objProj x) {} →
      holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept j) by
    intro j hj x hx
    exact hstrong (objQuantDepth (c.concept j)) j hj (Nat.le_refl _) x hx
  intro D
  induction D using Nat.strongRecOn with
  | ind D ihD =>
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihJ =>
      intro hjlt hdep x hj
      have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
      have hok := c.wf.nodes j hjN
      unfold Table.NodeOK at hok
      rw [Array.getElem?_eq_getElem hjN, Array.getElem?_eq_getElem hjlt] at hok
      have hcjGet : c.concept j = c.table.concepts[j] := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
      have hndGet : c.table.nodes.getD j .top = c.table.nodes[j] := by
        simp [Array.getD_eq_getD_getElem?, hjN]
      cases hnj : c.table.nodes[j] with
      | top =>
        rw [hnj] at hok; rw [hcjGet, hok]; trivial
      | bottom =>
        rw [hnj] at hok
        exact absurd (hcjGet.trans hok) (hcl.noBottom _ x.2.active j hj)
      | lit a pos =>
        rw [hnj] at hok
        have hca : c.concept j = .lit a pos := hcjGet.trans hok
        have hcc := hcore.conceptsCore j hjlt
        rw [hca] at hcc
        have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
          unfold isCoreClassIRI at hcc
          simp only [Bool.and_eq_true, bne_iff_ne] at hcc
          exact hcc
        rw [hca]
        cases pos with
        | true =>
          simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
          exact ⟨j, hj, hca⟩
        | false =>
          simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
          rintro ⟨j', hj', hca'⟩
          exact hcl.noComplement _ x.2.active j hj j' hj' (by rw [hca, hca']; rfl)
      | conj l r =>
        rw [hnj] at hok hndGet
        obtain ⟨hlj, hrj, cl, cr, hclGet, hcrGet, hcjEq⟩ := hok
        have hlt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
        have hrt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
        have hcleq : c.concept l = cl := c.concept_eq_of_getElem? hclGet
        have hcreq : c.concept r = cr := c.concept_eq_of_getElem? hcrGet
        have hcj : c.concept j = .conj (c.concept l) (c.concept r) := by
          rw [hcjGet, hcjEq, hcleq, hcreq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        obtain ⟨hlMem, hrMem⟩ := hcl.conjClosed _ x.2.active j hj l r hndGet
        exact ⟨ihJ l hlj hlt (Nat.le_trans (Nat.le_max_left ..) hdep) x hlMem,
               ihJ r hrj hrt (Nat.le_trans (Nat.le_max_right ..) hdep) x hrMem⟩
      | disj l r =>
        rw [hnj] at hok hndGet
        obtain ⟨hlj, hrj, cl, cr, hclGet, hcrGet, hcjEq⟩ := hok
        have hlt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
        have hrt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
        have hcleq : c.concept l = cl := c.concept_eq_of_getElem? hclGet
        have hcreq : c.concept r = cr := c.concept_eq_of_getElem? hcrGet
        have hcj : c.concept j = .disj (c.concept l) (c.concept r) := by
          rw [hcjGet, hcjEq, hcleq, hcreq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hihJ : ∀ k, k < c.table.concepts.size → objQuantDepth (c.concept k) ≤ D → k < j →
            k ∈ st.labels.getD (objProj x) {} →
            holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) :=
          fun k hk hd hkj hmem => ihJ k hkj hk hd x hmem
        rcases hcl.disjClosed _ x.2.active j hj l r hndGet with hl | hr
        · exact .inl (unravel_holds_of_labeledAlternative hihJ _ l hlt
            (Nat.le_trans (Nat.le_max_left ..) hdep) hlj hl)
        · exact .inr (unravel_holds_of_labeledAlternative hihJ _ r hrt
            (Nat.le_trans (Nat.le_max_right ..) hdep) hrj hr)
      | some ρ f =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cf, hrrGet, hcfGet, hcjEq⟩ := hok
        have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
        have hreq : c.role ρ = rr := c.role_eq_of_getElem? hrrGet
        have hfeq : c.concept f = cf := c.concept_eq_of_getElem? hcfGet
        have hcj : c.concept j = .some (c.role ρ) (c.concept f) := by
          rw [hcjGet, hcjEq, hreq, hfeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore ρ hρlt
        have hcases : (ρ ∈ st.loops.getD (objProj x) {} ∧ f ∈ st.labels.getD (objProj x) {}) ∨
            (∃ e ∈ (st.out.getD (objProj x) #[]).toList,
              ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
            (∃ (P : UnravelObj c st crit v₀ hcl) (e : WitnessEdge),
              e ∈ (st.out.getD (objProj P) #[]).toList ∧
              (∃ k, x.val = .child P.val e.group k e.target ∧ k < e.count) ∧
              ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList ∧
              f ∈ st.labels.getD (objProj P) {}) := by
          rcases hcl.someClosed _ x.2.active j hj ρ f hndGet with hA | hB | ⟨hnoNom, _, hpred⟩
          · exact .inl hA
          · exact .inr (.inl hB)
          · obtain ⟨xv, hxv⟩ := x
            cases hxv with
            | root _ _ => exact (hroot.1 j hj ρ f hndGet).elim .inl (fun h => .inr (.inl h))
            | nom r _ hnom _ => exact absurd hnom hnoNom
            | child hp _ hedge =>
              obtain ⟨e, he, hg, ht, hk⟩ := hedge
              have hinn := (hcl.outWf _ hp.active e he).2.2.2.1
              rw [ht] at hinn
              obtain ⟨hsup, hfP⟩ := hpred e.role _ hinn hp.active
              exact .inr (.inr ⟨⟨_, hp⟩, e, he, ⟨_, by subst hg ht; rfl, hk⟩, hsup, hfP⟩)
        rcases hcases with ⟨hloop, hfMem⟩ | ⟨e, he, hsup, hfMem⟩ | ⟨P, e, he, ⟨k, hxeq, hk⟩, hsup, hfMem⟩
        rotate_left 2
        · have hwf := hcl.outWf _ P.2.active e he
          have hinv := c.index_inverse_sound hwf.2.1
          have hinvRole : c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) := by
            have h2 := hinv.2
            change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
            exact h2
          have hraw : rawRel c st crit v₀ hcl (flipRole (c.role e.role)) x P :=
            .inr (.inr (.inl ⟨e.group, k, e.target, hxeq, e, he, rfl, hk, by rw [flipRole_flip]⟩))
          have hsub : RoleSubStar p (flipRole (c.role e.role)) (c.role ρ) :=
            hinvRole ▸ roleSubStar_of_superRoles c hsup
          have hclRel := ClosedRel.of_roleSubStar hsub (.base hraw)
          exact ⟨P, (holdsOriented_unravel_iff hcl hv₀ hrcore x P).mpr hclRel,
            ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) P hfMem⟩
        · refine ⟨x, (holdsOriented_unravel_iff hcl hv₀ hrcore x x).mpr (.base (.inl ⟨rfl, ρ, hloop, rfl⟩)),
            ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) x hfMem⟩
        · by_cases hnomE : hasPosNom c st e.target
          · have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
            let y : UnravelObj c st crit v₀ hcl :=
              ⟨.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE),
                .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
            have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
              .inr (.inr (.inr (.inl ⟨_, rfl, e, he, ⟨hnomE, rfl⟩, rfl⟩)))
            have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
            exact ⟨y, (holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
              ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y ((hsp.2.2 f).mp hfMem)⟩
          · have hcnt := (hcl.outWf _ x.2.active e he).2.2.1
            let y : UnravelObj c st crit v₀ hcl :=
              ⟨.child x.val e.group 0 e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, by omega⟩⟩
            have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
              .inr (.inl ⟨e.group, 0, e.target, rfl, e, he, rfl, by omega, rfl⟩)
            have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
            exact ⟨y, (holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
              ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y hfMem⟩
      | all ρ' g =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cg, hrrGet, hcgGet, hcjEq⟩ := hok
        have hρlt : ρ' < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hglt : g < c.table.concepts.size := Table.lt_of_getElem? hcgGet
        have hreq : c.role ρ' = rr := c.role_eq_of_getElem? hrrGet
        have hgeq : c.concept g = cg := c.concept_eq_of_getElem? hcgGet
        have hcj : c.concept j = .all (c.role ρ') (c.concept g) := by
          rw [hcjGet, hcjEq, hreq, hgeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore ρ' hρlt
        intro y hrel
        have hclRel := (holdsOriented_unravel_iff hcl hv₀ hrcore x y).mp hrel
        have hgLab := unravel_all_closed hcore hj hndGet hclRel
        exact unravel_holds_of_labeledAlternative
          (D := objQuantDepth (c.concept g)) (J := g + 1)
          (fun k hk hd _ hmem => ihD (objQuantDepth (c.concept k)) (by omega) k hk (Nat.le_refl _) y hmem)
          _ g hglt (Nat.le_refl _) (Nat.lt_succ_self g) hgLab
      | min n ρ f =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cf, hrrGet, hcfGet, hcjEq⟩ := hok
        have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
        have hreq : c.role ρ = rr := c.role_eq_of_getElem? hrrGet
        have hfeq : c.concept f = cf := c.concept_eq_of_getElem? hcfGet
        have hcj : c.concept j = .min n (c.role ρ) (c.concept f) := by
          rw [hcjGet, hcjEq, hreq, hfeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore ρ hρlt
        cases n with
        | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
        | succ m' =>
          have hcases : MinOld c st crit (objProj x) (m' + 1) ρ f ∨
              ((∃ (P : UnravelObj c st crit v₀ hcl) (e : WitnessEdge),
                e ∈ (st.out.getD (objProj P) #[]).toList ∧
                (∃ k, x.val = .child P.val e.group k e.target ∧ k < e.count) ∧
                ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList ∧
                f ∈ st.labels.getD (objProj P) {}) ∧
              (m' + 1 ≤ 1 ∨ ∃ e ∈ (st.out.getD (objProj x) #[]).toList,
                ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {} ∧
                ¬ hasPosNom c st e.target ∧ m' + 1 ≤ e.count + 1)) := by
            rcases hcl.minClosed _ x.2.active j hj (m' + 1) ρ f hndGet (by omega) with
              hold | ⟨⟨hnoNom, _, hpred⟩, hrest⟩
            · exact .inl hold
            · obtain ⟨xv, hxv⟩ := x
              cases hxv with
              | root _ _ => exact .inl (hroot.2 j hj (m' + 1) ρ f hndGet (by omega))
              | nom r _ hnom _ => exact absurd hnom hnoNom
              | child hp _ hedge =>
                obtain ⟨e, he, hg, ht, hk⟩ := hedge
                have hinn := (hcl.outWf _ hp.active e he).2.2.2.1
                rw [ht] at hinn
                obtain ⟨hsup, hfP⟩ := hpred e.role _ hinn hp.active
                exact .inr ⟨⟨⟨_, hp⟩, e, he, ⟨_, by subst hg ht; rfl, hk⟩, hsup, hfP⟩, hrest⟩
          rcases hcases with
            (⟨hn1, hloop, hfMem⟩ | ⟨hn1, e, he, hsup, hfMem⟩ | ⟨e, he, herole, hefil, hecnt⟩ |
              ⟨es, esNom, hgrpNd, hesOk, hnomNd, hesNomOk, hsum⟩) |
            ⟨⟨P, eP, heP, ⟨kP, hxeq, hkP⟩, hsupP, hfP⟩, hrest⟩
          rotate_right
          · -- Predecessor witness `P` plus `m'` tree children along a single out-edge
            have hwf := hcl.outWf _ P.2.active eP heP
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD eP.role eP.role) = flipRole (c.role eP.role) := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD eP.role eP.role) = flipRole (c.role eP.role) at h2
              exact h2
            have hrawP : rawRel c st crit v₀ hcl (flipRole (c.role eP.role)) x P :=
              .inr (.inr (.inl ⟨eP.group, kP, eP.target, hxeq, eP, heP, rfl, hkP, by rw [flipRole_flip]⟩))
            have hsubP : RoleSubStar p (flipRole (c.role eP.role)) (c.role ρ) :=
              hinvRole ▸ roleSubStar_of_superRoles c hsupP
            have hrelP := (holdsOriented_unravel_iff hcl hv₀ hrcore x P).mpr
              (ClosedRel.of_roleSubStar hsubP (.base hrawP))
            have hholdsP := ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) P hfP
            rcases hrest with hle1 | ⟨e2, he2, hsup2, hf2, hnom2, hcnt2⟩
            · have hm0 : m' = 0 := by omega
              subst hm0
              refine ⟨[P], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun y hy => ?_⟩
              rw [List.mem_singleton.mp hy]
              exact ⟨hrelP, hholdsP⟩
            · let mkChild : {k : Nat // k ∈ List.range m'} → UnravelObj c st crit v₀ hcl :=
                fun ⟨k, hk⟩ =>
                  have hklt : k < e2.count := by have := List.mem_range.mp hk; omega
                  ⟨.child x.val e2.group k e2.target, .child x.2 hnom2 ⟨e2, he2, rfl, rfl, hklt⟩⟩
              let ys := (List.range m').attach.map mkChild
              have hysLen : ys.length = m' := by
                dsimp only [ys]
                rw [List.length_map, List.length_attach, List.length_range]
              have hndAtt : (List.range m').attach.Nodup := by
                have haux : ∀ {α : Type} (l : List α), l.Nodup → l.attach.Nodup := by
                  intro α l hl
                  induction l with
                  | nil => exact List.nodup_nil
                  | cons a tl ih =>
                    obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hl
                    simp only [List.attach_cons]
                    refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj
                      (f := fun (x : {y // y ∈ tl}) => (⟨x.1, List.mem_cons_of_mem _ x.2⟩ : {y // y ∈ a :: tl}))
                      (fun x₁ x₂ h => Subtype.ext (by injection h)) (ih hnt)⟩
                    intro hm
                    obtain ⟨⟨b, hb⟩, _, heq⟩ := List.mem_map.mp hm
                    have hba : b = a := congrArg Subtype.val heq
                    exact hna (hba ▸ hb)
                exact haux _ List.nodup_range
              have hysNd : ys.Nodup := by
                refine list_nodup_map_inj ?_ hndAtt
                intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
                have hval := congrArg Subtype.val heq
                dsimp only [mkChild] at hval
                injection hval with _ _ hkEq _
                exact Subtype.ext hkEq
              have hPnot : P ∉ ys := by
                intro hP
                obtain ⟨⟨k, hk⟩, _, hyEq⟩ := List.mem_map.mp hP
                have hval := congrArg Subtype.val hyEq
                dsimp only [mkChild] at hval
                exact RawObj.child_not_mutual hval.symm hxeq
              refine ⟨P :: ys, (List.length_cons (a := P) (as := ys)).trans (congrArg (· + 1) hysLen), List.nodup_cons.mpr ⟨hPnot, hysNd⟩, fun y hy => ?_⟩
              rcases List.mem_cons.mp hy with rfl | hyIn
              · exact ⟨hrelP, hholdsP⟩
              · obtain ⟨⟨k, hk⟩, _, rfl⟩ := List.mem_map.mp hyIn
                have hklt : k < e2.count := by have := List.mem_range.mp hk; omega
                have hraw : rawRel c st crit v₀ hcl (c.role e2.role) x (mkChild ⟨k, hk⟩) :=
                  .inr (.inl ⟨e2.group, k, e2.target, rfl, e2, he2, rfl, hklt, rfl⟩)
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x _).mpr
                    (ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup2) (.base hraw)),
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) _ hf2⟩
          · have hm0 : m' = 0 := by omega
            subst hm0
            refine ⟨[x], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x x).mpr (.base (.inl ⟨rfl, ρ, hloop, rfl⟩)),
              ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) x hfMem⟩
          · have hm0 : m' = 0 := by omega
            subst hm0
            by_cases hnomE : hasPosNom c st e.target
            · have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
              let y : UnravelObj c st crit v₀ hcl :=
                ⟨.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE),
                  .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
              have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                .inr (.inr (.inr (.inl ⟨_, rfl, e, he, ⟨hnomE, rfl⟩, rfl⟩)))
              have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
              refine ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y ((hsp.2.2 f).mp hfMem)⟩
            · have hcnt := (hcl.outWf _ x.2.active e he).2.2.1
              let y : UnravelObj c st crit v₀ hcl :=
                ⟨.child x.val e.group 0 e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, by omega⟩⟩
              have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                .inr (.inl ⟨e.group, 0, e.target, rfl, e, he, rfl, by omega, rfl⟩)
              have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
              refine ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y hfMem⟩
          · have hfMem : f ∈ st.labels.getD e.target {} := hefil ▸ (hcl.outWf _ x.2.active e he).2.2.2.2
            by_cases hnomE : hasPosNom c st e.target
            · have hle1 := hcl.nomTargetCountOne _ x.2.active e he hnomE
              have hm0 : m' = 0 := by omega
              subst hm0
              have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
              let y : UnravelObj c st crit v₀ hcl :=
                ⟨.nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE),
                  .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
              have hraw : rawRel c st crit v₀ hcl (c.role ρ) x y :=
                .inr (.inr (.inr (.inl ⟨_, rfl, e, he, ⟨hnomE, rfl⟩, by rw [herole]⟩)))
              refine ⟨[y], rfl, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun z hz => ?_⟩
              rw [List.mem_singleton.mp hz]
              exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr (.base hraw),
                ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y ((hsp.2.2 f).mp hfMem)⟩
            · -- Construct `m' + 1` distinct tree children `child x.val e.group k e.target` for `0 ≤ k < m' + 1`
              let mkChild : {k : Nat // k ∈ List.range (m' + 1)} → UnravelObj c st crit v₀ hcl :=
                fun ⟨k, hk⟩ =>
                  have hklt : k < e.count := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hecnt
                  ⟨.child x.val e.group k e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, hklt⟩⟩
              let ys := (List.range (m' + 1)).attach.map mkChild
              have hysLen : ys.length = m' + 1 := by
                dsimp only [ys]
                rw [List.length_map, List.length_attach, List.length_range]
              refine ⟨ys, hysLen, ?_, ?_⟩
              · have hndAtt : (List.range (m' + 1)).attach.Nodup := by
                  have haux : ∀ {α : Type} (l : List α), l.Nodup → l.attach.Nodup := by
                    intro α l hl
                    induction l with
                    | nil => exact List.nodup_nil
                    | cons a tl ih =>
                      obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hl
                      simp only [List.attach_cons]
                      refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj
                        (f := fun (x : {y // y ∈ tl}) => (⟨x.1, List.mem_cons_of_mem _ x.2⟩ : {y // y ∈ a :: tl}))
                        (fun x₁ x₂ h => Subtype.ext (by injection h)) (ih hnt)⟩
                      intro hm
                      obtain ⟨⟨b, hb⟩, _, heq⟩ := List.mem_map.mp hm
                      have hba : b = a := congrArg Subtype.val heq
                      exact hna (hba ▸ hb)
                  exact haux _ List.nodup_range
                refine list_nodup_map_inj ?_ hndAtt
                intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
                have hval := congrArg Subtype.val heq
                dsimp only [mkChild] at hval
                injection hval with _ _ hkEq _
                exact Subtype.ext hkEq
              · intro y hy
                obtain ⟨⟨k, hk⟩, _, rfl⟩ := List.mem_map.mp hy
                have hklt : k < e.count := Nat.lt_of_lt_of_le (List.mem_range.mp hk) hecnt
                have hraw : rawRel c st crit v₀ hcl (c.role ρ) x (mkChild ⟨k, hk⟩) :=
                  .inr (.inl ⟨e.group, k, e.target, rfl, e, he, rfl, hklt, by rw [herole]⟩)
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x _).mpr (.base hraw),
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) _ hfMem⟩
          · -- Distinct edge groups `es` with non-nominal targets: build `∑ e.count ≥ m' + 1` tree children and take `m' + 1`
            have hfoldAdd : ∀ (l : List WitnessEdge) (a : Nat),
                l.foldl (fun acc e => acc + e.count) a = a + l.foldl (fun acc e => acc + e.count) 0 := by
              intro l
              induction l with
              | nil => intro a; simp
              | cons e tl ih =>
                intro a
                simp only [List.foldl_cons, Nat.zero_add]
                rw [ih (a + e.count), ih e.count]
                omega
            have hattachNd : ∀ {α : Type} (l : List α), l.Nodup → l.attach.Nodup := by
              intro α l hl
              induction l with
              | nil => exact List.nodup_nil
              | cons a tl ih =>
                obtain ⟨hna, hnt⟩ := List.nodup_cons.mp hl
                simp only [List.attach_cons]
                refine List.nodup_cons.mpr ⟨?_, list_nodup_map_inj
                  (f := fun (z : {y // y ∈ tl}) => (⟨z.1, List.mem_cons_of_mem _ z.2⟩ : {y // y ∈ a :: tl}))
                  (fun z₁ z₂ h => Subtype.ext (by injection h)) (ih hnt)⟩
                intro hm
                obtain ⟨⟨b, hb⟩, _, heq⟩ := List.mem_map.mp hm
                have hba : b = a := congrArg Subtype.val heq
                exact hna (hba ▸ hb)
            have hbuild : ∀ (l : List WitnessEdge),
                (l.map (·.group)).Nodup →
                (∀ e ∈ l, e ∈ (st.out.getD (rawProj v₀ x.val) #[]).toList ∧
                  ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
                  f ∈ st.labels.getD e.target {} ∧
                  ¬ hasPosNom c st e.target) →
                ∃ ys : List (UnravelObj c st crit v₀ hcl),
                  ys.length = l.foldl (fun acc e => acc + e.count) 0 ∧
                  ys.Nodup ∧
                  (∀ y ∈ ys, ∃ e ∈ l, ∃ k < e.count, y.val = .child x.val e.group k e.target) := by
              intro l
              induction l with
              | nil =>
                intro _ _
                exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
              | cons e tl ih =>
                intro hnd hokL
                simp only [List.map_cons] at hnd
                obtain ⟨hnotIn, hndTl⟩ := List.nodup_cons.mp hnd
                obtain ⟨he, hsup, hfMem, hnomE⟩ := hokL e (List.mem_cons_self ..)
                obtain ⟨ys2, hlen2, hnd2, hmem2⟩ := ih hndTl (fun e' he' => hokL e' (List.mem_cons_of_mem _ he'))
                let mkChild : {k : Nat // k ∈ List.range e.count} → UnravelObj c st crit v₀ hcl :=
                  fun ⟨k, hk⟩ =>
                    ⟨.child x.val e.group k e.target, .child x.2 hnomE ⟨e, he, rfl, rfl, List.mem_range.mp hk⟩⟩
                let ys1 := (List.range e.count).attach.map mkChild
                have hlen1 : ys1.length = e.count := by
                  simp only [ys1, List.length_map, List.length_attach, List.length_range]
                have hnd1 : ys1.Nodup := by
                  refine list_nodup_map_inj ?_ (hattachNd _ List.nodup_range)
                  intro ⟨k₁, _⟩ ⟨k₂, _⟩ heq
                  have hval := congrArg Subtype.val heq
                  dsimp only [mkChild] at hval
                  injection hval with _ _ hkEq _
                  exact Subtype.ext hkEq
                refine ⟨ys1 ++ ys2, ?_, ?_, ?_⟩
                · rw [List.length_append, hlen1, hlen2]
                  simp only [List.foldl_cons, Nat.zero_add]
                  rw [hfoldAdd tl e.count]
                · refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
                  intro y1 hy1 y2 hy2 heq
                  subst heq
                  obtain ⟨⟨k1, _⟩, _, rfl⟩ := List.mem_map.mp hy1
                  obtain ⟨e', he', k2, _, hval2⟩ := hmem2 _ hy2
                  dsimp only [mkChild] at hval2
                  injection hval2 with _ hgrpEq _ _
                  exact hnotIn (List.mem_map.mpr ⟨e', he', hgrpEq.symm⟩)
                · intro y hy
                  rcases List.mem_append.mp hy with hy1 | hy2
                  · obtain ⟨⟨k, hk⟩, _, rfl⟩ := List.mem_map.mp hy1
                    exact ⟨e, List.mem_cons_self .., k, List.mem_range.mp hk, rfl⟩
                  · obtain ⟨e', he', k, hk, hval⟩ := hmem2 y hy2
                    exact ⟨e', List.mem_cons_of_mem _ he', k, hk, hval⟩
            obtain ⟨ysNonNom, hlen1, hnd1, hmem1⟩ := hbuild es hgrpNd hesOk
            have hbuildNom : ∀ (l : List WitnessEdge),
                (l.map (fun e => canonNom c st crit e.target)).Nodup →
                (∀ e ∈ l, e ∈ (st.out.getD (rawProj v₀ x.val) #[]).toList ∧
                  ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
                  f ∈ st.labels.getD e.target {} ∧
                  hasPosNom c st e.target) →
                ∃ ys : List (UnravelObj c st crit v₀ hcl),
                  ys.length = l.length ∧
                  ys.Nodup ∧
                  (∀ y ∈ ys, ∃ e ∈ l, ∃ (hnomE : hasPosNom c st e.target) (he : e ∈ (st.out.getD (rawProj v₀ x.val) #[]).toList),
                    y.val = .nom (nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE)) := by
              intro l
              induction l with
              | nil =>
                intro _ _
                exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
              | cons e tl ih =>
                intro hnd hokL
                simp only [List.map_cons] at hnd
                obtain ⟨hnotIn, hndTl⟩ := List.nodup_cons.mp hnd
                obtain ⟨he, hsup, hfMem, hnomE⟩ := hokL e (List.mem_cons_self ..)
                obtain ⟨ys2, hlen2, hnd2, hmem2⟩ := ih hndTl (fun e' he' => hokL e' (List.mem_cons_of_mem _ he'))
                have hactE := hcl.activeOut _ x.2.active e he
                have hsp := nomCanon_spec c hcl hactE hnomE
                let y0 : UnravelObj c st crit v₀ hcl :=
                  ⟨.nom (nomCanon c st crit e.target hcl hactE hnomE),
                    .nom _ hsp.1 hsp.2.1 (nomCanon_idem c hcl _ hnomE)⟩
                refine ⟨y0 :: ys2, by simp [hlen2], ?_, ?_⟩
                · refine List.nodup_cons.mpr ⟨?_, hnd2⟩
                  intro hm
                  obtain ⟨e', he', hnomE', heE', hval'⟩ := hmem2 y0 hm
                  have hnc : nomCanon c st crit e.target hcl hactE hnomE =
                      nomCanon c st crit e'.target hcl (hcl.activeOut _ x.2.active e' heE') hnomE' := by
                    dsimp only [y0] at hval'; injection hval'
                  have hcEq : canonNom c st crit e.target = canonNom c st crit e'.target := by
                    rw [canonNom_eq_nomCanon c hcl hactE hnomE,
                        canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e' heE') hnomE', hnc]
                  exact hnotIn (List.mem_map.mpr ⟨e', he', hcEq.symm⟩)
                · intro y hy
                  rcases List.mem_cons.mp hy with rfl | htl
                  · exact ⟨e, List.mem_cons_self .., hnomE, he, rfl⟩
                  · obtain ⟨e', he', hnomE', heE', hval'⟩ := hmem2 y htl
                    exact ⟨e', List.mem_cons_of_mem _ he', hnomE', heE', hval'⟩
            obtain ⟨ysNom, hlen2, hnd2, hmem2⟩ := hbuildNom esNom hnomNd hesNomOk
            let ys := ysNonNom ++ ysNom
            have hysLen : ys.length = (es.foldl (fun acc e => acc + e.count) 0) + esNom.length := by
              simp only [ys, List.length_append, hlen1, hlen2]
            have hysNd : ys.Nodup := by
              refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
              intro y1 hy1 y2 hy2 heq
              subst heq
              obtain ⟨_, _, _, _, hval1⟩ := hmem1 y1 hy1
              obtain ⟨_, _, _, _, hval2⟩ := hmem2 y1 hy2
              rw [hval1] at hval2
              cases hval2
            have hle : m' + 1 ≤ ys.length := by omega
            refine ⟨ys.take (m' + 1), ?_, ?_, ?_⟩
            · exact (List.length_take).trans (Nat.min_eq_left hle)
            · exact hysNd.take
            · intro y hy
              rcases List.mem_append.mp (List.mem_of_mem_take hy) with hy1 | hy2
              · obtain ⟨e, heEs, k, hklt, hval⟩ := hmem1 y hy1
                obtain ⟨he, hsup, hfMem, _⟩ := hesOk e heEs
                have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                  .inr (.inl ⟨e.group, k, e.target, hval, e, he, rfl, hklt, rfl⟩)
                have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
                have hnode : objProj y = e.target := by change rawProj v₀ y.val = e.target; rw [hval]; rfl
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y (by rw [hnode]; exact hfMem)⟩
              · obtain ⟨e, heEs, hnomE, he, hval⟩ := hmem2 y hy2
                obtain ⟨_, hsup, hfMem, _⟩ := hesNomOk e heEs
                have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnomE
                have hraw : rawRel c st crit v₀ hcl (c.role e.role) x y :=
                  .inr (.inr (.inr (.inl ⟨_, hval, e, he, ⟨hnomE, rfl⟩, rfl⟩)))
                have hclRel := ClosedRel.of_roleSubStar (roleSubStar_of_superRoles c hsup) (.base hraw)
                have hnode : objProj y = nomCanon c st crit e.target hcl (hcl.activeOut _ x.2.active e he) hnomE := by
                  change rawProj v₀ y.val = _; rw [hval]; rfl
                exact ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mpr hclRel,
                  ihD (objQuantDepth (c.concept f)) (by omega) f hflt (Nat.le_refl _) y
                    (by rw [hnode]; exact (hsp.2.2 f).mp hfMem)⟩
      | max m s d =>
        rw [hnj] at hok hndGet
        obtain ⟨_, rr, cd, hrrGet, hcdGet, hcjEq⟩ := hok
        have hslt : s < c.table.roles.size := Table.lt_of_getElem? hrrGet
        have hdlt : d < c.table.concepts.size := Table.lt_of_getElem? hcdGet
        have hreq : c.role s = rr := c.role_eq_of_getElem? hrrGet
        have hdeq : c.concept d = cd := c.concept_eq_of_getElem? hcdGet
        have hcj : c.concept j = .max m (c.role s) (c.concept d) := by
          rw [hcjGet, hcjEq, hreq, hdeq]
        rw [hcj] at hdep ⊢
        simp only [objQuantDepth] at hdep
        have hrcore := hcore.rolesCore s hslt
        have hih_nd : ∀ y : UnravelObj c st crit v₀ hcl,
            (∃ nd ∈ st.labels.getD (objProj y) {}, c.concept nd = (c.concept d).dual) →
            ¬ holds (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d) := by
          rintro y ⟨nd, hndMem, hndEq⟩
          have hndlt := hcl.labelInBounds _ y.2.active nd hndMem
          have hndDep : objQuantDepth (c.concept nd) < D := by
            rw [hndEq, objQuantDepth_dual]; omega
          have hholdsNd := ihD (objQuantDepth (c.concept nd)) hndDep nd hndlt (Nat.le_refl _) y hndMem
          rw [hndEq] at hholdsNd
          exact (holds_dual (unravelInterp c st crit v₀ hcl hv₀) y (c.concept d)).mp hholdsNd
        have hnot := unravel_atMost hcl hcore hv₀ hj hndGet hih_nd
        intro hat
        apply hnot
        obtain ⟨ys, hyl, hynd, hyq⟩ := hat
        exact ⟨ys, hyl, hynd, fun y hy =>
          let ⟨hr, hd⟩ := hyq y hy
          ⟨(holdsOriented_unravel_iff hcl hv₀ hrcore x y).mp hr, hd⟩⟩
      | atom c' =>
        rw [hnj] at hok hndGet
        have hcj : c.concept j = c' := hcjGet.trans hok
        have hcc := hcore.conceptsCore j hjlt
        rw [hcj] at hcc ⊢
        cases c' with
        | top => trivial
        | bottom => exact absurd hcj (hcl.noBottom _ x.2.active j hj)
        | lit a pos =>
          dsimp only at hcc
          have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
            unfold isCoreClassIRI at hcc
            simp only [Bool.and_eq_true, bne_iff_ne] at hcc
            exact hcc
          cases pos with
          | true =>
            simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
            exact ⟨j, hj, hcj⟩
          | false =>
            simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte]
            rintro ⟨j', hj', hca'⟩
            exact hcl.noComplement _ x.2.active j hj j' hj' (by rw [hcj, hca']; rfl)
        | self r pos =>
          dsimp only at hcc
          cases pos with
          | true =>
            cases hlk : c.table.lookupRole r with
            | none => rw [hlk] at hcc; simp at hcc
            | some ρ =>
              have hloop := hcl.selfPosClosed _ x.2.active j hj r hndGet ρ hlk
              have hreq : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
              exact (holdsOriented_unravel_iff hcl hv₀ hcc.1 x x).mpr (.base (.inl ⟨rfl, ρ, hloop, hreq⟩))
          | false =>
            intro hrel
            exact unravel_self_neg hcore hj hndGet ((holdsOriented_unravel_iff hcl hv₀ hcc.1 x x).mp hrel)
        | nom a pos =>
          cases pos with
          | true =>
            have hlk : c.table.lookup (.nom a true) = some j := by
              have hlc := hcore.canon.lookupComplete j hjlt
              have : c.table.concepts[j] = .nom a true := hcjGet.symm.trans hcj
              rwa [this] at hlc
            obtain ⟨r, hno, hrAct, hlabEq⟩ := hcl.nomCoo _ x.2.active j hj a hndGet
            obtain ⟨hnomR, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlk hno hrAct
            have hnomX : hasPosNom c st (objProj x) := ⟨j, hj, hjlt, a, hcj⟩
            obtain ⟨rnom, hxNom⟩ := (x.2.hasPosNom_iff).mp hnomX
            have hproj : objProj x = rnom := by simp [objProj, hxNom, rawProj]
            have hrnomAct : ActiveNode st crit rnom := hproj ▸ x.2.active
            have hrnomNom : hasPosNom c st rnom := hproj ▸ hnomX
            have hxCan : nomCanon c st crit rnom hcl hrnomAct hrnomNom = rnom := by
              have hv := x.2; rw [hxNom] at hv
              cases hv with | nom _ _ _ hc => exact hc
            apply Subtype.ext
            change x.val = (unravelInd c st crit v₀ hcl hv₀ a).val
            rw [hindVal, hxNom]
            congr 1
            have hcr := nomCanon_eq_of_labels_iff c hcl hrAct x.2.active hnomR hnomX
              (fun k => (hlabEq k).symm)
            have h1 := nomCanon_eq_of_labels_iff c hcl x.2.active hrnomAct hnomX hrnomNom
              (fun k => by simp [hxNom, rawProj])
            exact (hcr.trans (h1.trans hxCan)).symm
          | false =>
            obtain ⟨jpos, r, hlkPos, hnoPos, hrAct⟩ := hcl.nomNegHasNode _ x.2.active j hj a hndGet
            obtain ⟨hnomR, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkPos hnoPos hrAct
            intro heq
            change x = unravelInd c st crit v₀ hcl hv₀ a at heq
            have hjposR : jpos ∈ st.labels.getD r {} := by
              have hrep := (hcl.nodeOfWf jpos r hnoPos).2
              rw [← hrep]; exact hcl.repInLabels r hrAct
            have hsp := nomCanon_spec c hcl hrAct hnomR
            have hjposX : jpos ∈ st.labels.getD (objProj x) {} := by
              have hxVal : x.val = .nom (nomCanon c st crit r hcl hrAct hnomR) :=
                (congrArg Subtype.val heq).trans hindVal
              simp only [objProj, hxVal, rawProj]
              exact (hsp.2.2 jpos).mp hjposR
            have hcpos : c.concept jpos = .nom a true := c.concept_eq_of_getElem? (Table.lookup_spec hlkPos)
            exact hcl.noComplement _ x.2.active j hj jpos hjposX (by rw [hcj, hcpos]; rfl)
        | dataSome dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataSome dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hl := (Bool.and_eq_true_iff.mp hsroiqd).1
            have hL : ⟨0, dp, dr, 1⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).lowers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .dataSome dp dr, hmemDs, rfl⟩
            exact List.all_eq_true.mp hl _ hL
          obtain ⟨y, hse, hdY⟩ := solEdge_holds_dataSome hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk
          exact ⟨y, (hdpIff dp hcc y).mpr hse, hdY⟩
        | dataAll dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataAll dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hu := (Bool.and_eq_true_iff.mp hsroiqd).2
            have hU : ⟨0, dp, .complement dr, 0⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).uppers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_append, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .inl (.inl ⟨.dataAll dp dr, hmemDs, rfl⟩)⟩
            exact List.all_eq_true.mp hu _ hU
          intro y hy
          exact solEdge_holds_dataAll hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk y ((hdpIff dp hcc y).mp hy)
        | dataValue dp lit pos =>
          dsimp only at hcc
          have hmemDs : Concept.dataValue dp lit pos ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          cases pos with
          | true =>
            have hlitOk : (decodeLiteral lit).isSome = true := by
              have hl := (Bool.and_eq_true_iff.mp hsroiqd).1
              have hL : ⟨0, dp, .oneOf [lit], 1⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).lowers := by
                simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_filterMap]
                exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .dataValue dp lit true, hmemDs, rfl⟩
              have h1 := List.all_eq_true.mp hl _ hL
              simpa [DataRange.isSROIQD, isExactAtomicDataRange] using h1
            exact (hdpIff dp hcc _).mpr
              (solEdge_holds_dataValue_true hsol (unravelInterp c st crit v₀ hcl hv₀)
                (List.mem_cons_self ..) hmemDs hlitOk)
          | false =>
            have hlitOk : (decodeLiteral lit).isSome = true := by
              have hu := (Bool.and_eq_true_iff.mp hsroiqd).2
              have hU : ⟨0, dp, .oneOf [lit], 0⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).uppers := by
                simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_append, List.mem_filterMap]
                exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .inl (.inl ⟨.dataValue dp lit false, hmemDs, rfl⟩)⟩
              have h1 := List.all_eq_true.mp hu _ hU
              simpa [DataRange.isSROIQD, isExactAtomicDataRange] using h1
            intro hy
            exact solEdge_holds_dataValue_false hsol (unravelInterp c st crit v₀ hcl hv₀)
              (List.mem_cons_self ..) hmemDs hlitOk ((hdpIff dp hcc _).mp hy)
        | dataMin n dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataMin n dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hl := (Bool.and_eq_true_iff.mp hsroiqd).1
            have hL : ⟨0, dp, dr, n⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).lowers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .dataMin n dp dr, hmemDs, rfl⟩
            exact List.all_eq_true.mp hl _ hL
          obtain ⟨ys, hyl, hynd, hyq⟩ := solEdge_holds_dataMin hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk
          exact ⟨ys, hyl, hynd, fun y hy =>
            let ⟨hse, hdY⟩ := hyq y hy
            ⟨(hdpIff dp hcc y).mpr hse, hdY⟩⟩
        | dataMax m dp dr =>
          dsimp only at hcc
          have hmemDs : Concept.dataMax m dp dr ∈ nodeData c.table st (objProj x) :=
            hcj ▸ nodeData_mem_of_label c hcl x.2.active hj (by rw [hcj]; rfl)
          have hne : nodeData c.table st (objProj x) ≠ [] := fun h => by rw [h] at hmemDs; simp at hmemDs
          obtain ⟨hsroiqd, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
          have hdrOk : dr.isSROIQD = true := by
            have hu := (Bool.and_eq_true_iff.mp hsroiqd).2
            have hU : ⟨0, dp, dr, m⟩ ∈ (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] []).uppers := by
              simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_append, List.mem_filterMap]
              exact ⟨(0, nodeData c.table st (objProj x)), List.mem_cons_self .., .inl (.inl ⟨.dataMax m dp dr, hmemDs, rfl⟩)⟩
            exact List.all_eq_true.mp hu _ hU
          have hnot := solEdge_holds_dataMax hsol (unravelInterp c st crit v₀ hcl hv₀)
            (List.mem_cons_self ..) hmemDs hdrOk
          rintro ⟨ys, hyl, hynd, hyq⟩
          exact hnot ⟨ys, hyl, hynd, fun y hy =>
            let ⟨hdpY, hdY⟩ := hyq y hy
            ⟨(hdpIff dp hcc y).mp hdpY, hdY⟩⟩
        | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
          exact False.elim (hcl.atomValid _ x.2.active j hj _ hndGet)

/-! ### 7. Positive antecedents, Model Theorem (`unravel_models`), and Exactness -/

private theorem isUnsupportedAntecedent_sub {t : Table} (hwf : t.WF) :
    ∀ {fuel a k : Nat}, k < t.nodes.size → a < t.nodes.size →
      a < fuel →
      PosSubterm t a k →
      isUnsupportedAntecedent t fuel a = false →
      isUnsupportedAntecedent t (k + 1) k = false := by
  intro fuel a k hk ha hlt hpos hunsup
  induction hpos generalizing fuel with
  | refl =>
    have hrec : ∀ {f₁ f₂ i : Nat}, i < t.nodes.size → i < f₁ → i < f₂ →
        isUnsupportedAntecedent t f₁ i = isUnsupportedAntecedent t f₂ i := by
      intro f₁ f₂ i
      induction i using Nat.strongRecOn generalizing f₁ f₂ with
      | ind i ih =>
        intro hilt hf1 hf2
        cases f₁ with
        | zero => omega
        | succ f1 =>
          cases f₂ with
          | zero => omega
          | succ f2 =>
            unfold isUnsupportedAntecedent
            rw [Array.getElem?_eq_getElem hilt]
            have hnok := hwf.nodes i hilt
            unfold Table.NodeOK at hnok
            rw [Array.getElem?_eq_getElem hilt, Array.getElem?_eq_getElem (hwf.size ▸ hilt)] at hnok
            cases hni : t.nodes[i] with
            | conj l r =>
              rw [hni] at hnok; dsimp only
              obtain ⟨hli, hri, _⟩ := hnok
              rw [ih l hli (f₁ := f1) (f₂ := f2) (Nat.lt_trans hli hilt) (by omega) (by omega),
                  ih r hri (f₁ := f1) (f₂ := f2) (Nat.lt_trans hri hilt) (by omega) (by omega)]
            | disj l r =>
              rw [hni] at hnok; dsimp only
              obtain ⟨hli, hri, _⟩ := hnok
              rw [ih l hli (f₁ := f1) (f₂ := f2) (Nat.lt_trans hli hilt) (by omega) (by omega),
                  ih r hri (f₁ := f1) (f₂ := f2) (Nat.lt_trans hri hilt) (by omega) (by omega)]
            | some _ f =>
              rw [hni] at hnok; dsimp only
              obtain ⟨hfi, _⟩ := hnok
              exact ih f hfi (Nat.lt_trans hfi hilt) (by omega) (by omega)
            | min n _ f =>
              cases n with
              | zero => rfl
              | succ m =>
                cases m with
                | zero =>
                  rw [hni] at hnok
                  obtain ⟨hfi, _⟩ := hnok
                  exact ih f hfi (f₁ := f1) (f₂ := f2) (Nat.lt_trans hfi hilt) (by omega) (by omega)
                | succ _ => rfl
            | lit _ b => cases b <;> rfl
            | atom c' =>
              cases c' with
              | nom _ b | self _ b | dataValue _ _ b => cases b <;> rfl
              | dataMin n _ _ => cases n <;> rfl
              | _ => rfl
            | top | bottom | all _ _ | max _ _ _ => rfl
    rw [hrec ha (by omega) hlt]
    exact hunsup
  | @conjL a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .conj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hla, _, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hla ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).1
  | @conjR a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .conj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨_, hra, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hra ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).2
  | @disjL a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .disj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hla, _, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hla ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).1
  | @disjR a l r k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hget : t.nodes[a] = .disj l r := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨_, hra, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hra ha) (by omega) (Bool.or_eq_false_iff.mp hunsup).2
  | @someF a r f k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ fu =>
      have hget : t.nodes[a] = .some r f := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hfa, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hfa ha) (by omega) hunsup
  | @min1F a r f k hnd hsub ih =>
    cases fuel with
    | zero => omega
    | succ fu =>
      have hget : t.nodes[a] = .min 1 r f := by
        simpa [Array.getD_eq_getD_getElem?, ha] using hnd
      have hnok := hwf.nodes a ha
      unfold Table.NodeOK at hnok
      rw [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem (hwf.size ▸ ha), hget] at hnok
      obtain ⟨hfa, _⟩ := hnok
      unfold isUnsupportedAntecedent at hunsup
      rw [Array.getElem?_eq_getElem ha, hget] at hunsup
      exact ih hk (Nat.lt_trans hfa ha) (by omega) hunsup

private theorem PosSubterm.trans {t : Table} {a b k : Nat}
    (h1 : PosSubterm t a b) (h2 : PosSubterm t b k) : PosSubterm t a k := by
  induction h1 with
  | refl => exact h2
  | conjL hnd _ ih => exact .conjL hnd (ih h2)
  | conjR hnd _ ih => exact .conjR hnd (ih h2)
  | disjL hnd _ ih => exact .disjL hnd (ih h2)
  | disjR hnd _ ih => exact .disjR hnd (ih h2)
  | someF hnd _ ih => exact .someF hnd (ih h2)
  | min1F hnd _ ih => exact .min1F hnd (ih h2)

theorem posSubAny_complete {t : Table} {pred : Nat → Bool} {a k : Nat}
    (h : PosSubterm t a k) : pred k = true → ∀ fuel, posSubAny t pred fuel a = true := by
  induction h with
  | refl =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hk]
  | conjL hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | conjR hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | disjL hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | disjR hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | someF hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]
  | min1F hnd _ ih =>
    intro hk fuel; cases fuel with
    | zero => rfl
    | succ n => simp [posSubAny, hnd, ih hk n]

/-- `selfCharAffected` detects every unsafe `Self` restriction over an affected role. -/
theorem selfCharAffected_of {c : CoreTBox p} {aff : Nat → Bool} {r : Sabrina.ALC.OrientedRole}
    {pos : Bool} {k : Nat} (hklt : k < c.table.concepts.size) (hck : c.concept k = .self r pos)
    (hpos : pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)
    {ρ : Nat} (hlk : c.table.lookupRole r = some ρ) (haff : aff ρ = true) :
    selfCharAffected c aff = true := by
  unfold selfCharAffected
  simp only [Bool.or_eq_true]
  rcases hpos with hp | ⟨e, he, hps⟩
  · subst hp
    exact Or.inl (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hklt, by rw [hck]; simp [hlk, haff]⟩)
  · cases pos with
    | false =>
      exact Or.inl (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hklt, by rw [hck]; simp [hlk, haff]⟩)
    | true =>
      refine Or.inr (Array.any_eq_true'.mpr ⟨e, Array.mem_toList_iff.mp he, posSubAny_complete hps ?_ _⟩)
      rw [hck]; simp [hlk, haff]

/-- Positive TBox antecedent closure: if a positive TBox antecedent subterm `k` holds at `x`
    in `unravelInterp`, then `k` is recorded in `st.labels[objProj x]`. -/
theorem unravel_pos_ante {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀) :
    ∀ k, k < c.table.concepts.size →
      isUnsupportedAntecedent c.table (k + 1) k = false →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      ∀ x : UnravelObj c st crit v₀ hcl,
        holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) →
        k ∈ st.labels.getD (objProj x) {} := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hklt hunsupK hpos x hholds
    have hkN : k < c.table.nodes.size := c.wf.size ▸ hklt
    obtain ⟨etb, hetbMem, hetbPos⟩ := hpos
    have hok := c.wf.nodes k hkN
    unfold Table.NodeOK at hok
    rw [Array.getElem?_eq_getElem hkN, Array.getElem?_eq_getElem hklt] at hok
    have hckGet : c.concept k = c.table.concepts[k] := by
      simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
    have hndGet : c.table.nodes.getD k .top = c.table.nodes[k] := by
      simp [Array.getD_eq_getD_getElem?, hkN]
    unfold isUnsupportedAntecedent at hunsupK
    rw [Array.getElem?_eq_getElem hkN] at hunsupK
    cases hnk : c.table.nodes[k] with
    | top =>
      rw [hnk] at hok
      have hlk : c.table.lookup .top = some k := by
        have hlc := hcore.canon.lookupComplete k hklt
        rwa [hok] at hlc
      exact hcl.topInLabels _ x.2.active k hlk
    | bottom =>
      rw [hnk] at hok
      rw [hckGet, hok] at hholds
      exact False.elim hholds
    | lit a pos =>
      rw [hnk] at hok hunsupK
      cases pos with
      | false => simp at hunsupK
      | true =>
        have hck : c.concept k = .lit a true := hckGet.trans hok
        have hcc := hcore.conceptsCore k hklt
        rw [hck] at hcc hholds
        have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
          unfold isCoreClassIRI at hcc
          simp only [Bool.and_eq_true, bne_iff_ne] at hcc
          exact hcc
        simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte] at hholds
        obtain ⟨j', hj', hcj'⟩ := hholds
        have hj'lt := hcl.labelInBounds _ x.2.active j' hj'
        have heq : j' = k := hcore.canon.concept_inj hj'lt hklt (hcj'.trans hck.symm)
        exact heq ▸ hj'
    | conj l r =>
      rw [hnk] at hok hndGet hunsupK
      obtain ⟨hunsL, hunsR⟩ := Bool.or_eq_false_iff.mp hunsupK
      obtain ⟨hlk, hrk, cl, cr, hclGet, hcrGet, hckEq⟩ := hok
      have hllt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
      have hrlt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
      have hlN : l < c.table.nodes.size := c.wf.size ▸ hllt
      have hrN : r < c.table.nodes.size := c.wf.size ▸ hrlt
      have hck : c.concept k = .conj (c.concept l) (c.concept r) := by
        rw [hckGet, hckEq, c.concept_eq_of_getElem? hclGet, c.concept_eq_of_getElem? hcrGet]
      rw [hck] at hholds
      have hlMem := ih l hlk hllt
        (isUnsupportedAntecedent_sub c.wf hlN hlN (by omega) (.refl l) hunsL)
        ⟨etb, hetbMem, hetbPos.trans (.conjL hndGet (.refl l))⟩ x hholds.1
      have hrMem := ih r hrk hrlt
        (isUnsupportedAntecedent_sub c.wf hrN hrN (by omega) (.refl r) hunsR)
        ⟨etb, hetbMem, hetbPos.trans (.conjR hndGet (.refl r))⟩ x hholds.2
      exact hcl.tboxConj _ x.2.active k hkN l r hndGet ⟨etb, hetbMem, hetbPos⟩ hlMem hrMem
    | disj l r =>
      rw [hnk] at hok hndGet hunsupK
      obtain ⟨hunsL, hunsR⟩ := Bool.or_eq_false_iff.mp hunsupK
      obtain ⟨hlk, hrk, cl, cr, hclGet, hcrGet, hckEq⟩ := hok
      have hllt : l < c.table.concepts.size := Table.lt_of_getElem? hclGet
      have hrlt : r < c.table.concepts.size := Table.lt_of_getElem? hcrGet
      have hlN : l < c.table.nodes.size := c.wf.size ▸ hllt
      have hrN : r < c.table.nodes.size := c.wf.size ▸ hrlt
      have hck : c.concept k = .disj (c.concept l) (c.concept r) := by
        rw [hckGet, hckEq, c.concept_eq_of_getElem? hclGet, c.concept_eq_of_getElem? hcrGet]
      rw [hck] at hholds
      rcases hholds with hl | hr
      · have hlMem := ih l hlk hllt
          (isUnsupportedAntecedent_sub c.wf hlN hlN (by omega) (.refl l) hunsL)
          ⟨etb, hetbMem, hetbPos.trans (.disjL hndGet (.refl l))⟩ x hl
        exact hcl.tboxDisj _ x.2.active k hkN l r hndGet ⟨etb, hetbMem, hetbPos⟩ (.inl hlMem)
      · have hrMem := ih r hrk hrlt
          (isUnsupportedAntecedent_sub c.wf hrN hrN (by omega) (.refl r) hunsR)
          ⟨etb, hetbMem, hetbPos.trans (.disjR hndGet (.refl r))⟩ x hr
        exact hcl.tboxDisj _ x.2.active k hkN l r hndGet ⟨etb, hetbMem, hetbPos⟩ (.inr hrMem)
    | some ρ f =>
      rw [hnk] at hok hndGet hunsupK
      obtain ⟨hfk, rr, cf, hrrGet, hcfGet, hckEq⟩ := hok
      have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
      have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
      have hfN : f < c.table.nodes.size := c.wf.size ▸ hflt
      have hck : c.concept k = .some (c.role ρ) (c.concept f) := by
        rw [hckGet, hckEq, c.role_eq_of_getElem? hrrGet, c.concept_eq_of_getElem? hcfGet]
      rw [hck] at hholds
      obtain ⟨y, hrel, hyf⟩ := hholds
      have hclRel := (holdsOriented_unravel_iff hcl hv₀ (hcore.rolesCore ρ hρlt) x y).mp hrel
      have hfMem := ih f hfk hflt
        (isUnsupportedAntecedent_sub c.wf hfN hfN (by omega) (.refl f) hunsupK)
        ⟨etb, hetbMem, hetbPos.trans (.someF hndGet (.refl f))⟩ y hyf
      by_cases hae : ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto (objProj x) ρ f
      · obtain ⟨auto, hcert, hclA⟩ := hae
        exact False.elim (autoExistClosed_contradiction hcore hcert hρlt hclA hclRel hfMem)
      · by_cases haff : AffectedRole p (c.role ρ)
        · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hclRel
          rcases hraw with ⟨rfl, ρ₀, hρ₀, _⟩ | ⟨_, _, _, _, e, he, _, _, _⟩ |
            ⟨_, _, _, hx, e, he, hg, _, _⟩ | ⟨_, _, e, he, _, _⟩ |
            ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
          · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inr (.inr ⟨ρ₀, hρ₀⟩), hae⟩)))
          · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                have h' : st.out.getD (objProj x) #[] = #[] := h
                rw [h'] at he; simp at he), hae⟩)))
          · have ht := rawRel_child_target_eq (x := z) (y := x) hx he hg
            have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
            rw [ht] at hinn
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inr (.inl (fun h => by
                have h' : st.inn.getD (objProj x) #[] = #[] := h
                rw [h'] at hinn; simp at hinn)), hae⟩)))
          · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                have h' : st.out.getD (objProj x) #[] = #[] := h
                rw [h'] at he; simp at he), hae⟩)))
          · have hwAct := hcl.activeOut _ z.2.active e he
            have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
            have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
              rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
              simp only [objProj, hx, rawProj]
            have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto e.target ρ f := by
              rintro ⟨auto, hcert, hclW⟩
              exact hae ⟨auto, hcert, by unfold AutoExistClosed at hclW ⊢; rwa [← hcanEq]⟩
            have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inr ⟨haff, .inr (.inl fun h => by rw [h] at hinn; simp at hinn), haeW⟩)))
            have hsp := nomCanon_spec c hcl hwAct hnom
            simp only [objProj, hx, rawProj, ← hcanon]
            exact (hsp.2.2 k).mp hkW
        · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hclRel
          rcases hraw with ⟨rfl, ρ₀, hρ₀, hcr⟩ | ⟨g, copy, w, hyChild, e, he, hg, _, hcr⟩ |
            ⟨g, copy, u, hxChild, e, he, hg, _, hcr⟩ | ⟨rnom, hyNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
            ⟨rnom, hxNom, e, he, ⟨hnom, hcanon⟩, hcr⟩
          · have hsup := superRoles_of_roleSubStar c hcore.canon
              (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hsub)
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inl ⟨ρ₀, hρ₀, hsup, hfMem⟩)
          · have ht := rawRel_child_target_eq hyChild he hg
            have hwf := hcl.outWf _ x.2.active e he
            have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inl ⟨e, he, hsup, ht.symm ▸ hfMem⟩))
          · have ht := rawRel_child_target_eq (x := y) (y := x) hxChild he hg
            have hwf := hcl.outWf _ y.2.active e he
            have hinn := hwf.2.2.2.1; rw [ht] at hinn
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
              rw [h2, hcr, flipRole_flip]
            have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inl ⟨⟨e.role, objProj y, hinn, hsup, hfMem⟩, hae⟩)))
          · have hwf := hcl.outWf _ x.2.active e he
            have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
            have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnom
            have hfT : f ∈ st.labels.getD e.target {} := by
              simp only [objProj, hyNom, rawProj, ← hcanon] at hfMem
              exact (hsp.2.2 f).mpr hfMem
            exact hcl.tboxExist _ x.2.active k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inl ⟨e, he, hsup, hfT⟩))
          · have hwAct := hcl.activeOut _ y.2.active e he
            have hwf := hcl.outWf _ y.2.active e he
            have hinv := c.index_inverse_sound hwf.2.1
            have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
              have h2 := hinv.2
              change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
              rw [h2, hcr, flipRole_flip]
            have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
            have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
              rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
              simp only [objProj, hxNom, rawProj]
            have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto e.target ρ f := by
              rintro ⟨auto, hcert, hclW⟩
              exact hae ⟨auto, hcert, by unfold AutoExistClosed at hclW ⊢; rwa [← hcanEq]⟩
            have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inl hndGet) ⟨etb, hetbMem, hetbPos⟩
              (.inr (.inr (.inl ⟨⟨e.role, objProj y, hwf.2.2.2.1, hsup, hfMem⟩, haeW⟩)))
            have hsp := nomCanon_spec c hcl hwAct hnom
            simp only [objProj, hxNom, rawProj, ← hcanon]
            exact (hsp.2.2 k).mp hkW
    | min n ρ f =>
      rw [hnk] at hok hndGet hunsupK
      cases n with
      | zero => simp at hunsupK
      | succ m' =>
        cases m' with
        | succ _ => simp at hunsupK
        | zero =>
          obtain ⟨hfk, rr, cf, hrrGet, hcfGet, hckEq⟩ := hok
          have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? hrrGet
          have hflt : f < c.table.concepts.size := Table.lt_of_getElem? hcfGet
          have hck : c.concept k = .min 1 (c.role ρ) (c.concept f) := by
            rw [hckGet, hckEq, c.role_eq_of_getElem? hrrGet, c.concept_eq_of_getElem? hcfGet]
          rw [hck] at hholds
          obtain ⟨ys, hylen, _, hyq⟩ := hholds
          cases ys with
          | nil => simp at hylen
          | cons y _ =>
            obtain ⟨hrel, hyf⟩ := hyq y (List.mem_cons_self ..)
            have hclRel := (holdsOriented_unravel_iff hcl hv₀ (hcore.rolesCore ρ hρlt) x y).mp hrel
            have hfN : f < c.table.nodes.size := c.wf.size ▸ hflt
            have hfMem := ih f hfk hflt
              (isUnsupportedAntecedent_sub c.wf hfN hfN (by omega) (.refl f) hunsupK)
              ⟨etb, hetbMem, hetbPos.trans (.min1F hndGet (.refl f))⟩ y hyf
            by_cases hae : ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto (objProj x) ρ f
            · obtain ⟨auto, hcert, hclA⟩ := hae
              exact False.elim (autoExistClosed_contradiction hcore hcert hρlt hclA hclRel hfMem)
            · by_cases haff : AffectedRole p (c.role ρ)
              · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hclRel
                rcases hraw with ⟨rfl, ρ₀, hρ₀, _⟩ | ⟨_, _, _, _, e, he, _, _, _⟩ |
                  ⟨_, _, _, hx, e, he, hg, _, _⟩ | ⟨_, _, e, he, _, _⟩ |
                  ⟨rnom, hx, e, he, ⟨hnom, hcanon⟩, _⟩
                · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inr (.inr ⟨ρ₀, hρ₀⟩), hae⟩)))
                · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                      have h' : st.out.getD (objProj x) #[] = #[] := h
                      rw [h'] at he; simp at he), hae⟩)))
                · have ht := rawRel_child_target_eq (x := z) (y := x) hx he hg
                  have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
                  rw [ht] at hinn
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inr (.inl (fun h => by
                      have h' : st.inn.getD (objProj x) #[] = #[] := h
                      rw [h'] at hinn; simp at hinn)), hae⟩)))
                · exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inl (fun h => by
                      have h' : st.out.getD (objProj x) #[] = #[] := h
                      rw [h'] at he; simp at he), hae⟩)))
                · have hwAct := hcl.activeOut _ z.2.active e he
                  have hinn := (hcl.outWf _ z.2.active e he).2.2.2.1
                  have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
                    rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
                    simp only [objProj, hx, rawProj]
                  have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto e.target ρ f := by
                    rintro ⟨auto, hcert, hclW⟩
                    exact hae ⟨auto, hcert, by unfold AutoExistClosed at hclW ⊢; rwa [← hcanEq]⟩
                  have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inr ⟨haff, .inr (.inl fun h => by rw [h] at hinn; simp at hinn), haeW⟩)))
                  have hsp := nomCanon_spec c hcl hwAct hnom
                  simp only [objProj, hx, rawProj, ← hcanon]
                  exact (hsp.2.2 k).mp hkW
              · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hclRel
                rcases hraw with ⟨rfl, ρ₀, hρ₀, hcr⟩ | ⟨g, copy, w, hyChild, e, he, hg, _, hcr⟩ |
                  ⟨g, copy, u, hxChild, e, he, hg, _, hcr⟩ | ⟨rnom, hyNom, e, he, ⟨hnom, hcanon⟩, hcr⟩ |
                  ⟨rnom, hxNom, e, he, ⟨hnom, hcanon⟩, hcr⟩
                · have hsup := superRoles_of_roleSubStar c hcore.canon
                    (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hsub)
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inl ⟨ρ₀, hρ₀, hsup, hfMem⟩)
                · have ht := rawRel_child_target_eq hyChild he hg
                  have hwf := hcl.outWf _ x.2.active e he
                  have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inl ⟨e, he, hsup, ht.symm ▸ hfMem⟩))
                · have ht := rawRel_child_target_eq (x := y) (y := x) hxChild he hg
                  have hwf := hcl.outWf _ y.2.active e he
                  have hinn := hwf.2.2.2.1; rw [ht] at hinn
                  have hinv := c.index_inverse_sound hwf.2.1
                  have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
                    have h2 := hinv.2
                    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                    rw [h2, hcr, flipRole_flip]
                  have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inl ⟨⟨e.role, objProj y, hinn, hsup, hfMem⟩, hae⟩)))
                · have hwf := hcl.outWf _ x.2.active e he
                  have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hsub)
                  have hsp := nomCanon_spec c hcl (hcl.activeOut _ x.2.active e he) hnom
                  have hfT : f ∈ st.labels.getD e.target {} := by
                    simp only [objProj, hyNom, rawProj, ← hcanon] at hfMem
                    exact (hsp.2.2 f).mpr hfMem
                  exact hcl.tboxExist _ x.2.active k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inl ⟨e, he, hsup, hfT⟩))
                · have hwAct := hcl.activeOut _ y.2.active e he
                  have hwf := hcl.outWf _ y.2.active e he
                  have hinv := c.index_inverse_sound hwf.2.1
                  have hinvRole : c.role (c.index.inverse.getD e.role e.role) = r₀ := by
                    have h2 := hinv.2
                    change c.role (c.index.inverse.getD e.role e.role) = flipRole (c.role e.role) at h2
                    rw [h2, hcr, flipRole_flip]
                  have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvRole.symm ▸ hsub)
                  have hcanEq : canonNom c st crit e.target = canonNom c st crit (objProj x) := by
                    rw [objProj_canonNom x, canonNom_eq_nomCanon c hcl hwAct hnom, hcanon]
                    simp only [objProj, hxNom, rawProj]
                  have haeW : ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto e.target ρ f := by
                    rintro ⟨auto, hcert, hclW⟩
                    exact hae ⟨auto, hcert, by unfold AutoExistClosed at hclW ⊢; rwa [← hcanEq]⟩
                  have hkW := hcl.tboxExist e.target hwAct k hkN ρ f (.inr hndGet) ⟨etb, hetbMem, hetbPos⟩
                    (.inr (.inr (.inl ⟨⟨e.role, objProj y, hwf.2.2.2.1, hsup, hfMem⟩, haeW⟩)))
                  have hsp := nomCanon_spec c hcl hwAct hnom
                  simp only [objProj, hxNom, rawProj, ← hcanon]
                  exact (hsp.2.2 k).mp hkW
    | all _ _ | max _ _ _ =>
      rw [hnk] at hunsupK; simp at hunsupK
    | atom c' =>
      rw [hnk] at hok hndGet hunsupK
      have hck : c.concept k = c' := hckGet.trans hok
      have hcc := hcore.conceptsCore k hklt
      rw [hck] at hcc hholds
      cases c' with
      | nom a pos =>
        cases pos with
        | false => simp at hunsupK
        | true =>
          obtain ⟨r, hno, hrAct⟩ := hcl.tboxNomSeeded k hkN ⟨etb, hetbMem, hetbPos⟩ a hndGet
          have hlk : c.table.lookup (.nom a true) = some k := by
            have hlc := hcore.canon.lookupComplete k hklt
            have : c.table.concepts[k] = .nom a true := hckGet.symm.trans hck
            rwa [this] at hlc
          obtain ⟨hnomR, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlk hno hrAct
          change x = unravelInd c st crit v₀ hcl hv₀ a at hholds
          have hxVal : x.val = .nom (nomCanon c st crit r hcl hrAct hnomR) :=
            (congrArg Subtype.val hholds).trans hindVal
          have hkR : k ∈ st.labels.getD r {} := by
            have hrep := (hcl.nodeOfWf k r hno).2
            rw [← hrep]; exact hcl.repInLabels r hrAct
          have hsp := nomCanon_spec c hcl hrAct hnomR
          simp only [objProj, hxVal, rawProj]
          exact (hsp.2.2 k).mp hkR
      | self r pos =>
        cases pos with
        | false => simp at hunsupK
        | true =>
          dsimp only at hcc
          have hclRel := (holdsOriented_unravel_iff hcl hv₀ hcc.1 x x).mp hholds
          by_cases haff : AffectedRole p r
          · obtain ⟨r', z, hraw⟩ := closedRel_has_raw_step hcore hclRel
            exact False.elim (rawRel_no_incident_false
              (fun w hw _ => hcl.nonSimpleChar w hw (.inr (.inr (.inr ⟨r, true, ⟨k, hklt, hck, .inr ⟨etb, hetbMem, hetbPos⟩⟩, haff⟩))))
              hraw)
          · obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected haff hclRel
            cases hlk : c.table.lookupRole r with
            | none => rw [hlk] at hcc; simp at hcc
            | some ρ =>
              have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlk)
              have hρeq : c.role ρ = r := c.role_eq_of_getElem? (Table.lookupRole_spec hlk)
              rcases hraw with ⟨_, ρ₀, hρ₀, hcr⟩ | ⟨g, copy, w, hx, _⟩ | ⟨g, copy, u, hx, _⟩ |
                ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩ | ⟨rnom, hx, e, he, ⟨hnom, hnc⟩, hcr⟩
              · have hsup := superRoles_of_roleSubStar c hcore.canon
                  (hcl.loopsWf _ x.2.active ρ₀ hρ₀) hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
                exact hcl.tboxSelf _ x.2.active k hkN r hndGet ρ hlk
                  (hcl.loopsUpClosed _ x.2.active ρ₀ hρ₀ ρ hsup)
              · exact False.elim (RawObj.child_ne_self x.val g copy w hx)
              · exact False.elim (RawObj.child_ne_self x.val g copy u hx)
              · have hwf := hcl.outWf _ x.2.active e he
                have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt
                  (hcr.symm ▸ hρeq.symm ▸ hsub)
                obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
                have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
                  hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
                exact False.elim (((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r true ⟨k, hklt, hck⟩ ρ hlk).1 hsup)
              · have hwf := hcl.outWf _ x.2.active e he
                have hinv := c.index_inverse_sound hρlt
                have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole r := by
                  have h2 := hinv.2
                  change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
                  rw [h2, hρeq]
                have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
                  (by rw [hcr, hinvEq]; exact hsub.flip)
                obtain ⟨_, hnomX, hcanX⟩ := nom_validObj_canon hx
                have hcanEq : canonNom c st crit (objProj x) = canonNom c st crit e.target :=
                  hcanX.trans ((canonNom_eq_nomCanon c hcl (hcl.activeOut _ x.2.active e he) hnom).trans hnc).symm
                exact False.elim (((hcl.nomEdgeNoChar.1 _ x.2.active e he hnomX hnom hcanEq).2.2.2 r true ⟨k, hklt, hck⟩ ρ hlk).2 hsup)
      | dataSome dp dr =>
        dsimp only at hcc
        apply Classical.byContradiction
        intro hkNot
        obtain ⟨y, hyDp, hyR⟩ := hholds
        have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
          unfold isCoreDataPropIRI at hcc
          simp only [Bool.and_eq_true, bne_iff_ne] at hcc
          exact hcc
        simp only [unravelInterp, hnt, hnb, ↓reduceIte] at hyDp
        obtain ⟨vVal, hyV, hvSol⟩ := hyDp
        have hne : nodeData c.table st (objProj x) ≠ [] := by
          intro hempty; simp [nodeDataSol, hempty] at hvSol
        obtain ⟨_, hsol, _⟩ := unravel_data_sol hcl hv₀ hne
        obtain ⟨L, hLmem, _, hdpSub⟩ := solveDataCSP_edge_origin hsol hvSol
        -- Refutation by the solution: the witness value lies in `dr`, so some `dp` edge does.
        have hnoRef : dataSolRefutes (c.concept k)
            ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD []) = false := by
          rw [hck]
          have hneB : (nodeData c.table st (objProj x)).isEmpty = false := by
            cases h : nodeData c.table st (objProj x) with
            | nil => exact absurd h hne
            | cons _ _ => rfl
          have hsolEq : nodeDataSol c st (objProj x) =
              (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD [] := by
            simp only [nodeDataSol, hneB]; rfl
          rw [← hsolEq]
          cases hdr : dr.isSROIQD with
          | false => simp [dataSolRefutes, hdr]
          | true =>
            have hev : evalDataRange dr vVal = true := by
              rw [evalDataRange_iff hdr (unravelInterp c st crit v₀ hcl hv₀) vVal]
              rw [hyV] at hyR; exact hyR
            simp only [dataSolRefutes, hdr, Bool.true_and, List.all_eq_false]
            exact ⟨(dp, 0, vVal), hvSol, by simp [hev]⟩
        simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_singleton, List.mem_filterMap] at hLmem
        obtain ⟨_, rfl, d, hdMem, hdLow⟩ := hLmem
        have hlow : ∃ low, dataLower d = some low ∧ low.1 = L.dp := by
          cases d <;> simp [conceptToLower, dataLower] at hdLow ⊢
          · obtain rfl := hdLow; rfl
          · rename_i pos; cases pos <;> simp at hdLow; obtain rfl := hdLow; exact ⟨_, _, rfl⟩
          · obtain rfl := hdLow; rfl
        obtain ⟨⟨q, rng, cnt⟩, hdlEq, hlowDp⟩ := hlow
        have himp := ((hcl.dataAnteClosed _ x.2.active k hklt ⟨etb, hetbMem, hetbPos⟩
          (by rw [hck]; rfl) hkNot).resolve_right (fun h => Bool.false_ne_true (hnoRef.symm.trans h)))
          d hdMem (q, rng, cnt) hdlEq
        rw [hck] at himp
        unfold dataImplies dataSupers at himp
        dsimp only at himp hlowDp
        rw [hlowDp] at himp
        have hcon : (subDataStar p.subData L.dp).contains dp = true := List.contains_iff_mem.mpr hdpSub
        simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
        split at himp <;> cases himp
      | dataValue dp lit pos =>
        cases pos with
        | false => simp at hunsupK
        | true =>
          dsimp only at hcc
          apply Classical.byContradiction
          intro hkNot
          have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
            unfold isCoreDataPropIRI at hcc
            simp only [Bool.and_eq_true, bne_iff_ne] at hcc
            exact hcc
          simp only [holds, unravelInterp, hnt, hnb, ↓reduceIte] at hholds
          obtain ⟨vVal, hvLit, hvSol⟩ := hholds
          have hne : nodeData c.table st (objProj x) ≠ [] := by
            intro hempty; simp [nodeDataSol, hempty] at hvSol
          obtain ⟨_, hsol, _⟩ := unravel_data_sol hcl hv₀ hne
          obtain ⟨L, hLmem, _, hdpSub, hrngEval⟩ := solveDataCSP_edge_origin_range hsol hvSol
          simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_singleton, List.mem_filterMap] at hLmem
          obtain ⟨_, rfl, d, hdMem, hdLow⟩ := hLmem
          have hlow : ∃ low, dataLower d = some low ∧ low.1 = L.dp ∧ low.2.1 = L.range := by
            cases d <;> simp [conceptToLower, dataLower] at hdLow ⊢ <;>
              first
              | (obtain rfl := hdLow; simp)
              | (rename_i pos; cases pos <;> simp at hdLow ⊢; obtain rfl := hdLow; simp)
          obtain ⟨⟨q, rng, cnt⟩, hdlEq, hlowDp, hlowRng⟩ := hlow
          rcases hcl.dataAnteClosed _ x.2.active k hklt ⟨etb, hetbMem, hetbPos⟩
            (by rw [hck]; rfl) hkNot with hallLow | hsr
          rotate_left
          · rw [hck] at hsr
            have hneB : (nodeData c.table st (objProj x)).isEmpty = false := by
              cases h : nodeData c.table st (objProj x) with
              | nil => exact absurd h hne
              | cons _ _ => rfl
            have hsolEq : nodeDataSol c st (objProj x) =
                (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st (objProj x))] [])).getD [] := by
              simp only [nodeDataSol, hneB]; rfl
            rw [hsolEq] at hvSol
            have hdec : decodeLiteral lit = some vVal := by
              first | exact hvLit | exact hvLit.symm
            simp only [dataSolRefutes, hdec, Bool.not_eq_true'] at hsr
            exact Bool.false_ne_true (hsr.symm.trans (List.contains_iff_mem.mpr hvSol))
          have himp := hallLow d hdMem (q, rng, cnt) hdlEq
          rw [hck] at himp
          unfold dataImplies dataSupers at himp
          dsimp only at himp hlowDp hlowRng
          rw [hlowDp] at himp
          rw [← hlowRng] at hrngEval
          have hcon : (subDataStar p.subData L.dp).contains dp = true := List.contains_iff_mem.mpr hdpSub
          simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
          split at himp
          · cases himp
          · split at himp
            · rename_i l'
              split at himp
              · rename_i v' v hv' hv
                split at himp
                · cases himp
                · rename_i hne'
                  apply hne'
                  have h1 : vVal = v' := by
                    simpa [evalDataRange, evalAtom, decodeLiteralsList, hv'] using hrngEval.symm
                  have h2 : vVal = v := by
                    have := hvLit
                    simp only [hv, Option.some.injEq] at this
                    exact this.symm
                  rw [← h1, h2]
              · cases himp
            · cases himp
      | dataMin n dp dr =>
        cases n with
        | zero => simp at hunsupK
        | succ m' =>
          dsimp only at hcc
          apply Classical.byContradiction
          intro hkNot
          obtain ⟨ys, hylen, _, hyq⟩ := hholds
          cases ys with
          | nil => simp at hylen
          | cons y _ =>
            obtain ⟨hyDp, _⟩ := hyq y (List.mem_cons_self ..)
            have ⟨hnt, hnb⟩ : dp ≠ topDataProperty ∧ dp ≠ bottomDataProperty := by
              unfold isCoreDataPropIRI at hcc
              simp only [Bool.and_eq_true, bne_iff_ne] at hcc
              exact hcc
            simp only [unravelInterp, hnt, hnb, ↓reduceIte] at hyDp
            obtain ⟨vVal, _, hvSol⟩ := hyDp
            have hne : nodeData c.table st (objProj x) ≠ [] := by
              intro hempty; simp [nodeDataSol, hempty] at hvSol
            obtain ⟨_, hsol, _⟩ := unravel_data_sol hcl hv₀ hne
            obtain ⟨L, hLmem, _, hdpSub⟩ := solveDataCSP_edge_origin hsol hvSol
            simp only [mkSubjectsDataCSP, List.mem_flatMap, List.mem_singleton, List.mem_filterMap] at hLmem
            obtain ⟨_, rfl, d, hdMem, hdLow⟩ := hLmem
            have hlow : ∃ low, dataLower d = some low ∧ low.1 = L.dp := by
              cases d <;> simp [conceptToLower, dataLower] at hdLow ⊢
              · obtain rfl := hdLow; rfl
              · rename_i pos; cases pos <;> simp at hdLow; obtain rfl := hdLow; exact ⟨_, _, rfl⟩
              · obtain rfl := hdLow; rfl
            obtain ⟨⟨q, rng, cnt⟩, hdlEq, hlowDp⟩ := hlow
            have himp := ((hcl.dataAnteClosed _ x.2.active k hklt ⟨etb, hetbMem, hetbPos⟩
              (by rw [hck]; rfl) hkNot).resolve_right (by rw [hck]; simp [dataSolRefutes]))
              d hdMem (q, rng, cnt) hdlEq
            rw [hck] at himp
            unfold dataImplies dataSupers at himp
            dsimp only at himp hlowDp
            rw [hlowDp] at himp
            have hcon : (subDataStar p.subData L.dp).contains dp = true := List.contains_iff_mem.mpr hdpSub
            simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at himp
            split at himp <;> cases himp
      | top | bottom | lit _ _ | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _
      | dataAll _ _ | dataMax _ _ =>
        simp at hunsupK

/-! #### `aboxSeeds` completeness helpers -/

private theorem id_bind_const' {α β : Type} {x : Id α} {f : α → Id β} {P : β → Prop}
    (hf : ∀ a, P (f a).run) : P (x >>= f).run :=
  hf x.run

private theorem forIn_list_collect {α β γ : Type} (xs : List α) (init : β)
    (body : α → β → Id (ForInStep β)) (get : β → List γ) (g : α → γ)
    (hstep : ∀ a s, (∃ s', (body a s).run = .yield s' ∧
      (∀ z ∈ get s, z ∈ get s') ∧ g a ∈ get s')) :
    (∀ z ∈ get init, z ∈ get (forIn (m := Id) xs init body).run) ∧
    (∀ a ∈ xs, g a ∈ get (forIn (m := Id) xs init body).run) := by
  induction xs generalizing init with
  | nil => exact ⟨fun _ h => h, fun _ h => by simp at h⟩
  | cons a rest ih =>
    obtain ⟨s', hs', hmono, hga⟩ := hstep a init
    have hfor : (forIn (m := Id) (a :: rest) init body).run =
        (forIn (m := Id) rest s' body).run := by
      simp only [forIn, List.forIn'_cons, Bind.bind, Id.run] at hs' ⊢
      rw [hs']
    rw [hfor]
    have hrec := ih s'
    refine ⟨fun z hz => hrec.1 z (hmono z hz), fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | htl
    · exact hrec.1 (g b) hga
    · exact hrec.2 b htl

private theorem forIn_list_collect_goal {α β γ : Type} (xs : List α) (init : β)
    (body : α → β → Id (ForInStep β)) (get : β → List γ) (g : α → γ)
    (P : β → Prop)
    (hstep : ∀ a s, ∃ s', (body a s).run = .yield s' ∧
      (∀ z ∈ get s, z ∈ get s') ∧ g a ∈ get s')
    (hgoal : ∀ res, (∀ z ∈ get init, z ∈ get res) → (∀ a ∈ xs, g a ∈ get res) → P res) :
    P (forIn (m := Id) xs init body).run :=
  let h := forIn_list_collect xs init body get g hstep
  hgoal _ h.1 h.2

private theorem aboxSeeds_labels_complete (p : Problem) :
    (∀ ac ∈ p.classAssertions, ac ∈ (aboxSeeds p).labels) ∧
    (∀ rab ∈ p.objAssertions, (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true)) ∈ (aboxSeeds p).labels) ∧
    (∀ ab ∈ p.sameInds, (ab.1, .nom ab.2 true) ∈ (aboxSeeds p).labels) ∧
    (∀ dal ∈ p.dataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 true) ∈ (aboxSeeds p).labels) ∧
    (∀ dal ∈ p.negDataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 false) ∈ (aboxSeeds p).labels) := by
  let Q (res : ABoxSeeds) : Prop :=
    (∀ ac ∈ p.classAssertions, ac ∈ res.labels) ∧
    (∀ rab ∈ p.objAssertions, (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true)) ∈ res.labels) ∧
    (∀ ab ∈ p.sameInds, (ab.1, .nom ab.2 true) ∈ res.labels) ∧
    (∀ dal ∈ p.dataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 true) ∈ res.labels) ∧
    (∀ dal ∈ p.negDataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 false) ∈ res.labels)
  show Q (aboxSeeds p)
  unfold aboxSeeds
  dsimp only
  let P1 (s : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
    ∀ ac ∈ p.classAssertions, ac ∈ s.2.2
  let P2 (s : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
    P1 s ∧ ∀ rab ∈ p.objAssertions, (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true)) ∈ s.2.2
  let P4 (s : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
    P2 s ∧ ∀ ab ∈ p.sameInds, (ab.1, .nom ab.2 true) ∈ s.2.2
  let P6 (s : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
    P4 s ∧ ∀ dal ∈ p.dataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 true) ∈ s.2.2
  let P7 (s : Array Individual × Std.HashSet String × List (Individual × Concept)) : Prop :=
    P6 s ∧ ∀ dal ∈ p.negDataAssertions, (dal.2.1, .dataValue dal.1 dal.2.2 false) ∈ s.2.2
  refine id_bind_inv P1 Q ?_ ?_
  · exact forIn_list_collect_goal (get := fun s => s.2.2) (g := fun ac => ac) (P := P1) _ _ _
      (fun ac s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
      (fun _ _ hall => hall)
  · intro s1 hs1
    refine id_bind_inv P2 Q ?_ ?_
    · exact forIn_list_collect_goal (get := fun s => s.2.2)
        (g := fun rab => (rab.2.1, .some (rab.1, false) (.nom rab.2.2 true))) (P := P2) _ _ _
        (fun rab s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
        (fun _ hmono hall => ⟨fun ac hac => hmono ac (hs1 ac hac), hall⟩)
    · intro s2 hs2
      refine id_bind_const' (P := Q) fun x1 => ?_
      refine id_bind_inv P4 Q ?_ ?_
      · exact forIn_list_collect_goal (get := fun s => s.2.2)
          (g := fun ab => (ab.1, .nom ab.2 true)) (P := P4) _ _ _
          (fun ab s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), List.mem_cons_self ..⟩)
          (fun _ hmono hall => ⟨⟨fun ac hac => hmono ac (hs2.1 ac hac), fun rab hrab => hmono _ (hs2.2 rab hrab)⟩, hall⟩)
      · intro s4 hs4
        refine id_bind_const' (P := Q) fun x2 => ?_
        refine id_bind_inv P6 Q ?_ ?_
        · exact forIn_list_collect_goal (get := fun s => s.2.2)
            (g := fun dal => (dal.2.1, .dataValue dal.1 dal.2.2 true)) (P := P6) _ _ _
            (fun dal s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
            (fun _ hmono hall => ⟨⟨⟨fun ac hac => hmono ac (hs4.1.1 ac hac), fun rab hrab => hmono _ (hs4.1.2 rab hrab)⟩,
              fun ab hab => hmono _ (hs4.2 ab hab)⟩, hall⟩)
        · intro s6 hs6
          refine id_bind_inv P7 Q ?_ ?_
          · exact forIn_list_collect_goal (get := fun s => s.2.2)
              (g := fun dal => (dal.2.1, .dataValue dal.1 dal.2.2 false)) (P := P7) _ _ _
              (fun dal s => ⟨_, rfl, fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self ..⟩)
              (fun _ hmono hall => ⟨⟨⟨⟨fun ac hac => hmono ac (hs6.1.1.1 ac hac), fun rab hrab => hmono _ (hs6.1.1.2 rab hrab)⟩,
                fun ab hab => hmono _ (hs6.1.2 ab hab)⟩, fun dal hdal => hmono _ (hs6.2 dal hdal)⟩, hall⟩)
          · intro s7 hs7
            simp only [Id.run_pure, Q]
            exact ⟨fun ac hac => List.mem_reverse.mpr (hs7.1.1.1.1 ac hac),
                   fun rab hrab => List.mem_reverse.mpr (hs7.1.1.1.2 rab hrab),
                   fun ab hab => List.mem_reverse.mpr (hs7.1.1.2 ab hab),
                   fun dal hdal => List.mem_reverse.mpr (hs7.1.2 dal hdal),
                   fun dal hdal => List.mem_reverse.mpr (hs7.2 dal hdal)⟩

private theorem unravel_holds_aboxLabel {c : CoreTBox p} {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀)
    {a : Individual} {cpt : Concept} (hmem : (a, cpt) ∈ (aboxSeeds p).labels) :
    holds (unravelInterp c st crit v₀ hcl hv₀) (unravelInd c st crit v₀ hcl hv₀ a) cpt := by
  obtain ⟨j, v, l, hlkA, hnoA, hvAct, hlkC, hlMem⟩ := hcl.aboxLabels (a, cpt) hmem
  obtain ⟨hnomV, hindVal⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkA hnoA hvAct
  have hsp := nomCanon_spec c hcl hvAct hnomV
  have hlInd : l ∈ st.labels.getD (objProj (unravelInd c st crit v₀ hcl hv₀ a)) {} := by
    simp only [objProj, hindVal, rawProj]
    exact (hsp.2.2 l).mp hlMem
  have hllt : l < c.table.concepts.size := Table.lt_of_getElem? (Table.lookup_spec hlkC)
  have hlEq : c.concept l = cpt := c.concept_eq_of_getElem? (Table.lookup_spec hlkC)
  rw [← hlEq]
  exact unravel_holds_label hcl hcore hv₀ hroot l hllt _ hlInd

private theorem nomCanon_is_nodeOf {c : CoreTBox p} {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v : Nat} (hv : ActiveNode st crit v) (hnom : hasPosNom c st v) :
    ∃ jc : Nat, st.nodeOf[jc]? = some (nomCanon c st crit v hcl hv hnom) := by
  have hspec := minNat_spec (nomCanon_exists c hcl hv hnom)
  obtain ⟨jc, _, _, _, hno, _⟩ := hspec
  exact ⟨jc, hno⟩

/-- **Unravelling Lemma (JAIR 54, Lemma 14):** For any non-critical, non-clashed node `v₀` of a
    closed saturation graph over a core OWL 2 DL problem, `unravelInterp` is a genuine model of
    `p` that realizes every label of `v₀` at `rootObj`. -/
theorem unravel_models (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀) :
    p.Models (unravelInterp c st crit v₀ hcl hv₀) := by
  have habox := aboxSeeds_labels_complete p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tbox
    intro q hq x hx
    obtain ⟨e, heMem, h1, h2⟩ := c.tboxComplete q hq
    have h1lt : e.1 < c.table.concepts.size := Table.lt_of_getElem? h1
    have h1N : e.1 < c.table.nodes.size := c.wf.size ▸ h1lt
    have h2lt : e.2 < c.table.concepts.size := Table.lt_of_getElem? h2
    have he1 : c.concept e.1 = q.sub := c.concept_eq_of_getElem? h1
    have he2 : c.concept e.2 = q.sup := c.concept_eq_of_getElem? h2
    rcases hcl.tboxAnteHandled _ x.2.active e heMem with hposE | hsupMem | href
    · have hunsE : isUnsupportedAntecedent c.table (e.1 + 1) e.1 = false :=
        isUnsupportedAntecedent_sub c.wf h1N h1N (by omega) (.refl e.1) hposE
      have hmem1 := unravel_pos_ante hcl hcore hv₀ e.1 h1lt hunsE ⟨e, heMem, .refl _⟩ x (he1.symm ▸ hx)
      have hmem2 := hcl.tboxTold _ x.2.active e heMem hmem1
      exact he2 ▸ unravel_holds_label hcl hcore hv₀ hroot e.2 h2lt x hmem2
    · exact he2 ▸ unravel_holds_label hcl hcore hv₀ hroot e.2 h2lt x hsupMem
    · exfalso
      have hrefFalse : ∀ k, ConjRefuted c st (objProj x) k →
          PosSubterm c.table e.1 k →
          ¬ holds (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k) := by
        intro k hk
        induction hk with
        | @posAbsent k hklt huns hnot =>
          intro hps hkh
          exact hnot (unravel_pos_ante hcl hcore hv₀ k hklt huns ⟨e, heMem, hps⟩ x hkh)
        | @dualPresent k nk hnklt hdual hnkMem =>
          intro _ hkh
          have hholdsNk := unravel_holds_label hcl hcore hv₀ hroot nk hnklt x hnkMem
          rw [hdual] at hholdsNk
          exact (holds_dual (unravelInterp c st crit v₀ hcl hv₀) x (c.concept k)).mp hholdsNk hkh
        | @conjL k l r hkN hnd _ ih =>
          intro hps hkh
          have hget : c.table.nodes[k]? = some (.conj l r) := by
            have h1' := Array.getElem?_eq_getElem hkN
            have h2' : c.table.nodes.getD k .top = c.table.nodes[k] := by simp [Array.getD_eq_getD_getElem?, h1']
            exact h1'.trans (congrArg some (h2'.symm.trans hnd))
          rw [c.concept_of_node_conj hget] at hkh
          exact ih (hps.trans (.conjL hnd (.refl l))) hkh.1
        | @conjR k l r hkN hnd _ ih =>
          intro hps hkh
          have hget : c.table.nodes[k]? = some (.conj l r) := by
            have h1' := Array.getElem?_eq_getElem hkN
            have h2' : c.table.nodes.getD k .top = c.table.nodes[k] := by simp [Array.getD_eq_getD_getElem?, h1']
            exact h1'.trans (congrArg some (h2'.symm.trans hnd))
          rw [c.concept_of_node_conj hget] at hkh
          exact ih (hps.trans (.conjR hnd (.refl r))) hkh.2
      exact hrefFalse e.1 href (.refl e.1) (he1.symm ▸ hx)
  · -- rules
    intro rs hrs x y hxy
    have ⟨hc1, hc2⟩ := hcore.rulesCore rs hrs
    exact (holdsOriented_unravel_iff hcl hv₀ hc2 x y).mpr
      (.rule hrs ((holdsOriented_unravel_iff hcl hv₀ hc1 x y).mp hxy))
  · -- chains
    intro ch hch x y hpath
    have ⟨hcHead, hcBody⟩ := hcore.chainsCore ch hch
    have hrelPath : ∀ (w : List Sabrina.ALC.OrientedRole) (u v : UnravelObj c st crit v₀ hcl),
        (∀ r ∈ w, isCoreObjPropIRI r.1 = true) →
        objPath (unravelInterp c st crit v₀ hcl hv₀) w u v →
        relPath (ClosedRel c st crit v₀ hcl) w u v := by
      intro w
      induction w with
      | nil => intro _ _ _ h; exact h
      | cons r rs ihw =>
        intro u v hcw ⟨z, hz, hrest⟩
        exact ⟨z, (holdsOriented_unravel_iff hcl hv₀ (hcw r (List.mem_cons_self ..)) u z).mp hz,
          ihw z v (fun r' hr' => hcw r' (List.mem_cons_of_mem _ hr')) hrest⟩
    exact (holdsOriented_unravel_iff hcl hv₀ hcHead x y).mpr
      (.chain hch (hrelPath ch.body x y hcBody hpath))
  · -- reflexive
    intro r hr x
    exact (holdsOriented_unravel_iff hcl hv₀ (hcore.charsCore.1 r hr).1 x x).mpr
      (unravel_reflexive hcore hr x)
  · -- irreflexive
    intro r hr x hxx
    exact unravel_irreflexive hcore hr x
      ((holdsOriented_unravel_iff hcl hv₀ (hcore.charsCore.2.1 r hr).1 x x).mp hxx)
  · -- asymmetric
    intro r hr x y hxy hyx
    have hc := (hcore.charsCore.2.2.1 r hr).1
    exact unravel_asymmetric hcore hr x y
      ⟨(holdsOriented_unravel_iff hcl hv₀ hc x y).mp hxy,
       (holdsOriented_unravel_iff hcl hv₀ hc y x).mp hyx⟩
  · -- disjoint
    intro rs hrs x y ⟨h1, h2⟩
    have ⟨hc1, hc2, _, _⟩ := hcore.charsCore.2.2.2 rs hrs
    exact unravel_disjoint hcore hrs x y
      ⟨(holdsOriented_unravel_iff hcl hv₀ hc1 x y).mp h1,
       (holdsOriented_unravel_iff hcl hv₀ hc2 x y).mp h2⟩
  · -- subData
    intro rs hrs x y hxy
    have ⟨hc1, hc2⟩ := hcore.dataCore.1 rs hrs
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : rs.1 ≠ topDataProperty ∧ rs.1 ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc1; simp only [Bool.and_eq_true, bne_iff_ne] at hc1; exact hc1
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at hxy
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact (hdpIff rs.2 hc2 y).mpr
        (solEdge_subData hsol (unravelInterp c st crit v₀ hcl hv₀) hrs 0 y ((hdpIff rs.1 hc1 y).mp hxy))
  · -- disjointData
    intro rs hrs x y ⟨h1, h2⟩
    have ⟨hc1, hc2⟩ := hcore.dataCore.2.1 rs hrs
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : rs.1 ≠ topDataProperty ∧ rs.1 ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc1; simp only [Bool.and_eq_true, bne_iff_ne] at hc1; exact hc1
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at h1
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact solEdge_disjointData hsol (unravelInterp c st crit v₀ hcl hv₀) hrs 0 y
        ⟨(hdpIff rs.1 hc1 y).mp h1, (hdpIff rs.2 hc2 y).mp h2⟩
  · -- funcData
    intro r hr x y z hy hz
    have hc := hcore.dataCore.2.2.1 r hr
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : r ≠ topDataProperty ∧ r ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at hy
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact solEdge_funcData hsol (unravelInterp c st crit v₀ hcl hv₀) (List.mem_cons_self ..) hr
        y z ((hdpIff r hc y).mp hy) ((hdpIff r hc z).mp hz)
  · -- dataRanges
    intro rd hrd x y hy
    have ⟨hc, hdOk⟩ := hcore.dataCore.2.2.2 rd hrd
    by_cases hne : nodeData c.table st (objProj x) = []
    · have ⟨hnt, hnb⟩ : rd.1 ≠ topDataProperty ∧ rd.1 ≠ bottomDataProperty := by
        unfold isCoreDataPropIRI at hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc
      simp [unravelInterp, hnt, hnb, nodeDataSol, hne] at hy
    · obtain ⟨_, hsol, hdpIff⟩ := unravel_data_sol hcl hv₀ hne
      exact solEdge_dataRanges hsol (unravelInterp c st crit v₀ hcl hv₀) (List.mem_cons_self ..)
        hrd hdOk y ((hdpIff rd.1 hc y).mp hy)
  · -- keys
    intro k hk; rw [hcore.noKeys] at hk; simp at hk
  · -- classAssertions
    intro ac hac
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.1 ac hac)
  · -- objAssertions
    intro rab hrab
    have h := unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.1 rab hrab)
    obtain ⟨y, hrel, hyEq⟩ := h
    exact hyEq ▸ hrel
  · -- negObjAssertions
    intro rab hrab hrel
    have ⟨hnoCh, ja, va, jb, vb, ρ, hlkA, hnoA, hvaAct, hlkB, hnoB, hvbAct, hlkR, hnoAOut, hnoBOut⟩ :=
      hcl.aboxNegObj rab hrab
    have hna : ¬ AffectedRole p (rab.1, false) := fun ⟨ch, hch, _⟩ => by rw [hnoCh] at hch; simp at hch
    have hclRel : ClosedRel c st crit v₀ hcl (rab.1, false)
        (unravelInd c st crit v₀ hcl hv₀ rab.2.1) (unravelInd c st crit v₀ hcl hv₀ rab.2.2) :=
      (holdsOriented_unravel_iff hcl hv₀ (r := (rab.1, false))
        (hcore.aboxCore.2.1 rab hrab).1 _ _).mp hrel
    obtain ⟨r₀, hraw, hsub⟩ := closedRel_of_not_affected hna hclRel
    obtain ⟨hnomA, hindA⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkA hnoA hvaAct
    obtain ⟨hnomB, hindB⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkB hnoB hvbAct
    have hspA := nomCanon_spec c hcl hvaAct hnomA
    have hspB := nomCanon_spec c hcl hvbAct hnomB
    have hjaVa : ja ∈ st.labels.getD va {} := by
      have hrep := (hcl.nodeOfWf ja va hnoA).2; rw [← hrep]; exact hcl.repInLabels va hvaAct
    have hjbVb : jb ∈ st.labels.getD vb {} := by
      have hrep := (hcl.nodeOfWf jb vb hnoB).2; rw [← hrep]; exact hcl.repInLabels vb hvbAct
    have hρlt : ρ < c.table.roles.size := Table.lt_of_getElem? (Table.lookupRole_spec hlkR)
    have hρeq : c.role ρ = (rab.1, false) := c.role_eq_of_getElem? (Table.lookupRole_spec hlkR)
    have ⟨jcA, hnoCA⟩ := nomCanon_is_nodeOf hcl hvaAct hnomA
    have ⟨jdB, hnoCB⟩ := nomCanon_is_nodeOf hcl hvbAct hnomB
    have hjaCA : ja ∈ st.labels.getD (nomCanon c st crit va hcl hvaAct hnomA) {} := (hspA.2.2 ja).mp hjaVa
    have hjbCB : jb ∈ st.labels.getD (nomCanon c st crit vb hcl hvbAct hnomB) {} := (hspB.2.2 jb).mp hjbVb
    rcases hraw with ⟨heqInd, ρ₀, hρ₀, hcr⟩ | ⟨_, _, _, hyC, _⟩ | ⟨_, _, _, hxC, _⟩ |
      ⟨rnomB, hyNom, e, he, ⟨hnomE, hcanonE⟩, hcr⟩ | ⟨rnomA, hxNom, e, he, ⟨hnomE, hcanonE⟩, hcr⟩
    · -- Self-loop on `ca = cb`
      have hcaEq : nomCanon c st crit va hcl hvaAct hnomA = nomCanon c st crit vb hcl hvbAct hnomB := by
        have hv : (unravelInd c st crit v₀ hcl hv₀ rab.2.1).val =
            (unravelInd c st crit v₀ hcl hv₀ rab.2.2).val := congrArg Subtype.val heqInd
        rw [hindA, hindB] at hv; injection hv
      have hρ₀' : ρ₀ ∈ st.loops.getD (nomCanon c st crit va hcl hvaAct hnomA) {} := by
        simpa [objProj, hindA, rawProj] using hρ₀
      have hsup := superRoles_of_roleSubStar c hcore.canon
        (hcl.loopsWf _ hspA.1 ρ₀ hρ₀') hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
      exact (hnoAOut jcA _ hnoCA hspA.1 hjaCA).1
        ⟨hcl.loopsUpClosed _ hspA.1 ρ₀ hρ₀' ρ hsup, hcaEq.symm ▸ hjbCB⟩
    · rw [hindB] at hyC; cases hyC
    · rw [hindA] at hxC; cases hxC
    · -- Forward nominal edge from `ca` to `cb`
      have hrnomEq : rnomB = nomCanon c st crit vb hcl hvbAct hnomB := by
        rw [hindB] at hyNom; injection hyNom with h; exact h.symm
      have he' : e ∈ (st.out.getD (nomCanon c st crit va hcl hvaAct hnomA) #[]).toList := by
        simpa [objProj, hindA, rawProj] using he
      have hwf := hcl.outWf _ hspA.1 e he'
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hρlt (hcr.symm ▸ hρeq.symm ▸ hsub)
      have hspE := nomCanon_spec c hcl (hcl.activeOut _ hspA.1 e he') hnomE
      have hjbE : jb ∈ st.labels.getD e.target {} := (hspE.2.2 jb).mpr (by rw [hcanonE, hrnomEq]; exact hjbCB)
      exact (hnoAOut jcA _ hnoCA hspA.1 hjaCA).2 e he' ⟨hsup, hjbE⟩
    · -- Backward nominal edge from `cb` to `ca`
      have hrnomEq : rnomA = nomCanon c st crit va hcl hvaAct hnomA := by
        rw [hindA] at hxNom; injection hxNom with h; exact h.symm
      have he' : e ∈ (st.out.getD (nomCanon c st crit vb hcl hvbAct hnomB) #[]).toList := by
        simpa [objProj, hindB, rawProj] using he
      have hwf := hcl.outWf _ hspB.1 e he'
      have hinv := c.index_inverse_sound hρlt
      have hinvEq : c.role (c.index.inverse.getD ρ ρ) = flipRole (rab.1, false) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD ρ ρ) = flipRole (c.role ρ) at h2
        rw [h2, hρeq]
      have hsup := superRoles_of_roleSubStar c hcore.canon hwf.2.1 hinv.1
        (by rw [hcr, hinvEq]; exact hsub.flip)
      have hspE := nomCanon_spec c hcl (hcl.activeOut _ hspB.1 e he') hnomE
      have hjaE : ja ∈ st.labels.getD e.target {} := (hspE.2.2 ja).mpr (by rw [hcanonE, hrnomEq]; exact hjaCA)
      exact hnoBOut jdB _ hnoCB hspB.1 hjbCB e he' ⟨hsup, hjaE⟩
  · -- sameInds
    intro ab hab
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.2.1 ab hab)
  · -- diffInds
    intro ab hab heq
    obtain ⟨ja, va, jb, vb, hlkA, hnoA, hvaAct, hlkB, hnoB, hvbAct, hjbNotVa⟩ :=
      hcl.aboxDiffInds ab hab
    obtain ⟨hnomA, hindA⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkA hnoA hvaAct
    obtain ⟨hnomB, hindB⟩ := unravel_ind_eq_of_lookup hcl hv₀ hlkB hnoB hvbAct
    have hcaEq : nomCanon c st crit va hcl hvaAct hnomA = nomCanon c st crit vb hcl hvbAct hnomB := by
      have hv : (unravelInd c st crit v₀ hcl hv₀ ab.1).val =
          (unravelInd c st crit v₀ hcl hv₀ ab.2).val := congrArg Subtype.val heq
      rw [hindA, hindB] at hv; injection hv
    have hspA := nomCanon_spec c hcl hvaAct hnomA
    have hspB := nomCanon_spec c hcl hvbAct hnomB
    have hjbVb : jb ∈ st.labels.getD vb {} := by
      have hrep := (hcl.nodeOfWf jb vb hnoB).2; rw [← hrep]; exact hcl.repInLabels vb hvbAct
    have hjbVa : jb ∈ st.labels.getD va {} :=
      (hspA.2.2 jb).mpr (hcaEq ▸ (hspB.2.2 jb).mp hjbVb)
    exact hjbNotVa hjbVa
  · -- dataAssertions
    intro dal hdal
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.2.2.1 dal hdal)
  · -- negDataAssertions
    intro dal hdal
    exact unravel_holds_aboxLabel hcl hcore hv₀ hroot (habox.2.2.2.2 dal hdal)

/-- Exact named-class membership at `rootObj`: a core named class `A` holds at `rootObj`
    in `unravelInterp` iff `A` appears as a positive literal label of `v₀`. -/
theorem unravel_named_iff (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hv₀ : ActiveNode st crit v₀)
    {a : IRI} (hcoreA : isCoreClassIRI a = true) :
    (unravelInterp c st crit v₀ hcl hv₀).classes a (rootObj c st crit v₀ hcl hv₀) ↔
      ∃ j ∈ st.labels.getD v₀ {}, c.concept j = .lit a true := by
  have ⟨hnt, hnb⟩ : a ≠ thing ∧ a ≠ nothing := by
    unfold isCoreClassIRI at hcoreA
    simp only [Bool.and_eq_true, bne_iff_ne] at hcoreA
    exact hcoreA
  simp only [unravelInterp, hnt, hnb, ↓reduceIte]
  constructor
  · rintro ⟨j, hj, hcj⟩
    exact ⟨j, (rootObj_labels_iff c hcl hv₀ j).mp hj, hcj⟩
  · rintro ⟨j, hj, hcj⟩
    exact ⟨j, (rootObj_labels_iff c hcl hv₀ j).mpr hj, hcj⟩

/-- Unravelling corollary: if `v₀` is non-critical and non-clashed in a closed saturation graph,
    then its representative concept is satisfiable, and a core named class `B` subsumes `v₀`'s
    representative across all models of `p` iff `B` is in `st.labels[v₀]`. -/
theorem unravel_root_sat_and_complete (c : CoreTBox p) {st : State} {crit : Array Bool} {v₀ : Nat}
    (hcl : SatClosed c st crit) (hcore : CoreProblem c) (hv₀ : ActiveNode st crit v₀)
    (hroot : RootSomeOk c st crit v₀) :
    let i := unravelInterp c st crit v₀ hcl hv₀
    let x₀ := rootObj c st crit v₀ hcl hv₀
    p.Models i ∧
    holds i x₀ (c.concept (st.rep.getD v₀ 0)) ∧
    ∀ a : IRI, isCoreClassIRI a = true →
      ((∀ (i' : Interpretation datatypeMap), p.Models i' →
          ∀ x : i'.Object, holds i' x (c.concept (st.rep.getD v₀ 0)) → i'.classes a x) →
        ∃ j ∈ st.labels.getD v₀ {}, c.concept j = .lit a true) := by
  have hm := unravel_models c hcl hcore hv₀ hroot
  have hrepMem : st.rep.getD v₀ 0 ∈ st.labels.getD v₀ {} := hcl.repInLabels v₀ hv₀
  have hreplt : st.rep.getD v₀ 0 < c.table.concepts.size := hcl.labelInBounds v₀ hv₀ _ hrepMem
  have hrepRoot : st.rep.getD v₀ 0 ∈ st.labels.getD (objProj (rootObj c st crit v₀ hcl hv₀)) {} :=
    (rootObj_labels_iff c hcl hv₀ _).mpr hrepMem
  have hholds := unravel_holds_label hcl hcore hv₀ hroot _ hreplt (rootObj c st crit v₀ hcl hv₀) hrepRoot
  refine ⟨hm, hholds, fun a hcoreA hsub => ?_⟩
  exact (unravel_named_iff c hcl hv₀ hcoreA).mp (hsub _ hm _ hholds)

/-! ### 8. Certified closure checking & combined soundness/completeness headlines -/

/-! #### 8.1 Executable check combinators -/

private def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i => if f i then allRangeAux f rem (i + 1) else false

private def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  allRangeAux f n 0

private theorem allRangeAux_sound (f : Nat → Bool) (rem i : Nat)
    (h : allRangeAux f rem i = true) :
    ∀ k, i ≤ k → k < i + rem → f k = true := by
  induction rem generalizing i with
  | zero => intro k h1 h2; omega
  | succ rem ih =>
    intro k h1 h2
    unfold allRangeAux at h
    cases hfi : f i with
    | false => rw [hfi] at h; simp at h
    | true =>
      rw [hfi] at h; simp only [↓reduceIte] at h
      by_cases hk : k = i
      · subst hk; exact hfi
      · exact ih (i + 1) h k (by omega) (by omega)

private theorem allRange_sound {n : Nat} {f : Nat → Bool}
    (h : allRange n f = true) : ∀ i, i < n → f i = true :=
  fun i hi => allRangeAux_sound f n 0 h i (Nat.zero_le i) (by omega)

private def allHashSet {α : Type} [BEq α] [Hashable α]
    (s : Std.HashSet α) (f : α → Bool) : Bool :=
  s.fold (fun acc x => acc && f x) true

private theorem foldl_and_true {α : Type} (l : List α) (f : α → Bool) (init : Bool)
    (h : l.foldl (fun acc x => acc && f x) init = true) :
    init = true ∧ ∀ x ∈ l, f x = true := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ hx => by simp at hx⟩
  | cons a rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, hrest⟩ := ih (init && f a) h
    obtain ⟨hi, ha⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨hi, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha
    · exact hrest x hmem

private theorem allHashSet_sound {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} {f : α → Bool} (h : allHashSet s f = true) :
    ∀ x ∈ s, f x = true := by
  unfold allHashSet at h
  rw [Std.HashSet.fold_eq_foldl_toList] at h
  have hall := (foldl_and_true s.toList f true h).2
  exact fun x hx => hall x (Std.HashSet.mem_toList.mpr hx)

private def allHashMap {κ ν : Type} [BEq κ] [Hashable κ]
    (m : Std.HashMap κ ν) (f : κ → ν → Bool) : Bool :=
  m.fold (fun acc k v => acc && f k v) true

private theorem allHashMap_sound {κ ν : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    {m : Std.HashMap κ ν} {f : κ → ν → Bool} (h : allHashMap m f = true) :
    ∀ k v, m[k]? = some v → f k v = true := by
  unfold allHashMap at h
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  have hall := (foldl_and_true m.toList (fun kv => f kv.1 kv.2) true h).2
  exact fun k v hget => hall (k, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget)

private theorem array_mem_toList_iff {α : Type} {a : Array α} {x : α} :
    x ∈ a.toList ↔ ∃ (i : Nat) (h : i < a.size), a[i] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using hi, rfl⟩

private theorem array_all_sound {α : Type} {a : Array α} {f : α → Bool}
    (h : a.all f = true) : ∀ x ∈ a.toList, f x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := array_mem_toList_iff.mp hx
  exact (Array.all_eq_true.mp h) i hi

private theorem not_mem_of_hashSet_isEmpty {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {s : Std.HashSet α} (h : s.isEmpty = true) : ∀ x, x ∉ s :=
  Std.HashSet.isEmpty_iff_forall_not_mem.mp h

private theorem hashSet_ofArray_mem {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (a : Array α) {x : α}
    (h : x ∈ a.foldl (fun (s : Std.HashSet α) y => s.insert y) {}) :
    x ∈ a.toList := by
  have hgen : ∀ (l : List α) (s : Std.HashSet α),
      x ∈ l.foldl (fun (acc : Std.HashSet α) y => acc.insert y) s →
      x ∈ s ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro s hx; exact .inl hx
    | cons y rest ih =>
      intro s hx
      simp only [List.foldl_cons] at hx
      rcases ih (s.insert y) hx with h1 | h2
      · rcases Std.HashSet.mem_insert.mp h1 with hbeq | h0
        · exact .inr (beq_iff_eq.mp hbeq ▸ List.mem_cons_self ..)
        · exact .inl h0
      · exact .inr (List.mem_cons_of_mem y h2)
  rw [← Array.foldl_toList] at h
  rcases hgen a.toList {} h with hem | hmem
  · simp at hem
  · exact hmem

private def isActive (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  decide (v < st.rep.size) && !crit.getD v false && !st.clashed.getD v false

private theorem isActive_iff {st : State} {crit : Array Bool} {v : Nat} :
    isActive st crit v = true ↔ ActiveNode st crit v := by
  unfold isActive ActiveNode
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

private abbrev mapPush {α : Type} (m : Std.HashMap Nat (Array α)) (k : Nat) (v : α) :
    Std.HashMap Nat (Array α) :=
  m.alter k fun o => some ((o.getD #[]).push v)

/-! #### 8.2 Certified `CoreProblem` checker -/

/-- Executable O(|problem|) verifier for `CoreProblem c`. -/
def certifyCoreProblem (c : CoreTBox p) : Bool :=
  let t := c.table
  let canonConcepts := allRange t.concepts.size fun j =>
    if h : j < t.concepts.size then t.lookup (t.concepts[j]'h) == some j else true
  let canonRoles := allRange t.roles.size fun r =>
    if h : r < t.roles.size then t.lookupRole (t.roles[r]'h) == some r else true
  let noKeys := p.keys.isEmpty
  let chainsGe2 := p.chains.all fun ch => decide (ch.body.length ≥ 2)
  let chainsInterned := p.chains.all fun ch =>
    (t.lookupRole (ch.head, false)).isSome && (ch.body.mapM (fun r => t.lookupRole r)).isSome
  let rolesCore := allRange t.roles.size fun r => isCoreObjPropIRI (c.role r).1
  let rulesCore := p.rules.all fun rs => isCoreObjPropIRI rs.1.1 && isCoreObjPropIRI rs.2.1
  let chainsCore := p.chains.all fun ch =>
    isCoreObjPropIRI ch.head && ch.body.all fun r => isCoreObjPropIRI r.1
  let charsCore :=
    p.chars.reflexive.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.irreflexive.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.asymmetric.all (fun r => isCoreObjPropIRI r && (t.lookupRole (r, false)).isSome) &&
    p.chars.disjoint.all (fun rs =>
      isCoreObjPropIRI rs.1.1 && isCoreObjPropIRI rs.2.1 &&
      (t.lookupRole rs.1).isSome && (t.lookupRole rs.2).isSome)
  let dataCore :=
    p.subData.all (fun rs => isCoreDataPropIRI rs.1 && isCoreDataPropIRI rs.2) &&
    p.disjointData.all (fun rs => isCoreDataPropIRI rs.1 && isCoreDataPropIRI rs.2) &&
    p.funcData.all isCoreDataPropIRI &&
    p.dataRanges.all (fun rd => isCoreDataPropIRI rd.1 && rd.2.isSROIQD)
  let conceptsCore := allRange t.concepts.size fun j =>
    match c.concept j with
    | .lit a _ => isCoreClassIRI a
    | .self r _ => isCoreObjPropIRI r.1 && (t.lookupRole r).isSome
    | .dataSome dp _ | .dataAll dp _ | .dataMin _ dp _ | .dataMax _ dp _ => isCoreDataPropIRI dp
    | .dataValue dp _ _ => isCoreDataPropIRI dp
    | _ => true
  let aboxCore :=
    p.objAssertions.all (fun rab => isCoreObjPropIRI rab.1) &&
    p.negObjAssertions.all (fun rab => isCoreObjPropIRI rab.1 && (t.lookupRole (rab.1, false)).isSome) &&
    p.dataAssertions.all (fun ral => isCoreDataPropIRI ral.1) &&
    p.negDataAssertions.all (fun ral => isCoreDataPropIRI ral.1)
  canonConcepts && canonRoles && noKeys && chainsGe2 && chainsInterned &&
  rolesCore && rulesCore && chainsCore && charsCore && dataCore &&
  conceptsCore && aboxCore && !negativeDataAntecedent c c.index

theorem certifyCoreProblem_sound (c : CoreTBox p) (h : certifyCoreProblem c = true) :
    CoreProblem c := by
  unfold certifyCoreProblem at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcC, hcR⟩, hnk⟩, hcg⟩, hci⟩, hrc⟩, hrul⟩, hchc⟩,
    ⟨⟨⟨hcr1, hcr2⟩, hcr3⟩, hcr4⟩⟩, ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩⟩, hconc⟩,
    ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩⟩, hnegd⟩
  refine {
    canon := {
      lookupComplete := fun j hj => by
        have h1 := allRange_sound hcC j hj
        simp only [hj, ↓reduceDIte, beq_iff_eq] at h1
        exact h1
      lookupRoleComplete := fun r hr => by
        have h1 := allRange_sound hcR r hr
        simp only [hr, ↓reduceDIte, beq_iff_eq] at h1
        exact h1
    }
    noKeys := List.isEmpty_iff.mp hnk
    chainsGe2 := fun ch hch => decide_eq_true_eq.mp (List.all_eq_true.mp hcg ch hch)
    chainsInterned := fun ch hch => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hci ch hch)
    rolesCore := fun r hr => allRange_sound hrc r hr
    rulesCore := fun rs hrs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrul rs hrs)
    chainsCore := fun ch hch => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hchc ch hch)
      exact ⟨h1, fun r hr => List.all_eq_true.mp h2 r hr⟩
    charsCore := ⟨
      fun r hr => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcr1 r hr),
      fun r hr => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcr2 r hr),
      fun r hr => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcr3 r hr),
      fun rs hrs => by
        have h1 := List.all_eq_true.mp hcr4 rs hrs
        simp only [Bool.and_eq_true] at h1
        exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩⟩
    dataCore := ⟨
      fun rs hrs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd1 rs hrs),
      fun rs hrs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd2 rs hrs),
      fun r hr => List.all_eq_true.mp hd3 r hr,
      fun rd hrd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hd4 rd hrd)⟩
    conceptsCore := fun j hj => by
      have h1 := allRange_sound hconc j hj
      cases hcj : c.concept j with
      | lit a pos => rw [hcj] at h1; exact h1
      | self r pos => rw [hcj] at h1; exact Bool.and_eq_true_iff.mp h1
      | dataSome dp dr => rw [hcj] at h1; exact h1
      | dataAll dp dr => rw [hcj] at h1; exact h1
      | dataValue dp l pos => rw [hcj] at h1; exact h1
      | dataMin n dp dr => rw [hcj] at h1; exact h1
      | dataMax n dp dr => rw [hcj] at h1; exact h1
      | top | bottom | nom _ _ | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ => trivial
    aboxCore := ⟨
      fun rab hrab => List.all_eq_true.mp ha1 rab hrab,
      fun rab hrab => Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha2 rab hrab),
      fun ral hral => List.all_eq_true.mp ha3 ral hral,
      fun ral hral => List.all_eq_true.mp ha4 ral hral⟩
    noNegDataAnte := hnegd
  }

/-! #### 8.3 Certified `SatClosed` checker (O(|active graph|)) -/

/-- Collect `PosSubterm`-reachable concept ids starting from `c.tbox` antecedents. -/
private def collectPosSubterms (t : Table) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, k :: rest, seen =>
    if seen.contains k then collectPosSubterms t fuel rest seen
    else
      let seen' := seen.insert k
      match t.nodes.getD k .top with
      | .conj l r | .disj l r => collectPosSubterms t fuel (l :: r :: rest) seen'
      | .some _ f | .min 1 _ f => collectPosSubterms t fuel (f :: rest) seen'
      | _ => collectPosSubterms t fuel rest seen'

private def posSubtermSet (c : CoreTBox p) : Std.HashSet Nat :=
  let roots := c.tbox.toList.map Prod.fst
  collectPosSubterms c.table (roots.length + 2 * c.table.nodes.size + 1) roots {}

private def checkPosSetClosed (c : CoreTBox p) (posSet : Std.HashSet Nat) : Bool :=
  c.tbox.all (fun e => posSet.contains e.1) &&
  allHashSet posSet fun k =>
    match c.table.nodes.getD k .top with
    | .conj l r | .disj l r => posSet.contains l && posSet.contains r
    | .some _ f | .min 1 _ f => posSet.contains f
    | _ => true

private theorem posSet_closed_sound (c : CoreTBox p) {posSet : Std.HashSet Nat}
    (h : checkPosSetClosed c posSet = true)
    {a k : Nat} (ha : a ∈ posSet) (hsub : PosSubterm c.table a k) : k ∈ posSet := by
  obtain ⟨_, hstep⟩ := Bool.and_eq_true_iff.mp h
  have hall := allHashSet_sound hstep
  induction hsub with
  | refl => exact ha
  | @conjL a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).1)
  | @conjR a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).2)
  | @disjL a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).1)
  | @disjR a l r k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h1).2)
  | @someF a r f k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp h1)
  | @min1F a r f k hnd _ ih =>
    have h1 := hall a ha; rw [hnd] at h1
    exact ih (Std.HashSet.contains_iff_mem.mp h1)

private theorem mem_posSet_of_tbox_posSubterm (c : CoreTBox p) {posSet : Std.HashSet Nat}
    (h : checkPosSetClosed c posSet = true)
    {k : Nat} (hk : ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) : k ∈ posSet := by
  obtain ⟨e, he, hsub⟩ := hk
  have he1 : e.1 ∈ posSet :=
    Std.HashSet.contains_iff_mem.mp (array_all_sound (Bool.and_eq_true_iff.mp h).1 e he)
  exact posSet_closed_sound c h he1 hsub

/-- Check that `affSet` contains all roles affected by `p.chains`. -/
private def checkAffSetClosed (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      (ix.superRoles.getD h #[]).all affSet.contains &&
      (ix.superRoles.getD (ix.inverse.getD h h) #[]).all affSet.contains

private theorem mem_affSet_of_affected (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    {ρ : Nat} (hρlt : ρ < c.table.roles.size) (ha : AffectedRole p (c.role ρ)) :
    ρ ∈ affSet := by
  obtain ⟨ch, hch, hsub | hsub⟩ := ha
  · have hchOk := List.all_eq_true.mp haff ch hch
    cases hlk : c.table.lookupRole (ch.head, false) with
    | none => rw [hlk] at hchOk; simp at hchOk
    | some h =>
      rw [hlk] at hchOk
      obtain ⟨hfwd, _⟩ := Bool.and_eq_true_iff.mp hchOk
      have hspec := Table.lookupRole_spec hlk
      have hlt : h < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role h = (ch.head, false) := c.role_eq_of_getElem? hspec
      have hsup := superRoles_of_roleSubStar c hcore.canon hlt hρlt (heq.symm ▸ hsub)
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hfwd ρ hsup)
  · have hchOk := List.all_eq_true.mp haff ch hch
    cases hlk : c.table.lookupRole (ch.head, false) with
    | none => rw [hlk] at hchOk; simp at hchOk
    | some h =>
      rw [hlk] at hchOk
      obtain ⟨_, hrev⟩ := Bool.and_eq_true_iff.mp hchOk
      have hspec := Table.lookupRole_spec hlk
      have hlt : h < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role h = (ch.head, false) := c.role_eq_of_getElem? hspec
      have hinv := c.index_inverse_sound hlt
      have hinvEq : c.role (c.index.inverse.getD h h) = (ch.head, true) := by
        have h2 := hinv.2
        change c.role (c.index.inverse.getD h h) = flipRole (c.role h) at h2
        rw [h2, heq]; rfl
      have hsup := superRoles_of_roleSubStar c hcore.canon hinv.1 hρlt (hinvEq.symm ▸ hsub)
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound hrev ρ hsup)

private theorem not_affected_of_not_mem_affSet (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    {ρ : Nat} (hρlt : ρ < c.table.roles.size) (hnot : affSet.contains ρ = false) :
    ¬ AffectedRole p (c.role ρ) := by
  intro ha
  have hmem := mem_affSet_of_affected c hcore haff hρlt ha
  rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnot
  cases hnot

/-- Check `NonComposedChains p`. -/
private def checkNonComposedChains (c : CoreTBox p) (ix : CoreTBox.Index) (affSet : Std.HashSet Nat) : Bool :=
  p.chains.all fun ch =>
    match c.table.lookupRole (ch.head, false) with
    | none => false
    | some h =>
      if ch.body == [(ch.head, false), (ch.head, false)] then
        p.chains.all fun ch' =>
          ch' == ch || match c.table.lookupRole (ch'.head, false) with
          | none => false
          | some h' =>
            !(ix.superRoles.getD h' #[]).contains h &&
            !(ix.superRoles.getD (ix.inverse.getD h' h') #[]).contains h
      else
        ch.body.all fun b => match c.table.lookupRole b with
          | some br => !affSet.contains br
          | none => false

private theorem checkNonComposedChains_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {affSet : Std.HashSet Nat} (haff : checkAffSetClosed c c.index affSet = true)
    (h : checkNonComposedChains c c.index affSet = true) : NonComposedChains p := by
  intro ch hch
  have h1 := List.all_eq_true.mp h ch hch
  cases hlk : c.table.lookupRole (ch.head, false) with
  | none => rw [hlk] at h1; simp at h1
  | some hid =>
    rw [hlk] at h1; dsimp only at h1
    have hspec := Table.lookupRole_spec hlk
    have hlt : hid < c.table.roles.size := Table.lt_of_getElem? hspec
    have heq : c.role hid = (ch.head, false) := c.role_eq_of_getElem? hspec
    by_cases htr : (ch.body == [(ch.head, false), (ch.head, false)]) = true
    · rw [ite_eq_left htr] at h1
      refine .inl ⟨beq_iff_eq.mp htr, fun ch' hch' hne => ?_⟩
      have h2 := List.all_eq_true.mp h1 ch' hch'
      have hneB : (ch' == ch) = false := beq_false_of_ne hne
      rw [hneB, Bool.false_or] at h2
      cases hlk' : c.table.lookupRole (ch'.head, false) with
      | none => rw [hlk'] at h2; simp at h2
      | some hid' =>
        rw [hlk'] at h2; dsimp only at h2
        obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.mp h2
        have hspec' := Table.lookupRole_spec hlk'
        have hlt' : hid' < c.table.roles.size := Table.lt_of_getElem? hspec'
        have heq' : c.role hid' = (ch'.head, false) := c.role_eq_of_getElem? hspec'
        have hinv' := c.index_inverse_sound hlt'
        have hinvEq' : c.role (c.index.inverse.getD hid' hid') = (ch'.head, true) := by
          have h2' := hinv'.2
          change c.role (c.index.inverse.getD hid' hid') = flipRole (c.role hid') at h2'
          rw [h2', heq']; rfl
        constructor
        · intro hsub
          have hsup := superRoles_of_roleSubStar c hcore.canon hlt' hlt (by rw [heq', heq]; exact hsub)
          have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
          rw [hc] at hn1; cases hn1
        · intro hsub
          have hsup := superRoles_of_roleSubStar c hcore.canon hinv'.1 hlt (by rw [hinvEq', heq]; exact hsub)
          have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
          rw [hc] at hn2; cases hn2
    · rw [ite_eq_right htr] at h1
      refine .inr fun b hb => ?_
      have h2 := List.all_eq_true.mp h1 b hb
      cases hlkb : c.table.lookupRole b with
      | none => rw [hlkb] at h2; simp at h2
      | some br =>
        rw [hlkb] at h2; dsimp only at h2
        have hspecb := Table.lookupRole_spec hlkb
        have hltb : br < c.table.roles.size := Table.lt_of_getElem? hspecb
        have heqb : c.role br = b := c.role_eq_of_getElem? hspecb
        rw [← heqb]
        exact not_affected_of_not_mem_affSet c hcore haff hltb (by simpa using h2)

/-- Sub-checker 1: sizes, `nodeOfWf`, `labelInBounds`, `repInLabels`, `topInLabels`, `labelListIff`. -/
private def certSizesAndNodes (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let n := st.rep.size
  let sizesOk :=
    st.labels.size == n && st.labelList.size == n && st.out.size == n &&
    st.inn.size == n && st.loops.size == n && st.clashed.size == n && crit.size == n
  let nodeOfOk := allHashMap st.nodeOf fun k v =>
    decide (v < n) && st.rep.getD v 0 == k
  let topOpt := c.table.lookup .top
  let nodesOk := allRange n fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let llSet : Std.HashSet Nat := ll.foldl (fun s j => s.insert j) {}
      let llSub := ll.all fun j => lab.contains j && decide (j < c.table.concepts.size)
      let labSub := allHashSet lab llSet.contains
      let repOk := lab.contains (st.rep.getD v 0)
      let topOk := match topOpt with | some j => lab.contains j | none => true
      llSub && labSub && repOk && topOk
  sizesOk && nodeOfOk && nodesOk

private theorem certSizesAndNodes_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (h : certSizesAndNodes c st crit = true) :
    st.labels.size = st.rep.size ∧ st.labelList.size = st.rep.size ∧
    st.out.size = st.rep.size ∧ st.inn.size = st.rep.size ∧
    st.loops.size = st.rep.size ∧ st.clashed.size = st.rep.size ∧ crit.size = st.rep.size ∧
    (∀ k v, st.nodeOf[k]? = some v → v < st.rep.size ∧ st.rep.getD v 0 = k) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size) ∧
    (∀ v, ActiveNode st crit v → st.rep.getD v 0 ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j, c.table.lookup .top = some j → j ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}) := by
  unfold certSizesAndNodes at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hno⟩, hnodes⟩
  have hllIff : ∀ v, ActiveNode st crit v →
      (∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}) ∧
      (∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size) ∧
      (st.rep.getD v 0 ∈ st.labels.getD v {}) ∧
      (∀ j, c.table.lookup .top = some j → j ∈ st.labels.getD v {}) := by
    intro v hv
    have hvn := allRange_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hvn
    rcases hvn with ⟨⟨⟨hllSub, hlabSub⟩, hrep⟩, htop⟩
    have hiff : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {} := fun j =>
      ⟨fun hj => Std.HashSet.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (array_all_sound hllSub j hj)).1,
       fun hj => hashSet_ofArray_mem _ (Std.HashSet.contains_iff_mem.mp (allHashSet_sound hlabSub j hj))⟩
    refine ⟨hiff, fun j hj => ?_, Std.HashSet.contains_iff_mem.mp hrep, fun j hlk => ?_⟩
    · exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp (array_all_sound hllSub j ((hiff j).mpr hj))).2
    · rw [hlk] at htop; exact Std.HashSet.contains_iff_mem.mp htop
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7,
    fun k v hget => by
      obtain ⟨hlt, heq⟩ := Bool.and_eq_true_iff.mp (allHashMap_sound hno k v hget)
      exact ⟨decide_eq_true_eq.mp hlt, beq_iff_eq.mp heq⟩,
    fun v hv => (hllIff v hv).2.1,
    fun v hv => (hllIff v hv).2.2.1,
    fun v hv => (hllIff v hv).2.2.2,
    fun v hv => (hllIff v hv).1⟩

/-- Helper: check `groupTargetEq` in O(|edges|) using a group → target map. -/
private def checkGroupTargets (edges : Array WitnessEdge) : Bool :=
  let gmap : Std.HashMap Nat Nat := edges.foldl (init := {}) fun m e => m.insert e.group e.target
  edges.all fun e => gmap[e.group]? == some e.target

private theorem checkGroupTargets_sound {edges : Array WitnessEdge}
    (h : checkGroupTargets edges = true) :
    ∀ e₁ ∈ edges.toList, ∀ e₂ ∈ edges.toList, e₁.group = e₂.group → e₁.target = e₂.target := by
  intro e₁ he₁ e₂ he₂ hgrp
  unfold checkGroupTargets at h
  have h1 := beq_iff_eq.mp (array_all_sound h e₁ he₁)
  have h2 := beq_iff_eq.mp (array_all_sound h e₂ he₂)
  rw [hgrp] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! #### Hashed membership indices for the sub-checkers -/

/-- All `(key, value)` pairs of a map of arrays, as a hash set (for fast membership checks). -/
def mapArrSet {β : Type} [BEq β] [Hashable β] (m : Std.HashMap Nat (Array β)) :
    Std.HashSet (Nat × β) :=
  m.fold (fun s a arr => arr.foldl (fun s b => s.insert (a, b)) s) {}

private theorem mapArrSet_inner {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (a : Nat) (bs : List β) (s : Std.HashSet (Nat × β)) (x : Nat × β)
    (h : (bs.foldl (fun s b => s.insert (a, b)) s).contains x = true) :
    s.contains x = true ∨ (x.1 = a ∧ x.2 ∈ bs) := by
  induction bs generalizing s with
  | nil => exact .inl h
  | cons b bs ih =>
    rcases ih _ h with h' | h'
    · rw [Std.HashSet.contains_insert] at h'
      rcases Bool.or_eq_true_iff.mp h' with he | hs
      · have := eq_of_beq he; subst this; exact .inr ⟨rfl, List.mem_cons_self⟩
      · exact .inl hs
    · exact .inr ⟨h'.1, List.mem_cons_of_mem _ h'.2⟩

private theorem mapArrSet_outer {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (L : List (Nat × Array β)) (s : Std.HashSet (Nat × β)) (x : Nat × β)
    (h : (L.foldl (fun s p => p.2.foldl (fun s b => s.insert (p.1, b)) s) s).contains x = true) :
    s.contains x = true ∨ ∃ p ∈ L, x.1 = p.1 ∧ x.2 ∈ p.2.toList := by
  induction L generalizing s with
  | nil => exact .inl h
  | cons p L ih =>
    rcases ih _ h with h' | h'
    · simp only [] at h'; rw [← Array.foldl_toList] at h'
      rcases mapArrSet_inner p.1 p.2.toList s x h' with h'' | h''
      · exact .inl h''
      · exact .inr ⟨p, List.mem_cons_self, h''⟩
    · obtain ⟨q, hq, h1, h2⟩ := h'
      exact .inr ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem mapArrSet_sound {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    {m : Std.HashMap Nat (Array β)} {a : Nat} {b : β}
    (h : (mapArrSet m).contains (a, b) = true) : b ∈ (m.getD a #[]).toList := by
  unfold mapArrSet at h
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  rcases mapArrSet_outer m.toList {} (a, b) h with h' | ⟨p, hp, h1, h2⟩
  · simp at h'
  · have hp' : (p.1, p.2) ∈ m.toList := hp
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp'
    simp only at h1; subst h1
    rw [Std.HashMap.getD_eq_getD_getElem?, hp']
    exact h2

/-- `(i, b)` pairs of the inner arrays of `A` larger than `thr`, as a hash set. -/
def arrArrSet {β : Type} [BEq β] [Hashable β] (A : Array (Array β)) (thr : Nat) :
    Std.HashSet (Nat × β) :=
  (List.range A.size).foldl (fun s i =>
    let a := A.getD i #[]
    if thr < a.size then a.foldl (fun s b => s.insert (i, b)) s else s) {}

/-- Membership of `x` in `A[i]`: linear for small arrays, hashed for large ones. -/
def arrHas {β : Type} [BEq β] [Hashable β] (big : Std.HashSet (Nat × β)) (A : Array (Array β))
    (i : Nat) (x : β) : Bool :=
  let a := A.getD i #[]
  if a.size ≤ 16 then a.contains x else big.contains (i, x)

private theorem arrArrSet_outer {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (A : Array (Array β)) (thr : Nat) (L : List Nat) (s : Std.HashSet (Nat × β)) (x : Nat × β)
    (h : (L.foldl (fun s i =>
      let a := A.getD i #[]
      if thr < a.size then a.foldl (fun s b => s.insert (i, b)) s else s) s).contains x = true) :
    s.contains x = true ∨ x.2 ∈ (A.getD x.1 #[]).toList := by
  induction L generalizing s with
  | nil => exact .inl h
  | cons i L ih =>
    rcases ih _ h with h' | h'
    · simp only [] at h'
      split at h'
      · rw [← Array.foldl_toList] at h'
        rcases mapArrSet_inner i (A.getD i #[]).toList s x h' with h'' | ⟨h1, h2⟩
        · exact .inl h''
        · exact .inr (h1 ▸ h2)
      · exact .inl h'
    · exact .inr h'

theorem arrHas_sound {β : Type} [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    {A : Array (Array β)} {thr i : Nat} {x : β}
    (h : arrHas (arrArrSet A thr) A i x = true) : x ∈ (A.getD i #[]).toList := by
  unfold arrHas at h
  simp only [] at h
  split at h
  · exact Array.mem_def.mp (Array.contains_iff_mem.mp h)
  · unfold arrArrSet at h
    rcases arrArrSet_outer A thr _ {} (i, x) h with h' | h'
    · simp at h'
    · exact h'

/-- Sub-checker 2: `outWf`, `groupTargetEq`, `activeOut`. -/
private def certEdges (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let innSet := arrArrSet st.inn 16
  allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let edges := st.out.getD v #[]
      checkGroupTargets edges &&
      edges.all fun e =>
        isActive st crit e.target &&
        decide (e.role < c.table.roles.size) &&
        decide (e.count ≥ 1) &&
        arrHas innSet st.inn e.target (e.role, v) &&
        (st.labels.getD e.target {}).contains e.filler

private theorem certEdges_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (h : certEdges c st crit = true) :
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      e.target < st.rep.size ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
      (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {}) ∧
    (∀ v, ActiveNode st crit v →
      ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
        e₁.group = e₂.group → e₁.target = e₂.target) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target) := by
  have hvOk : ∀ v, ActiveNode st crit v →
      checkGroupTargets (st.out.getD v #[]) = true ∧
      ∀ e ∈ (st.out.getD v #[]).toList,
        ActiveNode st crit e.target ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
        (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {} := by
    intro v hv
    have h1 := allRange_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun e he => ?_⟩
    have h2 := array_all_sound h1.2 e he
    simp only [Bool.and_eq_true] at h2
    exact ⟨isActive_iff.mp h2.1.1.1.1, decide_eq_true_eq.mp h2.1.1.1.2,
      decide_eq_true_eq.mp h2.1.1.2, arrHas_sound h2.1.2,
      Std.HashSet.contains_iff_mem.mp h2.2⟩
  exact ⟨fun v hv e he => by
      obtain ⟨ha, hr, hc, hi, hf⟩ := (hvOk v hv).2 e he
      exact ⟨ha.1, hr, hc, hi, hf⟩,
    fun v hv => checkGroupTargets_sound (hvOk v hv).1,
    fun v hv e he => ((hvOk v hv).2 e he).1⟩

/-- Helper: active node has a positive nominal (O(|labelList[v]|) given `labelListIff`). -/
private def hasPosNomArr (c : CoreTBox p) (st : State) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).any fun j =>
    decide (j < c.table.concepts.size) &&
    match c.concept j with
    | .nom _ true => true
    | _ => false

private theorem hasPosNomArr_iff (c : CoreTBox p) {st : State} {v : Nat}
    (hll : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {}) :
    hasPosNomArr c st v = true ↔ hasPosNom c st v := by
  unfold hasPosNomArr hasPosNom
  constructor
  · intro h
    obtain ⟨i, hi, hcond⟩ := Array.any_eq_true.mp h
    obtain ⟨hlt, hnom⟩ := Bool.and_eq_true_iff.mp hcond
    have hjMem : (st.labelList.getD v #[])[i] ∈ (st.labelList.getD v #[]).toList :=
      array_mem_toList_iff.mpr ⟨i, hi, rfl⟩
    refine ⟨_, (hll _).mp hjMem, decide_eq_true_eq.mp hlt, ?_⟩
    cases hcj : c.concept (st.labelList.getD v #[])[i] with
    | nom a pos =>
      cases pos with
      | true => exact ⟨a, rfl⟩
      | false => rw [hcj] at hnom; dsimp only at hnom; cases hnom
    | _ => rw [hcj] at hnom; dsimp only at hnom; cases hnom
  · rintro ⟨j, hj, hjlt, a, hcj⟩
    have hjLL : j ∈ (st.labelList.getD v #[]).toList := (hll j).mpr hj
    obtain ⟨i, hi, rfl⟩ := array_mem_toList_iff.mp hjLL
    apply Array.any_eq_true.mpr
    refine ⟨i, hi, ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hjlt, by rw [hcj]⟩

/-- Sub-checker 3: loops and role characteristics. -/
private def certLoopsAndChars (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  let hasNonSimple : Bool :=
    p.chars.irreflexive.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.asymmetric.any (fun r => (t.lookupRole (r, false)).any affSet.contains) ||
    p.chars.disjoint.any (fun rs =>
      (t.lookupRole rs.1).any affSet.contains || (t.lookupRole rs.2).any affSet.contains) ||
    selfCharAffected c affSet.contains
  let selfRoleIds : Array Nat := Id.run do
    let mut out : Array Nat := #[]
    for k in [0:t.concepts.size] do
      if let .self r _ := c.concept k then
        if let some ρ := t.lookupRole r then out := out.push ρ
    return out
  let selfIdsComplete : Bool := allRange t.concepts.size fun k =>
    match c.concept k with
    | .self r _ => match t.lookupRole r with | some ρ => selfRoleIds.contains ρ | none => true
    | _ => true
  let hasCharPair : Bool := !p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty
  let nomEdgesByPair : Std.HashMap (Nat × Nat) (Array Nat) :=
    if !hasCharPair then {}
    else Id.run do
      let mut m : Std.HashMap (Nat × Nat) (Array Nat) := {}
      for v in [0:st.rep.size] do
        if !isActive st crit v || !hasPosNomArr c st v then continue
        let cv := canonNom c st crit v
        for e in st.out.getD v #[] do
          if hasPosNomArr c st e.target then
            let cw := canonNom c st crit e.target
            m := m.alter (cv, cw) fun old => some ((old.getD #[]).push e.role)
      return m
  let nomPairComplete : Bool :=
    if !hasCharPair then true
    else allRange st.rep.size fun v =>
      if !isActive st crit v || !hasPosNomArr c st v then true
      else
        let cv := canonNom c st crit v
        (st.out.getD v #[]).all fun e =>
          if !hasPosNomArr c st e.target then true
          else
            let cw := canonNom c st crit e.target
            (nomEdgesByPair.getD (cv, cw) #[]).contains e.role
  selfIdsComplete && nomPairComplete &&
  allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let loops := st.loops.getD v {}
      let edges := st.out.getD v #[]
      let vHasNom := hasPosNomArr c st v
      let loopsOk :=
        allHashSet loops (fun ρ =>
          decide (ρ < t.roles.size) &&
          (ix.superRoles.getD ρ #[]).all loops.contains &&
          loops.contains (ix.inverse.getD ρ ρ)) &&
        p.chars.reflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => loops.contains ρ | none => true) &&
        p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with | some ρ => !loops.contains ρ | none => true) &&
        p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with | some ρ => !loops.contains ρ | none => true) &&
        p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b => !(loops.contains a && loops.contains b)
          | _, _ => true)
      let edgesCharOk := edges.all fun e =>
        let sup := ix.superRoles.getD e.role #[]
        let asymOk := p.chars.asymmetric.all fun r =>
          match t.lookupRole (r, false) with
          | some ρ => !(sup.contains ρ && sup.contains (ix.inverse.getD ρ ρ))
          | none => true
        let disjOk := p.chars.disjoint.all fun rs =>
          match t.lookupRole rs.1, t.lookupRole rs.2 with
          | some a, some b =>
            !(sup.contains a && sup.contains b) &&
            !(sup.contains (ix.inverse.getD a a) && sup.contains (ix.inverse.getD b b))
          | _, _ => true
        let nomSelfOk :=
          if !vHasNom || !hasPosNomArr c st e.target ||
             canonNom c st crit v != canonNom c st crit e.target then true
          else
            p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
              | some ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)
              | none => true) &&
            p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
              | some a, some b =>
                !sup.contains a && !sup.contains b &&
                !sup.contains (ix.inverse.getD a a) && !sup.contains (ix.inverse.getD b b)
              | _, _ => true) &&
            p.chars.irreflexive.all (fun r => match t.lookupRole (r, false) with
              | some ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ)
              | none => true) &&
            selfRoleIds.all (fun ρ => !sup.contains ρ && !sup.contains (ix.inverse.getD ρ ρ))
        let nomPairOk :=
          if !hasCharPair || !hasPosNomArr c st e.target then true
          else
            let ce := canonNom c st crit e.target
            let sameSrcOk := edges.all fun e₂ =>
              if !hasPosNomArr c st e₂.target || canonNom c st crit e₂.target != ce then true
              else
                let s2 := ix.superRoles.getD e₂.role #[]
                p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                  | some ρ => !(sup.contains ρ && s2.contains (ix.inverse.getD ρ ρ))
                  | none => true) &&
                p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                  | some a, some b =>
                    !(sup.contains a && s2.contains b) &&
                    !(sup.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))
                  | _, _ => true)
            let innBackOk := (st.inn.getD v #[]).all fun (rIn, u) =>
              if !isActive st crit u || !hasPosNomArr c st u || canonNom c st crit u != ce then true
              else
                let sIn := ix.superRoles.getD rIn #[]
                p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                  | some ρ =>
                    !(sIn.contains ρ && sup.contains ρ) &&
                    !(sIn.contains (ix.inverse.getD ρ ρ) && sup.contains (ix.inverse.getD ρ ρ))
                  | none => true) &&
                p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                  | some a, some b =>
                    !(sIn.contains a && sup.contains (ix.inverse.getD b b)) &&
                    !(sIn.contains (ix.inverse.getD a a) && sup.contains b) &&
                    !(sIn.contains b && sup.contains (ix.inverse.getD a a)) &&
                    !(sIn.contains (ix.inverse.getD b b) && sup.contains a)
                  | _, _ => true)
            let oppNomOk :=
              if !vHasNom then true
              else
                let cv := canonNom c st crit v
                (nomEdgesByPair.getD (ce, cv) #[]).all fun r₂ =>
                  let s2 := ix.superRoles.getD r₂ #[]
                  p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                    | some ρ =>
                      !(sup.contains ρ && s2.contains ρ) &&
                      !(sup.contains (ix.inverse.getD ρ ρ) && s2.contains (ix.inverse.getD ρ ρ))
                    | none => true) &&
                  p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                    | some a, some b =>
                      !(sup.contains a && s2.contains (ix.inverse.getD b b)) &&
                      !(sup.contains (ix.inverse.getD a a) && s2.contains b)
                    | _, _ => true)
            sameSrcOk && innBackOk && oppNomOk
        asymOk && disjOk && nomSelfOk && nomPairOk
      let groupCharOk :=
        if !hasCharPair then true
        else
          let byGrp : Std.HashMap Nat (Array Nat) := Id.run do
            let mut m : Std.HashMap Nat (Array Nat) := {}
            for idx in [0:edges.size] do
              m := mapPush m edges[idx]!.group idx
            return m
          let byGrpOk := allRange edges.size fun idx =>
            if h : idx < edges.size then (byGrp.getD edges[idx].group #[]).contains idx else true
          byGrpOk && allHashMap byGrp fun _ grp =>
            grp.all fun i₁ => grp.all fun i₂ =>
              if i₁ == i₂ then true
              else
                match edges[i₁]?, edges[i₂]? with
                | some e₁, some e₂ =>
                  let s1 := ix.superRoles.getD e₁.role #[]
                  let s2 := ix.superRoles.getD e₂.role #[]
                  p.chars.asymmetric.all (fun r => match t.lookupRole (r, false) with
                    | some ρ => !(s1.contains ρ && s2.contains (ix.inverse.getD ρ ρ))
                    | none => true) &&
                  p.chars.disjoint.all (fun rs => match t.lookupRole rs.1, t.lookupRole rs.2 with
                    | some a, some b =>
                      !(s1.contains a && s2.contains b) &&
                      !(s1.contains (ix.inverse.getD a a) && s2.contains (ix.inverse.getD b b))
                    | _, _ => true)
                | _, _ => false
      let nonSimpleOk :=
        if !hasNonSimple then true
        else edges.isEmpty && (st.inn.getD v #[]).isEmpty && loops.isEmpty
      loopsOk && edgesCharOk && groupCharOk && nonSimpleOk

private theorem certLoopsAndChars_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (houtWf : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      e.target < st.rep.size ∧ e.role < c.table.roles.size ∧ e.count ≥ 1 ∧
      (e.role, v) ∈ (st.inn.getD e.target #[]).toList ∧ e.filler ∈ st.labels.getD e.target {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLoopsAndChars c c.index st crit affSet = true) :
    (∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {}, ρ < c.table.roles.size) ∧
    (∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {},
      ∀ s ∈ (c.index.superRoles.getD ρ #[]).toList, s ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ ρ ∈ st.loops.getD v {},
      c.index.inverse.getD ρ ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.reflexive, ∀ ρ,
      c.table.lookupRole (r, false) = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.irreflexive, ∀ ρ,
      c.table.lookupRole (r, false) = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ r ∈ p.chars.asymmetric, ∀ ρ,
      c.table.lookupRole (r, false) = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ rs ∈ p.chars.disjoint, ∀ a b,
      c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
      ¬ (a ∈ st.loops.getD v {} ∧ b ∈ st.loops.getD v {})) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      ∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
      ¬ (ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
         c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      ∀ rs ∈ p.chars.disjoint, ∀ a b,
      c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
      ¬ (a ∈ (c.index.superRoles.getD e.role #[]).toList ∧
         b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
      ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e.role #[]).toList ∧
         c.index.inverse.getD b b ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
    (∀ v, ActiveNode st crit v →
      ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
        e₁.group = e₂.group → e₁ ≠ e₂ →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList))) ∧
    ((∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
        hasPosNom c st v → hasPosNom c st e.target →
        canonNom c st crit v = canonNom c st crit e.target →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          a ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          b ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD a a ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD b b ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
        (∀ r ∈ p.chars.irreflexive, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList) ∧
        (∀ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos) →
          ∀ ρ, c.table.lookupRole r = some ρ →
          ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
          c.index.inverse.getD ρ ρ ∉ (c.index.superRoles.getD e.role #[]).toList)) ∧
      (∀ v, ActiveNode st crit v →
        ∀ e₁ ∈ (st.out.getD v #[]).toList, ∀ e₂ ∈ (st.out.getD v #[]).toList,
        hasPosNom c st e₁.target → hasPosNom c st e₂.target →
        canonNom c st crit e₁.target = canonNom c st crit e₂.target →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList))) ∧
      (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
        hasPosNom c st e.target →
        ∀ u, ActiveNode st crit u → hasPosNom c st u →
        canonNom c st crit u = canonNom c st crit e.target →
        ∀ e_in ∈ (st.out.getD u #[]).toList, e_in.target = v →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             ρ ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (b ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             c.index.inverse.getD a a ∈ (c.index.superRoles.getD e.role #[]).toList) ∧
          ¬ (c.index.inverse.getD b b ∈ (c.index.superRoles.getD e_in.role #[]).toList ∧
             a ∈ (c.index.superRoles.getD e.role #[]).toList))) ∧
      (∀ v₁, ActiveNode st crit v₁ → hasPosNom c st v₁ →
        ∀ e₁ ∈ (st.out.getD v₁ #[]).toList, hasPosNom c st e₁.target →
        ∀ v₂, ActiveNode st crit v₂ → hasPosNom c st v₂ →
        ∀ e₂ ∈ (st.out.getD v₂ #[]).toList, hasPosNom c st e₂.target →
        canonNom c st crit v₁ = canonNom c st crit e₂.target →
        canonNom c st crit e₁.target = canonNom c st crit v₂ →
        (∀ r ∈ p.chars.asymmetric, ∀ ρ, c.table.lookupRole (r, false) = some ρ →
          ¬ (ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e₂.role #[]).toList)) ∧
        (∀ rs ∈ p.chars.disjoint, ∀ a b,
          c.table.lookupRole rs.1 = some a → c.table.lookupRole rs.2 = some b →
          ¬ (a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             c.index.inverse.getD b b ∈ (c.index.superRoles.getD e₂.role #[]).toList) ∧
          ¬ (c.index.inverse.getD a a ∈ (c.index.superRoles.getD e₁.role #[]).toList ∧
             b ∈ (c.index.superRoles.getD e₂.role #[]).toList)))) ∧
    (∀ v, ActiveNode st crit v →
      ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
       (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
       (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
       (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
       (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
      st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) := by
  unfold certLoopsAndChars at h
  dsimp only at h
  obtain ⟨h1, hnodes⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hselfComp, hnomPairComp⟩ := Bool.and_eq_true_iff.mp h1
  have hmemNot : ∀ {arr : Array Nat} {x : Nat}, (!arr.contains x) = true → x ∉ arr.toList := by
    intro arr x hnot hmem
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hmem)
    rw [hc] at hnot; cases hnot
  have hpairNot : ∀ {arr1 arr2 : Array Nat} {x y : Nat},
      (!(arr1.contains x && arr2.contains y)) = true → ¬ (x ∈ arr1.toList ∧ y ∈ arr2.toList) := by
    intro arr1 arr2 x y hnot ⟨hx, hy⟩
    have hc1 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hx)
    have hc2 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hy)
    rw [hc1, hc2] at hnot; cases hnot
  have hnsTrue : ((∃ r ∈ p.chars.irreflexive, AffectedRole p (r, false)) ∨
      (∃ r ∈ p.chars.asymmetric, AffectedRole p (r, false)) ∨
      (∃ rs ∈ p.chars.disjoint, AffectedRole p rs.1 ∨ AffectedRole p rs.2) ∨
      (∃ r pos, (∃ k, k < c.table.concepts.size ∧ c.concept k = .self r pos ∧
       (pos = false ∨ ∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k)) ∧ AffectedRole p r)) →
      (p.chars.irreflexive.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) ||
       p.chars.asymmetric.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) ||
       p.chars.disjoint.any (fun rs =>
         (c.table.lookupRole rs.1).any affSet.contains || (c.table.lookupRole rs.2).any affSet.contains) ||
       selfCharAffected c affSet.contains) = true := by
    have hlookAff : ∀ {r : Sabrina.ALC.OrientedRole} {ρ : Nat},
        c.table.lookupRole r = some ρ → AffectedRole p r → affSet.contains ρ = true := by
      intro r ρ hlk ha
      have hspec := Table.lookupRole_spec hlk
      have hlt : ρ < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role ρ = r := c.role_eq_of_getElem? hspec
      exact Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hlt (heq.symm ▸ ha))
    rintro (⟨r, hr, ha⟩ | ⟨r, hr, ha⟩ | ⟨rs, hrs, ha | ha⟩ | ⟨r, pos, ⟨k, hklt, hck, hpos⟩, ha⟩)
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.1 r hr).2
      have h1 : p.chars.irreflexive.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨r, hr, by rw [hlk]; exact hlookAff hlk ha⟩
      simp [h1]
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.2.1 r hr).2
      have h1 : p.chars.asymmetric.any (fun r => (c.table.lookupRole (r, false)).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨r, hr, by rw [hlk]; exact hlookAff hlk ha⟩
      simp [h1]
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.2.2 rs hrs).2.2.1
      have h1 : p.chars.disjoint.any (fun rs =>
          (c.table.lookupRole rs.1).any affSet.contains || (c.table.lookupRole rs.2).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨rs, hrs, by rw [hlk]; simp [hlookAff hlk ha]⟩
      simp [h1]
    · obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp (hcore.charsCore.2.2.2 rs hrs).2.2.2
      have h1 : p.chars.disjoint.any (fun rs =>
          (c.table.lookupRole rs.1).any affSet.contains || (c.table.lookupRole rs.2).any affSet.contains) = true :=
        List.any_eq_true.mpr ⟨rs, hrs, by rw [hlk]; simp [hlookAff hlk ha]⟩
      simp [h1]
    · have hcc := hcore.conceptsCore k hklt
      rw [hck] at hcc
      obtain ⟨ρ, hlk⟩ := Option.isSome_iff_exists.mp hcc.2
      simp [selfCharAffected_of hklt hck hpos hlk (hlookAff hlk ha)]
  have hvAll : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := allRange_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv ρ hρ
    have h1 := allHashSet_sound (hvAll v hv).1.1.1.1.1.1.1 ρ hρ
    simp only [Bool.and_eq_true] at h1
    exact decide_eq_true_eq.mp h1.1.1
  · intro v hv ρ hρ s hs
    have h1 := allHashSet_sound (hvAll v hv).1.1.1.1.1.1.1 ρ hρ
    simp only [Bool.and_eq_true] at h1
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.2 s hs)
  · intro v hv ρ hρ
    have h1 := allHashSet_sound (hvAll v hv).1.1.1.1.1.1.1 ρ hρ
    simp only [Bool.and_eq_true] at h1
    exact Std.HashSet.contains_iff_mem.mp h1.2
  · intro v hv r hr ρ hlk
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.1.1.1.2 r hr
    rw [hlk] at h1; dsimp only at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro v hv r hr ρ hlk hmem
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.1.1.2 r hr
    rw [hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
  · intro v hv r hr ρ hlk hmem
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.1.2 r hr
    rw [hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; cases h1
  · intro v hv rs hrs a b hlka hlkb ⟨ha, hb⟩
    have h1 := List.all_eq_true.mp (hvAll v hv).1.1.1.2 rs hrs
    rw [hlka, hlkb] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr ha, Std.HashSet.contains_iff_mem.mpr hb] at h1
    cases h1
  · intro v hv e he r hr ρ hlk
    have h1 := array_all_sound (hvAll v hv).1.1.2 e he
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1.1.1 r hr
    rw [hlk] at h2; dsimp only at h2
    exact hpairNot h2
  · intro v hv e he rs hrs a b hlka hlkb
    have h1 := array_all_sound (hvAll v hv).1.1.2 e he
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1.1.2 rs hrs
    rw [hlka, hlkb] at h2; dsimp only at h2
    obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
    exact ⟨hpairNot h2a, hpairNot h2b⟩
  · intro v hv e₁ he₁ e₂ he₂ hgrp hne
    have hgc := (hvAll v hv).1.2
    by_cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) = true
    · simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hgc
      obtain ⟨hbyOk, hallMap⟩ := hgc
      obtain ⟨i₁, hi₁, rfl⟩ := array_mem_toList_iff.mp he₁
      obtain ⟨i₂, hi₂, rfl⟩ := array_mem_toList_iff.mp he₂
      have hiNe : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have h1in := allRange_sound hbyOk i₁ hi₁
      simp only [hi₁, ↓reduceDIte] at h1in
      have h2in := allRange_sound hbyOk i₂ hi₂
      simp only [hi₂, ↓reduceDIte] at h2in
      have h1m := mem_of_contains_array h1in
      have h2m := mem_of_contains_array (hgrp ▸ h2in)
      let byGrp : Std.HashMap Nat (Array Nat) := Id.run do
        let mut m : Std.HashMap Nat (Array Nat) := {}
        for idx in [0:(st.out.getD v #[]).size] do
          m := mapPush m (st.out.getD v #[])[idx]!.group idx
        return m
      change i₁ ∈ (byGrp.getD (st.out.getD v #[])[i₁].group #[]).toList at h1m
      change i₂ ∈ (byGrp.getD (st.out.getD v #[])[i₁].group #[]).toList at h2m
      cases hget : byGrp[(st.out.getD v #[])[i₁].group]? with
      | none =>
        rw [Std.HashMap.getD_eq_getD_getElem?, hget] at h1m
        simp at h1m
      | some grp =>
        simp only [Std.HashMap.getD_eq_getD_getElem?, hget, Option.getD_some] at h1m h2m
        have hpair := array_all_sound (array_all_sound (allHashMap_sound hallMap _ grp hget) i₁ h1m) i₂ h2m
        have hneB : (i₁ == i₂) = false := beq_false_of_ne hiNe
        simp only [hneB, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hi₁,
          Array.getElem?_eq_getElem hi₂, Bool.and_eq_true] at hpair
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hpair.1 r hr; rw [hlk] at h3; dsimp only at h3; exact hpairNot h3
        · have h3 := List.all_eq_true.mp hpair.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
    · have hemp : p.chars.asymmetric = [] ∧ p.chars.disjoint = [] := by
        have hcp' : p.chars.asymmetric.isEmpty = true ∧ p.chars.disjoint.isEmpty = true := by
          cases ha : p.chars.asymmetric.isEmpty <;> cases hd : p.chars.disjoint.isEmpty
          · rw [ha, hd] at hcp; exact absurd rfl hcp
          · rw [ha, hd] at hcp; exact absurd rfl hcp
          · rw [ha, hd] at hcp; exact absurd rfl hcp
          · exact ⟨rfl, rfl⟩
        exact ⟨List.isEmpty_iff.mp hcp'.1, List.isEmpty_iff.mp hcp'.2⟩
      exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
             fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
  · have hcpEmpty : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) = false →
        p.chars.asymmetric = [] ∧ p.chars.disjoint = [] := by
      intro hcp
      have hcp' : p.chars.asymmetric.isEmpty = true ∧ p.chars.disjoint.isEmpty = true := by
        cases ha : p.chars.asymmetric.isEmpty <;> cases hd : p.chars.disjoint.isEmpty
        · rw [ha, hd] at hcp; cases hcp
        · rw [ha, hd] at hcp; cases hcp
        · rw [ha, hd] at hcp; cases hcp
        · exact ⟨rfl, rfl⟩
      exact ⟨List.isEmpty_iff.mp hcp'.1, List.isEmpty_iff.mp hcp'.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv e he hnomV hnomT hcanEq
      have h1 := array_all_sound (hvAll v hv).1.1.2 e he
      simp only [Bool.and_eq_true] at h1
      have hnomVB : hasPosNomArr c st v = true := (hasPosNomArr_iff c (hll v hv)).mpr hnomV
      have hnomTB : hasPosNomArr c st e.target = true :=
        (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnomT
      have hcanB : (canonNom c st crit v != canonNom c st crit e.target) = false := by
        simp [hcanEq]
      have h2 := h1.1.2
      simp only [hnomVB, hnomTB, hcanB, Bool.not_true, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte, Bool.and_eq_true] at h2
      rcases h2 with ⟨⟨⟨hasym, hdisj⟩, hirref⟩, hself⟩
      refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_, fun r hr ρ hlk => ?_,
        fun r pos ⟨k, hklt, hck⟩ ρ hlk => ?_⟩
      · have h3 := List.all_eq_true.mp hasym r hr; rw [hlk] at h3; dsimp only at h3
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        exact ⟨hmemNot ha, hmemNot hb⟩
      · have h3 := List.all_eq_true.mp hdisj rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
        simp only [Bool.and_eq_true] at h3
        exact ⟨hmemNot h3.1.1.1, hmemNot h3.1.1.2, hmemNot h3.1.2, hmemNot h3.2⟩
      · have h3 := List.all_eq_true.mp hirref r hr; rw [hlk] at h3; dsimp only at h3
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        exact ⟨hmemNot ha, hmemNot hb⟩
      · have hsc := allRange_sound hselfComp k hklt
        rw [hck] at hsc; dsimp only at hsc
        rw [hlk] at hsc; dsimp only at hsc
        have h3 := array_all_sound hself ρ (mem_of_contains_array hsc)
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h3
        exact ⟨hmemNot ha, hmemNot hb⟩
    · intro v hv e₁ he₁ e₂ he₂ hnom₁ hnom₂ hcanEq
      cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) with
      | false =>
        have hemp := hcpEmpty hcp
        exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
               fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
      | true =>
        have h1 := array_all_sound (hvAll v hv).1.1.2 e₁ he₁
        simp only [Bool.and_eq_true] at h1
        have hnom1B : hasPosNomArr c st e₁.target = true :=
          (hasPosNomArr_iff c (hll e₁.target (hactOut v hv e₁ he₁))).mpr hnom₁
        have hnom2B : hasPosNomArr c st e₂.target = true :=
          (hasPosNomArr_iff c (hll e₂.target (hactOut v hv e₂ he₂))).mpr hnom₂
        have hnp := h1.2
        simp only [hcp, hnom1B, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hnp
        have hsame := array_all_sound hnp.1.1 e₂ he₂
        have hcanB : (canonNom c st crit e₂.target != canonNom c st crit e₁.target) = false := by
          simp [hcanEq]
        simp only [hnom2B, hcanB, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hsame
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hsame.1 r hr; rw [hlk] at h3; dsimp only at h3
          exact hpairNot h3
        · have h3 := List.all_eq_true.mp hsame.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
    · intro v hv e he hnomE u hu hnomU hcanEq e_in he_in htgt
      cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) with
      | false =>
        have hemp := hcpEmpty hcp
        exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
               fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
      | true =>
        have h1 := array_all_sound (hvAll v hv).1.1.2 e he
        simp only [Bool.and_eq_true] at h1
        have hnomEB : hasPosNomArr c st e.target = true :=
          (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnomE
        have hnomUB : hasPosNomArr c st u = true := (hasPosNomArr_iff c (hll u hu)).mpr hnomU
        have hactU : isActive st crit u = true := isActive_iff.mpr hu
        have hnp := h1.2
        simp only [hcp, hnomEB, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hnp
        have hinMem : (e_in.role, u) ∈ (st.inn.getD v #[]).toList := by
          have := (houtWf u hu e_in he_in).2.2.2.1
          rwa [htgt] at this
        have hinn := array_all_sound hnp.1.2 (e_in.role, u) hinMem
        have hcanB : (canonNom c st crit u != canonNom c st crit e.target) = false := by
          simp [hcanEq]
        simp only [hactU, hnomUB, hcanB, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hinn
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hinn.1 r hr; rw [hlk] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
        · have h3 := List.all_eq_true.mp hinn.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          simp only [Bool.and_eq_true] at h3
          exact ⟨hpairNot h3.1.1.1, hpairNot h3.1.1.2, hpairNot h3.1.2, hpairNot h3.2⟩
    · intro v₁ hv₁ hnomV₁ e₁ he₁ hnomT₁ v₂ hv₂ hnomV₂ e₂ he₂ hnomT₂ hcan1 hcan2
      cases hcp : (!p.chars.asymmetric.isEmpty || !p.chars.disjoint.isEmpty) with
      | false =>
        have hemp := hcpEmpty hcp
        exact ⟨fun r hr => by rw [hemp.1] at hr; simp at hr,
               fun rs hrs => by rw [hemp.2] at hrs; simp at hrs⟩
      | true =>
        have h1 := array_all_sound (hvAll v₁ hv₁).1.1.2 e₁ he₁
        simp only [Bool.and_eq_true] at h1
        have hnomV1B : hasPosNomArr c st v₁ = true := (hasPosNomArr_iff c (hll v₁ hv₁)).mpr hnomV₁
        have hnomT1B : hasPosNomArr c st e₁.target = true :=
          (hasPosNomArr_iff c (hll e₁.target (hactOut v₁ hv₁ e₁ he₁))).mpr hnomT₁
        have hnomV2B : hasPosNomArr c st v₂ = true := (hasPosNomArr_iff c (hll v₂ hv₂)).mpr hnomV₂
        have hnomT2B : hasPosNomArr c st e₂.target = true :=
          (hasPosNomArr_iff c (hll e₂.target (hactOut v₂ hv₂ e₂ he₂))).mpr hnomT₂
        have hnp := h1.2
        simp only [hcp, hnomT1B, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hnp
        have hopp := hnp.2
        simp only [hnomV1B, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopp
        simp only [hcp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnomPairComp
        have hpc2 := allRange_sound hnomPairComp v₂ hv₂.1
        have hactV2 : isActive st crit v₂ = true := isActive_iff.mpr hv₂
        simp only [hactV2, hnomV2B, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hpc2
        have he2in := array_all_sound hpc2 e₂ he₂
        simp only [hnomT2B, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he2in
        rw [← hcan2, ← hcan1] at he2in
        have hpair := array_all_sound hopp e₂.role (mem_of_contains_array he2in)
        simp only [Bool.and_eq_true] at hpair
        refine ⟨fun r hr ρ hlk => ?_, fun rs hrs a b hlka hlkb => ?_⟩
        · have h3 := List.all_eq_true.mp hpair.1 r hr; rw [hlk] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
        · have h3 := List.all_eq_true.mp hpair.2 rs hrs; rw [hlka, hlkb] at h3; dsimp only at h3
          obtain ⟨h3a, h3b⟩ := Bool.and_eq_true_iff.mp h3
          exact ⟨hpairNot h3a, hpairNot h3b⟩
  · intro v hv hns
    have hnsB := hnsTrue hns
    have hnsOk := (hvAll v hv).2
    simp only [hnsB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hnsOk
    exact ⟨Array.isEmpty_iff.mp hnsOk.1.1, Array.isEmpty_iff.mp hnsOk.1.2,
      not_mem_of_hashSet_isEmpty hnsOk.2⟩

/-- Helper: check a predicate over all `GraphStep`s from node `w`, ensuring role ids are in bounds. -/
private def allGraphSteps (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (w : Nat)
    (f : Bool → Nat → Nat → Bool) : Bool :=
  let rsz := c.table.roles.size
  (st.out.getD w #[]).all (fun e => decide (e.role < rsz) && f true e.role e.target) &&
  (st.inn.getD w #[]).all (fun p => decide (p.1 < rsz) && f false (ix.inverse.getD p.1 p.1) p.2) &&
  allHashSet (st.loops.getD w {}) (fun ρ => decide (ρ < rsz) && f false ρ w)

private theorem allGraphSteps_sound (c : CoreTBox p) {st : State} {w : Nat}
    {f : Bool → Nat → Nat → Bool}
    (h : allGraphSteps c c.index st w f = true)
    {fwd : Bool} {ρ u : Nat} (hstep : GraphStep c st w fwd ρ u) :
    ρ < c.table.roles.size ∧ f fwd ρ u = true := by
  unfold allGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hout, hinn⟩, hloop⟩
  rcases hstep with ⟨rfl, e, he, rfl, rfl⟩ | ⟨rfl, ρ_in, hin, rfl⟩ | ⟨rfl, rfl, hlo⟩
  · have h1 := Bool.and_eq_true_iff.mp (array_all_sound hout e he)
    exact ⟨decide_eq_true_eq.mp h1.1, h1.2⟩
  · have h1 := Bool.and_eq_true_iff.mp (array_all_sound hinn (ρ_in, u) hin)
    exact ⟨(c.index_inverse_sound (decide_eq_true_eq.mp h1.1)).1, h1.2⟩
  · have h1 := Bool.and_eq_true_iff.mp (allHashSet_sound hloop ρ hlo)
    exact ⟨decide_eq_true_eq.mp h1.1, h1.2⟩

/-- Precomputed nominal-collapse table for active nodes: `canonArr[v] = canonNom v` and
    `members[r]` lists every active `v` with `canonNom v = r`. -/
private structure NomCanonTable where
  canonArr : Array Nat
  members : Array (Array Nat)

private def buildNomCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool) : NomCanonTable := Id.run do
  let n := st.rep.size
  let mut cArr : Array Nat := Array.range n
  let mut members : Array (Array Nat) := Array.replicate n #[]
  for v in [0:n] do
    if !isActive st crit v then continue
    let r := canonNom c st crit v
    cArr := cArr.set! v r
    members := members.modify r (·.push v)
  return { canonArr := cArr, members }

private def checkNomCanonTable (c : CoreTBox p) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) : Bool :=
  allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let r := canonNom c st crit v
      tbl.canonArr.getD v v == r &&
      (tbl.members.getD r #[]).contains v

private theorem checkNomCanonTable_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} (h : checkNomCanonTable c st crit tbl = true) :
    (∀ v, ActiveNode st crit v → tbl.canonArr.getD v v = canonNom c st crit v) ∧
    (∀ v, ActiveNode st crit v → v ∈ (tbl.members.getD (canonNom c st crit v) #[]).toList) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := allRange_sound h v hv.1
    rw [isActive_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at h1
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
  · have h1 := allRange_sound h v hv.1
    rw [isActive_iff.mpr hv, Bool.not_true, ite_eq_right (by decide)] at h1
    exact mem_of_contains_array (Bool.and_eq_true_iff.mp h1).2

/-- Helper: check a predicate over all `CanonGraphStep`s from canonical node `u`. -/
private def allCanonGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u {}) (fun a => f a u) &&
  (st.out.getD u #[]).all (fun e => !isActive st crit e.target || f e.role (tbl.canonArr.getD e.target e.target)) &&
  (tbl.members.getD u #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f (ix.inverse.getD p.1 p.1) p.2))

private theorem allCanonGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonGraphSteps c.index st crit tbl u f = true)
    {a u' : Nat} (hstep : CanonGraphStep c st crit u a u') :
    f a u' = true := by
  obtain ⟨hcan, hmem⟩ := checkNomCanonTable_sound c htbl
  unfold allCanonGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hout⟩, hinn⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨e, he, htAct, rfl, rfl⟩ | ⟨w, ρ_in, hwAct, hwCan, hin, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have h1 := array_all_sound hout e he
    rw [isActive_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1
  · have hwMem : w ∈ (tbl.members.getD u #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (ρ_in, u') hin

/-- Helper: check a predicate over all `CanonRevGraphStep`s from canonical node `u'`. -/
private def allCanonRevGraphSteps (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (tbl : NomCanonTable) (u' : Nat) (f : Nat → Nat → Bool) : Bool :=
  allHashSet (st.loops.getD u' {}) (fun a => f a u') &&
  (tbl.members.getD u' #[]).all (fun w =>
    (st.inn.getD w #[]).all (fun p => f p.1 p.2)) &&
  (st.out.getD u' #[]).all (fun e =>
    !isActive st crit e.target || f (ix.inverse.getD e.role e.role) (tbl.canonArr.getD e.target e.target))

private theorem allCanonRevGraphSteps_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {tbl : NomCanonTable} {u' : Nat} {f : Nat → Nat → Bool}
    (htbl : checkNomCanonTable c st crit tbl = true)
    (h : allCanonRevGraphSteps c.index st crit tbl u' f = true)
    {a u : Nat} (hstep : CanonRevGraphStep c st crit u' a u) :
    f a u = true := by
  obtain ⟨hcan, hmem⟩ := checkNomCanonTable_sound c htbl
  unfold allCanonRevGraphSteps at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hloop, hinn⟩, hout⟩
  rcases hstep with ⟨rfl, hlo⟩ | ⟨w, hwAct, hwCan, hin⟩ | ⟨e, he, htAct, rfl, rfl⟩
  · exact allHashSet_sound hloop a hlo
  · have hwMem : w ∈ (tbl.members.getD u' #[]).toList := hwCan ▸ hmem w hwAct
    exact array_all_sound (array_all_sound hinn w hwMem) (a, u) hin
  · have h1 := array_all_sound hout e he
    rw [isActive_iff.mpr htAct, Bool.not_true, Bool.false_or, hcan e.target htAct] at h1
    exact h1

private theorem mem_getD_hashMap_hashSet {α β : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] [BEq β] [Hashable β]
    {m : Std.HashMap α (Std.HashSet β)} {k : α} {x : β}
    (h : x ∈ m.getD k {}) : ∃ s, m[k]? = some s ∧ x ∈ s := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  cases hk : m[k]? with
  | none =>
    rw [hk] at h
    exact absurd h (by simp)
  | some s =>
    rw [hk] at h
    exact ⟨s, rfl, h⟩

/-- Untrusted multi-source forward BFS computing reachable canonical `(u, q)` pairs per active
    chain-affected universal `(ρ', g)` over nominal-collapsed graph steps. -/
private def buildChainAllVis (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto : RoleAuto) (nomTbl : NomCanonTable) :
    Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := Id.run do
  let t := c.table
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut rootsByPair : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for v in [0:n] do
    if !isActive st crit v then continue
    if !hasPosNomArr c st v &&
        (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty then
      continue
    let cv := canonOf v
    for j in st.labelList.getD v #[] do
      if let .all ρ' g := t.nodes.getD j .top then
        if affSet.contains ρ' then
          rootsByPair := rootsByPair.alter (ρ', g) fun o => some ((o.getD #[]).push cv)
  let mut out : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  for ((ρ', g), roots) in rootsByPair do
    let q0 := auto.init.getD ρ' 0
    let step0 := auto.step.getD q0 {}
    if step0.isEmpty then continue
    let mut vis : Std.HashSet (Nat × Nat) := {}
    let mut queue : Array (Nat × Nat) := #[]
    for cv in roots do
      for e in st.out.getD cv #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := step0[e.role]? then
            if !vis.contains (cu', q') then
              vis := vis.insert (cu', q'); queue := queue.push (cu', q')
      for w in nomTbl.members.getD cv #[] do
        for (ρ_in, u') in st.inn.getD w #[] do
          if isActive st crit u' && canonOf u' == u' then
            let a := ix.inverse.getD ρ_in ρ_in
            if let some q' := step0[a]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in st.loops.getD cv {} do
        if let some q' := step0[a]? then
          if !vis.contains (cv, q') then
            vis := vis.insert (cv, q'); queue := queue.push (cv, q')
    let mut head := 0
    while head < queue.size do
      let (u, q) := queue[head]!
      head := head + 1
      let stepQ := auto.step.getD q {}
      if stepQ.isEmpty then continue
      for e in st.out.getD u #[] do
        if isActive st crit e.target then
          let cu' := canonOf e.target
          if let some q' := stepQ[e.role]? then
            if !vis.contains (cu', q') then
              vis := vis.insert (cu', q'); queue := queue.push (cu', q')
      for w in nomTbl.members.getD u #[] do
        for (ρ_in, u') in st.inn.getD w #[] do
          if isActive st crit u' && canonOf u' == u' then
            let a := ix.inverse.getD ρ_in ρ_in
            if let some q' := stepQ[a]? then
              if !vis.contains (u', q') then
                vis := vis.insert (u', q'); queue := queue.push (u', q')
      for a in st.loops.getD u {} do
        if let some q' := stepQ[a]? then
          if !vis.contains (u, q') then
            vis := vis.insert (u, q'); queue := queue.push (u, q')
    if !vis.isEmpty then
      out := out.insert (ρ', g) vis
  return out

/-- Helper: check `¬ hasPosNom c st w` for any node `w` (even if `w` is not active). -/
private def noPosNomHashSet (c : CoreTBox p) (st : State) (w : Nat) : Bool :=
  allHashSet (st.labels.getD w {}) fun j =>
    !(decide (j < c.table.concepts.size) &&
      match c.concept j with
      | .nom _ true => true
      | _ => false)

private theorem noPosNomHashSet_sound (c : CoreTBox p) {st : State} {w : Nat}
    (h : noPosNomHashSet c st w = true) : ¬ hasPosNom c st w := by
  rintro ⟨j, hj, hjlt, a, hcj⟩
  have h1 := allHashSet_sound h j hj
  simp [hjlt, hcj] at h1

/-- Helper: check `allChainClosed` obligations for one `(v, ρ', g)` with `ρ' ∈ affSet`. -/
private def checkChainAll (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v ρ' g : Nat) : Bool :=
  let t := c.table
  p.chains.all fun ch =>
    [false, true].all fun b =>
      match t.lookupRole (ch.head, false) with
      | none => false
      | some h =>
        let hb := if b then ix.inverse.getD h h else h
        if !(ix.superRoles.getD hb #[]).contains ρ' then true
        else
          let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
          match word with
          | r₁ :: r₂ :: rest =>
            match t.lookupRole r₁, t.lookupRole r₂ with
            | some id₁, some id₂ =>
              let isTrans := ch.body == [(ch.head, false), (ch.head, false)]
              allGraphSteps c ix st v fun fwd₁ ρ₁ u₁ =>
                !(ix.superRoles.getD ρ₁ #[]).contains id₁ ||
                (noPosNomHashSet c st u₁ &&
                 allGraphSteps c ix st u₁ fun fwd₂ ρ₂ u₂ =>
                   !(ix.superRoles.getD ρ₂ #[]).contains id₂ ||
                   (!isTrans && rest.isEmpty && !fwd₁ && !fwd₂ && (st.labels.getD u₂ {}).contains g))
            | _, _ => false
          | _ => true

private def collectSatMinWitnesses (seen : List Nat) (okEdge : WitnessEdge → Bool) :
    List WitnessEdge → List WitnessEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains e.group then
      e :: collectSatMinWitnesses (e.group :: seen) okEdge es
    else
      collectSatMinWitnesses seen okEdge es

private theorem collectSatMinWitnesses_spec (okEdge : WitnessEdge → Bool) :
    ∀ (l : List WitnessEdge) (seen : List Nat),
      let r := collectSatMinWitnesses seen okEdge l
      (r.map (·.group)).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ e.group ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectSatMinWitnesses] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectSatMinWitnesses]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : e.group ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (e.group :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨e', he', hgeq⟩ := List.mem_map.mp hm
        exact (hmem e' he').2.2 (hgeq.symm ▸ List.mem_cons_self ..)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | htl
        · exact ⟨List.mem_cons_self .., hok, hnotS⟩
        · obtain ⟨heEs, hok', hnotIn⟩ := hmem e' htl
          exact ⟨List.mem_cons_of_mem _ heEs, hok', fun hm => hnotIn (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hnd, hmem⟩ := ih seen
      exact ⟨hnd, fun e' he' => let h := hmem e' he'; ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩⟩

/-- Successor / self-loop witnessing of `∃ρ.f` at `v` (no predecessor). -/
def someOldB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v ρ f : Nat) : Bool :=
  ((st.loops.getD v {}).contains ρ && (st.labels.getD v {}).contains f) ||
  (st.out.getD v #[]).any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f

private theorem someOldB_sound {c : CoreTBox p} {st : State} {v ρ f : Nat}
    (h : someOldB c c.index st v ρ f = true) :
    (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
    ∃ e ∈ (st.out.getD v #[]).toList,
      ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {} := by
  unfold someOldB at h
  rcases Bool.or_eq_true_iff.mp h with hlo | hex
  · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp hlo
    exact .inl ⟨Std.HashSet.contains_iff_mem.mp h1a, Std.HashSet.contains_iff_mem.mp h1b⟩
  · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex
    obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hcond
    exact .inr ⟨(st.out.getD v #[])[idx], array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩,
      mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf⟩

/-- Successor / self-loop witnessing of `≥ cnt ρ.f` at `v` (`MinOld` with non-nominal groups). -/
def minOldB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (v cnt ρ f : Nat) : Bool :=
  let lab := st.labels.getD v {}
  let edges := st.out.getD v #[]
  (cnt == 1 && (st.loops.getD v {}).contains ρ && lab.contains f) ||
  (cnt == 1 && edges.any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f) ||
  edges.any (fun e => e.role == ρ && e.filler == f && decide (e.count ≥ cnt)) ||
  decide ((collectSatMinWitnesses [] (fun e =>
    !hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges.toList).foldl (fun acc e => acc + e.count) 0 ≥ cnt)

private theorem minOldB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v cnt ρ f : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : minOldB c c.index st v cnt ρ f = true) :
    MinOld c st crit v cnt ρ f := by
  unfold minOldB at h
  dsimp only at h
  rcases Bool.or_eq_true_iff.mp h with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with hlo | hex
      · simp only [Bool.and_eq_true, beq_iff_eq] at hlo
        exact .inl ⟨hlo.1.1, Std.HashSet.contains_iff_mem.mp hlo.1.2, Std.HashSet.contains_iff_mem.mp hlo.2⟩
      · obtain ⟨hc1, hex'⟩ := Bool.and_eq_true_iff.mp hex
        obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex'
        obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp hcond
        exact .inr (.inl ⟨beq_iff_eq.mp hc1, (st.out.getD v #[])[idx],
          array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩,
          mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf⟩)
    · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp h3
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      exact .inr (.inr (.inl ⟨(st.out.getD v #[])[idx], array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩,
        hcond.1.1, hcond.1.2, hcond.2⟩))
  · let okE : WitnessEdge → Bool := fun e =>
      !hasPosNomArr c st e.target &&
      (c.index.superRoles.getD e.role #[]).contains ρ &&
      (st.labels.getD e.target {}).contains f
    let es := collectSatMinWitnesses [] okE (st.out.getD v #[]).toList
    obtain ⟨hnd, hmem⟩ := collectSatMinWitnesses_spec okE (st.out.getD v #[]).toList []
    refine .inr (.inr (.inr ⟨es, [], hnd, fun e heEs => ?_, List.nodup_nil, (fun _ h => by cases h),
      by simp only [List.length_nil, Nat.add_zero]; exact decide_eq_true_eq.mp h4⟩))
    obtain ⟨he, hok, _⟩ := hmem e heEs
    simp only [okE, Bool.and_eq_true] at hok
    refine ⟨he, mem_of_contains_array hok.1.2, Std.HashSet.contains_iff_mem.mp hok.2, ?_⟩
    intro hnom
    have htAct := hactOut v hv e he
    have htrue := (hasPosNomArr_iff c (hll e.target htAct)).mpr hnom
    rw [htrue] at hok; cases hok.1.1

/-- Like `collectSatMinWitnesses`, keyed by `key` (used with the canonical nominal node of the
    target, so the kept edges reach pairwise distinct nominal classes). -/
private def collectSatMinKeyed (key : WitnessEdge → Nat) (seen : List Nat) (okEdge : WitnessEdge → Bool) :
    List WitnessEdge → List WitnessEdge
  | [] => []
  | e :: es =>
    if okEdge e && !seen.contains (key e) then
      e :: collectSatMinKeyed key (key e :: seen) okEdge es
    else
      collectSatMinKeyed key seen okEdge es

private theorem collectSatMinKeyed_spec (key : WitnessEdge → Nat) (okEdge : WitnessEdge → Bool) :
    ∀ (l : List WitnessEdge) (seen : List Nat),
      let r := collectSatMinKeyed key seen okEdge l
      (r.map key).Nodup ∧
      (∀ e ∈ r, e ∈ l ∧ okEdge e = true ∧ key e ∉ seen) := by
  intro l
  induction l with
  | nil => intro seen; exact ⟨List.nodup_nil, fun _ h => by simp [collectSatMinKeyed] at h⟩
  | cons e es ih =>
    intro seen
    simp only [collectSatMinKeyed]
    split
    · rename_i hcond
      obtain ⟨hok, hnotC⟩ := Bool.and_eq_true_iff.mp hcond
      have hnotS : key e ∉ seen := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnotC; cases hnotC
      obtain ⟨hnd, hmem⟩ := ih (key e :: seen)
      refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hm
        obtain ⟨e', he', hkeq⟩ := List.mem_map.mp hm
        exact (hmem e' he').2.2 (hkeq.symm ▸ List.mem_cons_self ..)
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | htl
        · exact ⟨List.mem_cons_self .., hok, hnotS⟩
        · obtain ⟨heEs, hok', hnotIn⟩ := hmem e' htl
          exact ⟨List.mem_cons_of_mem _ heEs, hok', fun hm => hnotIn (List.mem_cons_of_mem _ hm)⟩
    · obtain ⟨hnd, hmem⟩ := ih seen
      exact ⟨hnd, fun e' he' => let h := hmem e' he'; ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2⟩⟩

/-- Successor witnessing of `≥ cnt ρ.f` at `v` that also counts nominal targets: non-nominal
    witnesses by distinct edge group (with their counts), plus one per distinct canonical
    nominal node (`MinOld`, last disjunct, with `esNom` non-empty). -/
def minOldNomB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (v cnt ρ f : Nat) : Bool :=
  let edges := (st.out.getD v #[]).toList
  let nonNom := (collectSatMinWitnesses [] (fun e =>
    !hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges).foldl (fun acc e => acc + e.count) 0
  let nom := (collectSatMinKeyed (fun e => canonNom c st crit e.target) [] (fun e =>
    hasPosNomArr c st e.target &&
    (ix.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f) edges).length
  decide (nonNom + nom ≥ cnt)

private theorem minOldNomB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v cnt ρ f : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : minOldNomB c c.index st crit v cnt ρ f = true) :
    MinOld c st crit v cnt ρ f := by
  unfold minOldNomB at h
  dsimp only at h
  let okE : WitnessEdge → Bool := fun e =>
    !hasPosNomArr c st e.target &&
    (c.index.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f
  let okN : WitnessEdge → Bool := fun e =>
    hasPosNomArr c st e.target &&
    (c.index.superRoles.getD e.role #[]).contains ρ &&
    (st.labels.getD e.target {}).contains f
  let key : WitnessEdge → Nat := fun e => canonNom c st crit e.target
  let es := collectSatMinWitnesses [] okE (st.out.getD v #[]).toList
  let esNom := collectSatMinKeyed key [] okN (st.out.getD v #[]).toList
  obtain ⟨hnd, hmem⟩ := collectSatMinWitnesses_spec okE (st.out.getD v #[]).toList []
  obtain ⟨hndN, hmemN⟩ := collectSatMinKeyed_spec key okN (st.out.getD v #[]).toList []
  refine .inr (.inr (.inr ⟨es, esNom, hnd, fun e heEs => ?_, hndN, fun e heN => ?_,
    decide_eq_true_eq.mp h⟩))
  · obtain ⟨he, hok, _⟩ := hmem e heEs
    simp only [okE, Bool.and_eq_true] at hok
    refine ⟨he, mem_of_contains_array hok.1.2, Std.HashSet.contains_iff_mem.mp hok.2, ?_⟩
    intro hnom
    have htrue := (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnom
    rw [htrue] at hok; cases hok.1.1
  · obtain ⟨he, hok, _⟩ := hmemN e heN
    simp only [okN, Bool.and_eq_true] at hok
    exact ⟨he, mem_of_contains_array hok.1.2, Std.HashSet.contains_iff_mem.mp hok.2,
      (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mp hok.1.1⟩

/-- Executable `PredSome`: `v` has no positive nominal, some active predecessor, and every active
    predecessor carries `f` along a role whose inverse is below `ρ`. -/
def predSomeB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v ρ f : Nat) : Bool :=
  !hasPosNomArr c st v &&
  (st.inn.getD v #[]).any (fun q => isActive st crit q.2) &&
  (st.inn.getD v #[]).all fun q => !isActive st crit q.2 ||
    ((ix.superRoles.getD (ix.inverse.getD q.1 q.1) #[]).contains ρ && (st.labels.getD q.2 {}).contains f)

private theorem predSomeB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v ρ f : Nat}
    (hllv : ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : predSomeB c c.index st crit v ρ f = true) : PredSome c st crit v ρ f := by
  unfold predSomeB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hnom, hany⟩, hall⟩ := h
  refine ⟨fun hn => ?_, ?_, fun ρ' u hin hu => ?_⟩
  · rw [(hasPosNomArr_iff c hllv).mpr hn] at hnom; cases hnom
  · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hany
    exact ⟨_, _, array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩, isActive_iff.mp hcond⟩
  · have h1 := array_all_sound hall (ρ', u) hin
    rw [isActive_iff.mpr hu, Bool.not_true, Bool.false_or] at h1
    obtain ⟨hsup, hf⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf⟩

/-- Executable `PredMin`. -/
def predMinB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v cnt ρ f : Nat) : Bool :=
  predSomeB c ix st crit v ρ f &&
  (decide (cnt ≤ 1) || (st.out.getD v #[]).any fun e =>
    (ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains f &&
    !hasPosNomArr c st e.target && decide (cnt ≤ e.count + 1))

private theorem predMinB_sound {c : CoreTBox p} {st : State} {crit : Array Bool} {v cnt ρ f : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : predMinB c c.index st crit v cnt ρ f = true) :
    PredMin c st crit v cnt ρ f := by
  unfold predMinB at h
  obtain ⟨hps, hrest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨predSomeB_sound (hll v hv) hps, ?_⟩
  rcases Bool.or_eq_true_iff.mp hrest with hle | hex
  · exact .inl (decide_eq_true_eq.mp hle)
  · obtain ⟨idx, hidx, hcond⟩ := Array.any_eq_true.mp hex
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hsup, hf⟩, hnn⟩, hcnt⟩ := hcond
    have he : (st.out.getD v #[])[idx] ∈ (st.out.getD v #[]).toList :=
      array_mem_toList_iff.mpr ⟨idx, hidx, rfl⟩
    refine .inr ⟨_, he, mem_of_contains_array hsup, Std.HashSet.contains_iff_mem.mp hf, fun hn => ?_, hcnt⟩
    rw [(hasPosNomArr_iff c (hll _ (hactOut v hv _ he))).mpr hn] at hnn; cases hnn

/-- Root condition, executable: every existential label of `v` is witnessed by a self-loop or an
    outgoing edge, so `v` can be the root of the tree unravelling (`rootSomeOk_of_rootOkB`). -/
def rootOkB (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) (v : Nat) : Bool :=
  (st.labelList.getD v #[]).all fun j =>
    match c.table.nodes.getD j .top with
    | .some ρ f => someOldB c ix st v ρ f
    | .min cnt ρ f => cnt == 0 || minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f
    | _ => true

theorem rootSomeOk_of_rootOkB {c : CoreTBox p} {st : State} {crit : Array Bool} {v : Nat}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (hv : ActiveNode st crit v) (h : rootOkB c c.index st crit v = true) : RootSomeOk c st crit v := by
  unfold rootOkB at h
  refine ⟨fun j hj ρ f hnd => ?_, fun j hj n ρ f hnd hn => ?_⟩
  · have h1 := array_all_sound h j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    exact someOldB_sound h1
  · have h1 := array_all_sound h j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    have hnz : (n == 0) = false := beq_false_of_ne (by omega)
    rw [hnz, Bool.false_or] at h1
    rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
    · exact minOldB_sound hll hactOut hv h1
    · exact minOldNomB_sound hll hactOut hv h1

/-- Sub-checker 4a: basic label-expansion fields (noBottom, noComplement, conj, disj, some, min,
    local all, self, atomValid). -/
private def certLabelsBasic (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      (st.labelList.getD v #[]).all fun j =>
        let notBot := match c.concept j with | .bottom => false | _ => true
        let noComp := match t.lookup (c.concept j).dual with
          | some k => !lab.contains k
          | none => true
        let nodeOk := match t.nodes.getD j .top with
          | .conj l r => lab.contains l && lab.contains r
          | .disj l r =>
            labeledAlternative t lab t.nodes.size l || labeledAlternative t lab t.nodes.size r
          | .some ρ f => someOldB c ix st v ρ f || predSomeB c ix st crit v ρ f
          | .min cnt ρ f =>
            if cnt == 0 then true
            else minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f ||
              predMinB c ix st crit v cnt ρ f
          | .all ρ' g =>
            (!loops.contains ρ' || lab.contains g) &&
            edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains ρ' ||
              labeledAlternative t (st.labels.getD e.target {}) t.nodes.size g) &&
            inc.all (fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ' || (st.labels.getD p.2 {}).contains g)
          | .atom (.self r true) =>
            match t.lookupRole r with | some ρ => loops.contains ρ | none => true
          | .atom (.self r false) =>
            match t.lookupRole r with | some ρ => !affSet.contains ρ && !loops.contains ρ | none => false
          | .atom (.nom ..) | .atom (.dataSome ..) | .atom (.dataAll ..)
          | .atom (.dataValue ..) | .atom (.dataMin ..) | .atom (.dataMax ..) => true
          | .atom _ => false
          | _ => true
        notBot && noComp && nodeOk

/-- Diagnostic only (no proof uses it): the active `(node, label, reason)` triples that make
    `certLabelsBasic` fail, at most `limit` of them. -/
def certLabelsBasicFailures (c : CoreTBox p) (st : State) (crit : Array Bool)
    (limit : Nat := 20) : Array (Nat × Nat × String) := Id.run do
  let t := c.table
  let ix := c.index
  let affSet := chainRoles c ix
  let mut out : Array (Nat × Nat × String) := #[]
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let edges := st.out.getD v #[]
    let inc := st.inn.getD v #[]
    let loops := st.loops.getD v {}
    for j in st.labelList.getD v #[] do
      let why : Option String :=
        if (match c.concept j with | .bottom => true | _ => false) then some "bottom"
        else if (match t.lookup (c.concept j).dual with | some k => lab.contains k | none => false) then
          some "complement"
        else match t.nodes.getD j .top with
          | .conj l r => if lab.contains l && lab.contains r then none else some "conj"
          | .disj l r =>
            if labeledAlternative t lab t.nodes.size l || labeledAlternative t lab t.nodes.size r then none
            else some "disj"
          | .some ρ f => if someOldB c ix st v ρ f || predSomeB c ix st crit v ρ f then none
            else some s!"some role={ρ} filler={f}"
          | .min cnt ρ f => if cnt == 0 || minOldB c ix st v cnt ρ f || minOldNomB c ix st crit v cnt ρ f ||
              predMinB c ix st crit v cnt ρ f then none
            else some s!"min {cnt} role={ρ} filler={f}"
          | .all ρ' g =>
            if !((!loops.contains ρ' || lab.contains g) &&
              edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains ρ' ||
                labeledAlternative t (st.labels.getD e.target {}) t.nodes.size g)) then
              some s!"all role={ρ'} filler={g} (out)"
            else if !(inc.all fun p => !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains ρ' ||
                (st.labels.getD p.2 {}).contains g) then
              some s!"all role={ρ'} filler={g} (in)"
            else none
          | .atom (.self r true) =>
            if (match t.lookupRole r with | some ρ => loops.contains ρ | none => true) then none else some "self"
          | .atom (.self r false) =>
            if (match t.lookupRole r with | some ρ => !affSet.contains ρ && !loops.contains ρ | none => false) then none
            else some "not self"
          | .atom (.nom ..) | .atom (.dataSome ..) | .atom (.dataAll ..)
          | .atom (.dataValue ..) | .atom (.dataMin ..) | .atom (.dataMax ..) => none
          | .atom _ => some "atom"
          | _ => none
      if let some w := why then
        if out.size < limit then out := out.push (v, j, w)
  return out

/-- Sub-checker 4b: nonlocal chain universals and at-most cardinality bounds (`allChainClosed`,
    `maxNotAffected`, `maxBound`, `maxLoopDecided`, `maxOutDecided`, `maxTightParent`). -/
private def certLabelsChainMax (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable) : Bool :=
  let t := c.table
  let n := st.rep.size
  let nonComp := if auto?.isSome then true else checkNonComposedChains c ix affSet
  let visByPair : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) :=
    match auto? with
    | some auto => buildChainAllVis c ix st crit affSet auto nomTbl
    | none => {}
  let visOk := match auto? with
    | none => true
    | some auto =>
      allHashMap visByPair fun pg vis =>
        let g := pg.2
        allHashSet vis fun uq =>
          let (u, q) := uq
          (!auto.nullable.getD q false || (st.labels.getD u {}).contains g) &&
          allCanonGraphSteps ix st crit nomTbl u fun a u' =>
            !(isActive st crit u' && nomTbl.canonArr.getD u' u' == u') ||
            match (auto.step.getD q {})[a]? with
            | some q' => vis.contains (u', q')
            | none => true
  let tightList : Array (Array (Nat × Nat)) := Id.run do
    let mut out : Array (Array (Nat × Nat)) := Array.replicate n #[]
    for w in [0:n] do
      if isActive st crit w then
        let mut ts : Array (Nat × Nat) := #[]
        for j in st.labelList.getD w #[] do
          if let .max m s d := t.nodes.getD j .top then
            if mergeCandidates c ix st w s d == m then
              ts := ts.push (s, d)
        if !ts.isEmpty then out := out.set! w ts
    return out
  let decidedAt (w d : Nat) : Bool :=
    let lw := st.labels.getD w {}
    lw.contains d || match t.lookup (c.concept d).dual with
      | some nd => lw.contains nd
      | none => false
  visOk &&
  allRange n fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let vHasNom := hasPosNomArr c st v
      let labelsOk := (st.labelList.getD v #[]).all fun j =>
        match t.nodes.getD j .top with
        | .all ρ' g =>
          !affSet.contains ρ' ||
          (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
          match auto? with
          | some auto =>
            let cv := nomTbl.canonArr.getD v v
            let q0 := auto.init.getD ρ' 0
            let vis := visByPair.getD (ρ', g) {}
            (!auto.nullable.getD q0 false || (st.labels.getD cv {}).contains g) &&
            allCanonGraphSteps ix st crit nomTbl cv fun a u' =>
              !(isActive st crit u' && nomTbl.canonArr.getD u' u' == u') ||
              match (auto.step.getD q0 {})[a]? with
              | some q' => vis.contains (u', q')
              | none => true
          | none =>
            !vHasNom && nonComp && checkChainAll c ix st v ρ' g
        | .max m s d =>
          decide (s < t.roles.size) &&
          !affSet.contains s &&
          decide (mergeCandidates c ix st v s d ≤ m) &&
          (!loops.contains s || decidedAt v d) &&
          edges.all (fun e => !(ix.superRoles.getD e.role #[]).contains s || decidedAt e.target d) &&
          (mergeCandidates c ix st v s d != m || (tightList.getD v #[]).contains (s, d))
        | _ => true
      let tightParentOk := edges.all fun e =>
        hasPosNomArr c st e.target ||
        (tightList.getD e.target #[]).all fun (s, d) =>
          !(ix.superRoles.getD e.role #[]).contains (ix.inverse.getD s s) ||
          (!lab.contains d && match t.lookup (c.concept d).dual with
            | some nd => lab.contains nd
            | none => false)
      labelsOk && tightParentOk

private theorem certLabelsBasic_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsBasic c c.index st crit affSet = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, c.concept j ≠ .bottom) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ k ∈ st.labels.getD v {},
      c.concept k ≠ (c.concept j).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .conj l r → l ∈ st.labels.getD v {} ∧ r ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ l r,
      c.table.nodes.getD j .top = .disj l r →
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size l = true ∨
      labeledAlternative c.table (st.labels.getD v {}) c.table.nodes.size r = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ f,
      c.table.nodes.getD j .top = .some ρ f →
      (ρ ∈ st.loops.getD v {} ∧ f ∈ st.labels.getD v {}) ∨
      (∃ e ∈ (st.out.getD v #[]).toList,
        ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
      PredSome c st crit v ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ n ρ f,
      c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
      MinOld c st crit v n ρ f ∨ PredMin c st crit v n ρ f) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → ρ' ∈ st.loops.getD v {} → g ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ e ∈ (st.out.getD v #[]).toList,
        ρ' ∈ (c.index.superRoles.getD e.role #[]).toList →
        labeledAlternative c.table (st.labels.getD e.target {}) c.table.nodes.size g = true) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g →
      ∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
        ρ' ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList → g ∈ st.labels.getD u {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ r,
      c.table.nodes.getD j .top = .atom (.self r false) →
      ¬ AffectedRole p r ∧ ∀ ρ, c.table.lookupRole r = some ρ → ρ ∉ st.loops.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ c',
      c.table.nodes.getD j .top = .atom c' →
      match c' with
      | .self .. | .nom .. | .dataSome .. | .dataAll ..
      | .dataValue .. | .dataMin .. | .dataMax .. => True
      | _ => False) := by
  unfold certLabelsBasic at h
  dsimp only at h
  have hjEntry : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, _ := fun v hv j hj => by
    have h1 := allRange_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 j ((hll v hv j).mpr hj)
    simp only [Bool.and_eq_true] at h2
    exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv j hj hbot
    have h1 := (hjEntry v hv j hj).1.1
    rw [hbot] at h1; cases h1
  · intro v hv j hj k hk hdual
    have h1 := (hjEntry v hv j hj).1.2
    have hklt := hlb v hv k hk
    have hlk : c.table.lookup (c.concept j).dual = some k := by
      have hlc := hcore.canon.lookupComplete k hklt
      have hck : c.table.concepts[k]'hklt = c.concept k := by
        simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hklt]
      rw [hck, hdual] at hlc
      exact hlc
    rw [hlk] at h1; dsimp only at h1
    rw [Std.HashSet.contains_iff_mem.mpr hk] at h1; cases h1
  · intro v hv j hj l r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h1
    exact ⟨Std.HashSet.contains_iff_mem.mp hl, Std.HashSet.contains_iff_mem.mp hr⟩
  · intro v hv j hj l r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    exact Bool.or_eq_true_iff.mp h1
  · intro v hv j hj ρ f hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    rcases Bool.or_eq_true_iff.mp h1 with hold | hpred
    · exact (someOldB_sound hold).elim .inl (fun h => .inr (.inl h))
    · exact .inr (.inr (predSomeB_sound (hll v hv) hpred))
  · intro v hv j hj cnt ρ f hnd hge
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    have hnz : (cnt == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by rw [hnz]; decide)] at h1
    rcases Bool.or_eq_true_iff.mp h1 with hold | hpred
    · rcases Bool.or_eq_true_iff.mp hold with hold | hnom
      · exact .inl (minOldB_sound hll hactOut hv hold)
      · exact .inl (minOldNomB_sound hll hactOut hv hnom)
    · exact .inr (predMinB_sound hll hactOut hv hpred)
  · intro v hv j hj ρ' g hnd hlo
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · intro v hv j hj ρ' g hnd e he hsup
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact h2
  · intro v hv j hj ρ' g hnd ρ u hin hsup
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.2 (ρ, u) hin
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · intro v hv j hj r hnd ρ hlk
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    rw [hlk] at h1; dsimp only at h1
    exact Std.HashSet.contains_iff_mem.mp h1
  · intro v hv j hj r hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1; dsimp only at h1
    cases hlk : c.table.lookupRole r with
    | none => rw [hlk] at h1; cases h1
    | some ρ₀ =>
      rw [hlk] at h1; dsimp only at h1
      obtain ⟨hnaff, hnlo⟩ := Bool.and_eq_true_iff.mp h1
      have hspec := Table.lookupRole_spec hlk
      have hlt : ρ₀ < c.table.roles.size := Table.lt_of_getElem? hspec
      have heq : c.role ρ₀ = r := c.role_eq_of_getElem? hspec
      refine ⟨heq ▸ not_affected_of_not_mem_affSet c hcore haff hlt (by simpa using hnaff),
        fun ρ hlk' hmem => ?_⟩
      have hEq : ρ = ρ₀ := (Option.some.inj hlk').symm
      subst hEq
      rw [Std.HashSet.contains_iff_mem.mpr hmem] at hnlo; cases hnlo
  · intro v hv j hj c' hnd
    have h1 := (hjEntry v hv j hj).2; rw [hnd] at h1
    cases c' <;> first | trivial | cases h1

private theorem certLabelsChainMax_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hlb : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, j < c.table.concepts.size)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certLabelsChainMax c c.index st crit affSet auto? nomTbl = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ ρ' g,
      c.table.nodes.getD j .top = .all ρ' g → AffectedRole p (c.role ρ') →
      (st.out.getD v #[] = #[] ∧ st.inn.getD v #[] = #[] ∧ ∀ ρ, ρ ∉ st.loops.getD v {}) ∨
      (∃ auto, RoleAutoCert c auto ∧ AutoAllClosed c st crit auto v ρ' g) ∨
      (¬ hasPosNom c st v ∧ NonComposedChains p ∧
       ∀ ch ∈ p.chains, ∀ b : Bool,
         RoleSubStar p (ch.head, b) (c.role ρ') →
         let word := if b then RoleChains.TransitivePaths.flipWord ch.body else ch.body
         ∀ r₁ r₂ rest, word = r₁ :: r₂ :: rest →
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ →
              RoleSubStar p (c.role ρ₁) r₁ → ¬ hasPosNom c st u₁) ∧
           (∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
            ∀ fwd₂ ρ₂ u₂, GraphStep c st u₁ fwd₂ ρ₂ u₂ → RoleSubStar p (c.role ρ₂) r₂ →
              ch.body ≠ [(ch.head, false), (ch.head, false)] ∧
              rest = [] ∧ fwd₁ = false ∧ fwd₂ = false ∧ g ∈ st.labels.getD u₂ {}))) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → ¬ AffectedRole p (c.role s)) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → mergeCandidates c c.index st v s d ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d → s ∈ st.loops.getD v {} →
      d ∈ st.labels.getD v {} ∨ ∃ nd ∈ st.labels.getD v {}, c.concept nd = (c.concept d).dual) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ m s d,
      c.table.nodes.getD j .top = .max m s d →
      ∀ e ∈ (st.out.getD v #[]).toList, s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∈ st.labels.getD e.target {} ∨
        ∃ nd ∈ st.labels.getD e.target {}, c.concept nd = (c.concept d).dual) ∧
    (∀ u, ActiveNode st crit u → ∀ e ∈ (st.out.getD u #[]).toList,
      ¬ hasPosNom c st e.target →
      ∀ j ∈ st.labels.getD e.target {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        mergeCandidates c c.index st e.target s d = m →
        c.index.inverse.getD s s ∈ (c.index.superRoles.getD e.role #[]).toList →
        d ∉ st.labels.getD u {} ∧ ∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) := by
  unfold certLabelsChainMax at h
  dsimp only at h
  obtain ⟨hvisOk, hnodes⟩ := Bool.and_eq_true_iff.mp h
  have hvBoth : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := allRange_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  have hdecSound : ∀ {w d : Nat},
      ((st.labels.getD w {}).contains d ||
        match c.table.lookup (c.concept d).dual with
        | some nd => (st.labels.getD w {}).contains nd
        | none => false) = true →
      d ∈ st.labels.getD w {} ∨ ∃ nd ∈ st.labels.getD w {}, c.concept nd = (c.concept d).dual := by
    intro w d hd
    rcases Bool.or_eq_true_iff.mp hd with h1 | h2
    · exact .inl (Std.HashSet.contains_iff_mem.mp h1)
    · cases hlk : c.table.lookup (c.concept d).dual with
      | none => rw [hlk] at h2; cases h2
      | some nd =>
        rw [hlk] at h2; dsimp only at h2
        exact .inr ⟨nd, Std.HashSet.contains_iff_mem.mp h2, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- allChainClosed
    intro v hv j hj ρ' g hnd haffR
    have hjlt := hlb v hv j hj
    have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
    have hok := c.wf.nodes j hjN
    have hget : c.table.nodes[j]? = some (.all ρ' g) := by
      have h1 := Array.getElem?_eq_getElem hjN
      have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by simp [Array.getD_eq_getD_getElem?, h1]
      exact h1.trans (congrArg some (h2.symm.trans hnd))
    unfold Table.NodeOK at hok
    rw [hget] at hok
    cases hcj : c.table.concepts[j]? with
    | none => rw [hcj] at hok; exact absurd hok id
    | some cpt =>
      rw [hcj] at hok
      obtain ⟨_, rr, _, hrrGet, _, _⟩ := hok
      have hρ'lt : ρ' < c.table.roles.size := Table.lt_of_getElem? hrrGet
      have hρ'Aff : affSet.contains ρ' = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hρ'lt haffR)
      have h2 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
      rw [hnd] at h2; dsimp only at h2
      rw [hρ'Aff] at h2; simp only [Bool.not_true, Bool.false_or] at h2
      rcases Bool.or_eq_true_iff.mp h2 with hemp | hrest
      · simp only [Bool.and_eq_true] at hemp
        exact .inl ⟨Array.isEmpty_iff.mp hemp.1.1, Array.isEmpty_iff.mp hemp.1.2,
          not_mem_of_hashSet_isEmpty hemp.2⟩
      · cases hautoEq : auto? with
        | some auto =>
          have htbl := hnomTbl auto hautoEq
          have hcan := (checkNomCanonTable_sound c htbl).1
          rw [hautoEq] at hrest hvisOk
          dsimp only at hrest hvisOk
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨hnull0, hstep0⟩ := hrest
          let visMap := buildChainAllVis c c.index st crit affSet auto nomTbl
          let vis := visMap.getD (ρ', g) {}
          have hvisMem : ∀ u q, (u, q) ∈ vis →
              (auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
              (∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
                CanonGraphStep c st crit u a u' →
                ∀ q', (auto.step.getD q {})[a]? = some q' → (u', q') ∈ vis) := by
            intro u q huq
            obtain ⟨visS, hvisGet, huqS⟩ := mem_getD_hashMap_hashSet huq
            have hEntry := allHashSet_sound (allHashMap_sound hvisOk (ρ', g) visS hvisGet) (u, q) huqS
            simp only [Bool.and_eq_true] at hEntry
            have hvisEq : vis = visS := by
              change visMap.getD (ρ', g) {} = visS
              rw [Std.HashMap.getD_eq_getD_getElem?, hvisGet]; rfl
            refine ⟨?_, ?_⟩
            · intro hnull
              have h1 := hEntry.1
              rw [hnull] at h1; simp only [Bool.not_true, Bool.false_or] at h1
              exact Std.HashSet.contains_iff_mem.mp h1
            · intro a u' hu'Act hu'Can hcgs q' hstq
              have h1 := allCanonGraphSteps_sound c htbl hEntry.2 hcgs
              rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
                Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
              rw [hvisEq]
              exact Std.HashSet.contains_iff_mem.mp h1
          have hcvEq : nomTbl.canonArr.getD v v = canonNom c st crit v := hcan v hv
          rw [hcvEq] at hnull0 hstep0
          refine .inr (.inl ⟨auto, hauto auto hautoEq,
            fun u q => (u = canonNom c st crit v ∧ q = auto.init.getD ρ' 0) ∨ (u, q) ∈ vis,
            .inl ⟨rfl, rfl⟩, ?_, ?_⟩)
          · intro u q hR hnull
            rcases hR with ⟨rfl, rfl⟩ | huq
            · rw [hnull] at hnull0; simp only [Bool.not_true, Bool.false_or] at hnull0
              exact Std.HashSet.contains_iff_mem.mp hnull0
            · exact (hvisMem u q huq).1 hnull
          · intro u q hR a u' hu'Act hu'Can hcgs q' hstq
            rcases hR with ⟨rfl, rfl⟩ | huq
            · have h1 := allCanonGraphSteps_sound c htbl hstep0 hcgs
              rw [isActive_iff.mpr hu'Act, hcan u' hu'Act, hu'Can, beq_self_eq_true,
                Bool.and_self, Bool.not_true, Bool.false_or, hstq] at h1
              exact .inr (Std.HashSet.contains_iff_mem.mp h1)
            · exact .inr ((hvisMem u q huq).2 a u' hu'Act hu'Can hcgs q' hstq)
        | none =>
          rw [hautoEq] at hrest
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
          obtain ⟨⟨hnoNomV, hnc⟩, hchk⟩ := hrest
          refine .inr (.inr ⟨(fun hnom => by
            have hb := (hasPosNomArr_iff c (hll v hv)).mpr hnom
            rw [hb] at hnoNomV; cases hnoNomV),
            checkNonComposedChains_sound c hcore haff hnc, ?_⟩)
          intro ch hch b hsub word r₁ r₂ rest hword
          have hch1 := List.all_eq_true.mp hchk ch hch
          have hb1 := List.all_eq_true.mp hch1 b (by cases b <;> simp)
          cases hlk : c.table.lookupRole (ch.head, false) with
          | none => rw [hlk] at hb1; simp at hb1
          | some hid =>
            rw [hlk] at hb1; dsimp only at hb1
            have hspec := Table.lookupRole_spec hlk
            have hlt : hid < c.table.roles.size := Table.lt_of_getElem? hspec
            have heq : c.role hid = (ch.head, false) := c.role_eq_of_getElem? hspec
            have hhb : (if b then c.index.inverse.getD hid hid else hid) < c.table.roles.size ∧
                c.role (if b then c.index.inverse.getD hid hid else hid) = (ch.head, b) := by
              cases b with
              | false => exact ⟨hlt, heq⟩
              | true =>
                have hinv := c.index_inverse_sound hlt
                have h2' := hinv.2
                change c.role (c.index.inverse.getD hid hid) = flipRole (c.role hid) at h2'
                exact ⟨hinv.1, by simp only [↓reduceIte]; rw [h2', heq]; rfl⟩
            have hsupB := superRoles_of_roleSubStar c hcore.canon hhb.1 hρ'lt (by rw [hhb.2]; exact hsub)
            have hsupC : (c.index.superRoles.getD (if b then c.index.inverse.getD hid hid else hid) #[]).contains ρ' = true :=
              Array.contains_iff_mem.mpr (Array.mem_def.mpr hsupB)
            simp only [hsupC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb1
            dsimp only [word] at hword
            rw [hword] at hb1; dsimp only at hb1
            cases hlk1 : c.table.lookupRole r₁ with
            | none => rw [hlk1] at hb1; simp at hb1
            | some id₁ =>
              cases hlk2 : c.table.lookupRole r₂ with
              | none => rw [hlk1, hlk2] at hb1; simp at hb1
              | some id₂ =>
                rw [hlk1, hlk2] at hb1; dsimp only at hb1
                have hspec1 := Table.lookupRole_spec hlk1
                have hlt1 : id₁ < c.table.roles.size := Table.lt_of_getElem? hspec1
                have heq1 : c.role id₁ = r₁ := c.role_eq_of_getElem? hspec1
                have hspec2 := Table.lookupRole_spec hlk2
                have hlt2 : id₂ < c.table.roles.size := Table.lt_of_getElem? hspec2
                have heq2 : c.role id₂ = r₂ := c.role_eq_of_getElem? hspec2
                have hstep1Ok : ∀ fwd₁ ρ₁ u₁, GraphStep c st v fwd₁ ρ₁ u₁ → RoleSubStar p (c.role ρ₁) r₁ →
                    noPosNomHashSet c st u₁ = true ∧
                    allGraphSteps c c.index st u₁ (fun fwd₂ ρ₂ u₂ =>
                      !(c.index.superRoles.getD ρ₂ #[]).contains id₂ ||
                      (!(ch.body == [(ch.head, false), (ch.head, false)]) && rest.isEmpty &&
                       !fwd₁ && !fwd₂ && (st.labels.getD u₂ {}).contains g)) = true := by
                  intro fwd₁ ρ₁ u₁ hst1 hsub1
                  obtain ⟨hρ₁lt, hf1⟩ := allGraphSteps_sound c hb1 hst1
                  have hsup1 := superRoles_of_roleSubStar c hcore.canon hρ₁lt hlt1 (by rw [heq1]; exact hsub1)
                  have hc1 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup1)
                  rw [hc1] at hf1; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hf1
                  exact hf1
                refine ⟨fun fwd₁ ρ₁ u₁ hst1 hsub1 => noPosNomHashSet_sound c (hstep1Ok fwd₁ ρ₁ u₁ hst1 hsub1).1,
                  fun fwd₁ ρ₁ u₁ hst1 hsub1 fwd₂ ρ₂ u₂ hst2 hsub2 => ?_⟩
                obtain ⟨hρ₂lt, hf2⟩ := allGraphSteps_sound c (hstep1Ok fwd₁ ρ₁ u₁ hst1 hsub1).2 hst2
                have hsup2 := superRoles_of_roleSubStar c hcore.canon hρ₂lt hlt2 (by rw [heq2]; exact hsub2)
                have hc2 := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup2)
                rw [hc2] at hf2
                simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hf2
                exact ⟨fun heq => by rw [heq] at hf2; simp at hf2,
                  List.isEmpty_iff.mp hf2.1.1.1.2, hf2.1.1.2, hf2.1.2,
                  Std.HashSet.contains_iff_mem.mp hf2.2⟩
  · -- maxNotAffected
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact not_affected_of_not_mem_affSet c hcore haff h1.1.1.1.1.1 h1.1.1.1.1.2
  · -- maxBound
    intro v hv j hj m s d hnd
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1.2
  · -- maxLoopDecided
    intro v hv j hj m s d hnd hlo
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.1.1.2
    rw [Std.HashSet.contains_iff_mem.mpr hlo] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxOutDecided
    intro v hv j hj m s d hnd e he hsup
    have h1 := array_all_sound (hvBoth v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 e he
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact hdecSound h2
  · -- maxTightParent
    intro u hu e he hnoNom j hj m s d hnd htight hsup
    have hwAct := hactOut u hu e he
    have h1 := array_all_sound (hvBoth e.target hwAct).1 j ((hll e.target hwAct j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2
    have heqB : (mergeCandidates c c.index st e.target s d != m) = false := by
      simp [htight]
    rw [heqB, Bool.false_or] at h2
    have htp := array_all_sound (hvBoth u hu).2 e he
    have hnomF : hasPosNomArr c st e.target = false :=
      Bool.eq_false_iff.mpr fun ht => hnoNom ((hasPosNomArr_iff c (hll e.target hwAct)).mp ht)
    rw [hnomF, Bool.false_or] at htp
    have hpair := array_all_sound htp (s, d) (mem_of_contains_array h2)
    have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
    rw [hc] at hpair; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpair
    refine ⟨fun hd => by rw [Std.HashSet.contains_iff_mem.mpr hd] at hpair; simp at hpair, ?_⟩
    cases hlk : c.table.lookup (c.concept d).dual with
    | none => rw [hlk] at hpair; simp at hpair
    | some nd =>
      rw [hlk] at hpair; dsimp only at hpair
      exact ⟨nd, Std.HashSet.contains_iff_mem.mp hpair.2, c.concept_eq_of_getElem? (Table.lookup_spec hlk)⟩

/-- Sub-checker 5: nominal closure (`nomCoo`, `nomCoLe`, `nomNegHasNode`, `nomTargetCountOne`). -/
private def certNominals (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) : Bool :=
  let t := c.table
  allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let hasNomV := hasPosNomArr c st v
      let labelsOk := ll.all fun j =>
        match t.nodes.getD j .top with
        | .atom (.nom _ true) =>
          match st.nodeOf[j]? with
          | none => false
          | some r =>
            isActive st crit r &&
            (r == v ||
              (ll.all (st.labels.getD r {}).contains &&
               (st.labelList.getD r #[]).all lab.contains))
        | .atom (.nom a false) =>
          match t.lookup (.nom a true) with
          | none => false
          | some jpos =>
            match st.nodeOf[jpos]? with
            | none => false
            | some r => isActive st crit r
        | .max m s _ =>
          if !hasNomV then true
          else
            let selfCanon :=
              ll.any (fun j0 =>
                match t.nodes.getD j0 .top with
                | .atom (.nom _ true) => st.nodeOf[j0]? == some v
                | _ => false) &&
              ll.all (fun jn =>
                match t.nodes.getD jn .top with
                | .atom (.nom _ true) =>
                  match st.nodeOf[jn]? with
                  | some r => decide (v ≤ r)
                  | none => true
                | _ => true)
            inc.all (fun p =>
              !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (selfCanon && isActive st crit p.2 && hasPosNomArr c st p.2 &&
                edges.any (fun e' => (ix.superRoles.getD e'.role #[]).contains s &&
                  (e'.target == p.2 ||
                    (st.labelList.getD p.2 #[]).any fun jn =>
                      match t.nodes.getD jn .top with
                      | .atom (.nom _ true) => (st.labels.getD e'.target {}).contains jn
                      | _ => false)))) &&
            allHashSet loops (fun ρ => !(ix.superRoles.getD ρ #[]).contains s) &&
            decide (edges.foldl
              (fun acc e => if (ix.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ m)
        | _ => true
      let countOneOk := edges.all fun e =>
        !hasPosNomArr c st e.target || decide (e.count ≤ 1)
      labelsOk && countOneOk

/-- Diagnostic only (no proof uses it): active nodes and labels that make `certNominals` fail. -/
def certNominalsFailures (c : CoreTBox p) (st : State) (crit : Array Bool) (limit : Nat := 20) :
    Array (Nat × Nat × String) := Id.run do
  let t := c.table
  let ix := c.index
  let mut out : Array (Nat × Nat × String) := #[]
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let ll := st.labelList.getD v #[]
    let edges := st.out.getD v #[]
    let inc := st.inn.getD v #[]
    let loops := st.loops.getD v {}
    let hasNomV := hasPosNomArr c st v
    for j in ll do
      let why : Option String := match t.nodes.getD j .top with
        | .atom (.nom _ true) =>
          match st.nodeOf[j]? with
          | none => some "nominal without node"
          | some r =>
            if !isActive st crit r then some s!"nominal node {r} inactive"
            else if r == v then none
            else if !(ll.all (st.labels.getD r {}).contains) then some s!"labels not in nominal node {r}"
            else if !((st.labelList.getD r #[]).all lab.contains) then some s!"nominal node {r} has extra labels"
            else none
        | .atom (.nom a false) =>
          match t.lookup (.nom a true) with
          | none => some "negated nominal not interned"
          | some jpos =>
            match st.nodeOf[jpos]? with
            | none => some "negated nominal without node"
            | some r => if isActive st crit r then none else s!"negated nominal node {r} inactive"
        | .max m s _ =>
          if !hasNomV then none
          else
            let selfCanon :=
              ll.any (fun j0 =>
                match t.nodes.getD j0 .top with
                | .atom (.nom _ true) => st.nodeOf[j0]? == some v
                | _ => false) &&
              ll.all (fun jn =>
                match t.nodes.getD jn .top with
                | .atom (.nom _ true) =>
                  match st.nodeOf[jn]? with
                  | some r => decide (v ≤ r)
                  | none => true
                | _ => true)
            let incOk := inc.all (fun p =>
              !(ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).contains s ||
              (selfCanon && isActive st crit p.2 && hasPosNomArr c st p.2 &&
                edges.any (fun e' => (ix.superRoles.getD e'.role #[]).contains s &&
                  (e'.target == p.2 ||
                    (st.labelList.getD p.2 #[]).any fun jn =>
                      match t.nodes.getD jn .top with
                      | .atom (.nom _ true) => (st.labels.getD e'.target {}).contains jn
                      | _ => false))))
            let loopOk := allHashSet loops (fun ρ => !(ix.superRoles.getD ρ #[]).contains s)
            let cntOk := decide (edges.foldl
              (fun acc e => if (ix.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ m)
            if !incOk then some s!"max {m} role={s}: incoming edge (selfCanon={selfCanon})"
            else if !loopOk then some s!"max {m} role={s}: loop"
            else if !cntOk then some s!"max {m} role={s}: too many edges"
            else none
        | _ => none
      if let some w := why then
        if out.size < limit then out := out.push (v, j, w)
    for e in edges do
      if hasPosNomArr c st e.target && e.count > 1 && out.size < limit then
        out := out.push (v, e.target, s!"nominal target with count {e.count}")
  return out

private theorem certNominals_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hactOut : ∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList, ActiveNode st crit e.target)
    (h : certNominals c c.index st crit = true) :
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {})) ∧
    (∀ v, ActiveNode st crit v → hasPosNom c st v →
      ∀ j ∈ st.labels.getD v {}, ∀ m s d,
        c.table.nodes.getD j .top = .max m s d →
        (∀ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList →
          s ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList →
          hasPosNom c st u ∧
          (∃ j0 ∈ st.labels.getD v {}, ∃ a0, c.table.nodes.getD j0 .top = .atom (.nom a0 true) ∧
            st.nodeOf[j0]? = some v) ∧
          (∀ jn ∈ st.labels.getD v {}, ∀ a r, c.table.nodes.getD jn .top = .atom (.nom a true) →
            st.nodeOf[jn]? = some r → v ≤ r) ∧
          ∃ e' ∈ (st.out.getD v #[]).toList,
            s ∈ (c.index.superRoles.getD e'.role #[]).toList ∧
            (e'.target = u ∨
              ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
                jn ∈ st.labels.getD e'.target {})) ∧
        (∀ ρ ∈ st.loops.getD v {}, s ∉ (c.index.superRoles.getD ρ #[]).toList) ∧
        (st.out.getD v #[]).foldl
          (fun acc e => if (c.index.superRoles.getD e.role #[]).contains s then acc + e.count else acc) 0 ≤ m) ∧
    (∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a false) →
      ∃ jpos r, c.table.lookup (.nom a true) = some jpos ∧ st.nodeOf[jpos]? = some r ∧ ActiveNode st crit r) ∧
    (∀ v, ActiveNode st crit v → ∀ e ∈ (st.out.getD v #[]).toList,
      hasPosNom c st e.target → e.count ≤ 1) := by
  unfold certNominals at h
  dsimp only at h
  have hvOk : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := allRange_sound h v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv j hj a hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1
    cases hno : st.nodeOf[j]? with
    | none => rw [hno] at h1; cases h1
    | some r =>
      rw [hno] at h1
      obtain ⟨hrActB, heqOr⟩ := Bool.and_eq_true_iff.mp h1
      have hrAct := isActive_iff.mp hrActB
      refine ⟨r, rfl, hrAct, fun k => ?_⟩
      rcases Bool.or_eq_true_iff.mp heqOr with hrv | hsub
      · have hEq : r = v := beq_iff_eq.mp hrv; subst hEq; exact Iff.rfl
      · obtain ⟨hvr, hrv⟩ := Bool.and_eq_true_iff.mp hsub
        exact ⟨fun hk => Std.HashSet.contains_iff_mem.mp (array_all_sound hvr k ((hll v hv k).mpr hk)),
               fun hk => Std.HashSet.contains_iff_mem.mp (array_all_sound hrv k ((hll r hrAct k).mpr hk))⟩
  · intro v hv hnom j hj m s d hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    have hnomB := (hasPosNomArr_iff c (hll v hv)).mpr hnom
    rw [hnd] at h1
    simp only [hnomB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    refine ⟨fun ρ u hin hs => ?_, fun ρ hlo hs => ?_, decide_eq_true_eq.mp h1.2⟩
    · have h2 := array_all_sound h1.1.1 (ρ, u) hin
      have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hs)
      rw [hc] at h2; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      obtain ⟨⟨⟨⟨hselfAny, hselfAll⟩, huActB⟩, huNomB⟩, houtAny⟩ := h2
      have huAct := isActive_iff.mp huActB
      refine ⟨(hasPosNomArr_iff c (hll u huAct)).mp huNomB, ?_, ?_, ?_⟩
      · obtain ⟨i, hi, h0Ok⟩ := Array.any_eq_true.mp hselfAny
        let j0 := (st.labelList.getD v #[])[i]
        have hj0 : j0 ∈ st.labels.getD v {} := (hll v hv j0).mp (Array.getElem_mem_toList hi)
        cases hnd0 : c.table.nodes.getD j0 .top with
        | atom c0 =>
          rw [hnd0] at h0Ok
          cases c0 with
          | nom a0 pol =>
            cases pol with
            | true => exact ⟨j0, hj0, a0, hnd0, beq_iff_eq.mp h0Ok⟩
            | false => cases h0Ok
          | _ => cases h0Ok
        | _ => rw [hnd0] at h0Ok; cases h0Ok
      · intro jn hjn a r hndN hnoN
        have h3 := array_all_sound hselfAll jn ((hll v hv jn).mpr hjn)
        rw [hndN, hnoN] at h3
        exact decide_eq_true_eq.mp h3
      · obtain ⟨i, hi, he'Ok⟩ := Array.any_eq_true.mp houtAny
        obtain ⟨hs', ht'⟩ := Bool.and_eq_true_iff.mp he'Ok
        refine ⟨(st.out.getD v #[])[i], Array.getElem_mem_toList hi,
          Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hs'), ?_⟩
        rcases Bool.or_eq_true_iff.mp ht' with heq | hany
        · exact .inl (beq_iff_eq.mp heq)
        · obtain ⟨k, hk, hknOk⟩ := Array.any_eq_true.mp hany
          let jn := (st.labelList.getD u #[])[k]
          have hjnU : jn ∈ st.labels.getD u {} := (hll u huAct jn).mp (Array.getElem_mem_toList hk)
          cases hndN : c.table.nodes.getD jn .top with
          | atom c0 =>
            rw [hndN] at hknOk
            cases c0 with
            | nom a pol =>
              cases pol with
              | true => exact .inr ⟨jn, hjnU, a, hndN, Std.HashSet.contains_iff_mem.mp hknOk⟩
              | false => cases hknOk
            | _ => cases hknOk
          | _ => rw [hndN] at hknOk; cases hknOk
    · have h2 := allHashSet_sound h1.1.2 ρ hlo
      have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hs)
      rw [hc] at h2; cases h2
  · intro v hv j hj a hnd
    have h1 := array_all_sound (hvOk v hv).1 j ((hll v hv j).mpr hj)
    rw [hnd] at h1; dsimp only at h1
    cases hlk : c.table.lookup (.nom a true) with
    | none => rw [hlk] at h1; cases h1
    | some jpos =>
      rw [hlk] at h1; dsimp only at h1
      cases hno : st.nodeOf[jpos]? with
      | none => rw [hno] at h1; cases h1
      | some r =>
        rw [hno] at h1; dsimp only at h1
        exact ⟨jpos, r, rfl, hno, isActive_iff.mp h1⟩
  · intro v hv e he hnom
    have h1 := array_all_sound (hvOk v hv).2 e he
    have hnomB := (hasPosNomArr_iff c (hll e.target (hactOut v hv e he))).mpr hnom
    rw [hnomB] at h1; simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    exact h1

/-- Sub-checker 6: `dataCSPClosed` and `dataAnteClosed`. -/
private def certData (c : CoreTBox p) (st : State) (crit : Array Bool)
    (posSet : Std.HashSet Nat) : Bool :=
  let t := c.table
  let dataAnte : Array Nat := posSet.fold (init := #[]) fun acc k =>
    if decide (k < t.concepts.size) && isDataConcept (c.concept k) then acc.push k else acc
  let dataAnteOk := allHashSet posSet fun k =>
    !(decide (k < t.concepts.size) && isDataConcept (c.concept k)) || dataAnte.contains k
  dataAnteOk &&
  allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let ds := nodeData t st v
      if ds.isEmpty then true
      else
        let csp := mkSubjectsDataCSP p [(0, ds)] []
        let lab := st.labels.getD v {}
        let solO := solveDataCSP csp
        let sol := solO.getD []
        csp.isSROIQD && solO.isSome &&
        dataAnte.all fun k =>
          lab.contains k || dataSolRefutes (c.concept k) sol ||
          ds.all fun d =>
            match dataLower d with
            | none => true
            | some low => dataImplies p low (c.concept k) == some false

private theorem certData_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {posSet : Std.HashSet Nat} (hpos : checkPosSetClosed c posSet = true)
    (h : certData c st crit posSet = true) :
    (∀ v, ActiveNode st crit v → nodeData c.table st v ≠ [] →
      (mkSubjectsDataCSP p [(0, nodeData c.table st v)] []).isSROIQD = true ∧
      (solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).isSome = true) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.concepts.size →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      isDataConcept (c.concept k) = true → k ∉ st.labels.getD v {} →
      (∀ d ∈ nodeData c.table st v, ∀ low, dataLower d = some low →
        dataImplies p low (c.concept k) = some false) ∨
      dataSolRefutes (c.concept k)
        ((solveDataCSP (mkSubjectsDataCSP p [(0, nodeData c.table st v)] [])).getD []) = true) := by
  unfold certData at h
  dsimp only at h
  obtain ⟨hdaOk, hnodes⟩ := Bool.and_eq_true_iff.mp h
  have hvOk : ∀ v, ActiveNode st crit v → nodeData c.table st v ≠ [] → _ := fun v hv hne => by
    have h1 := allRange_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    have hneB : (nodeData c.table st v).isEmpty = false := by
      cases hds : nodeData c.table st v with
      | nil => exact absurd hds hne
      | cons _ _ => rfl
    rw [hact, Bool.not_true, ite_eq_right (by decide), hneB, ite_eq_right (by decide)] at h1
    exact Bool.and_eq_true_iff.mp h1
  refine ⟨fun v hv hne => Bool.and_eq_true_iff.mp (hvOk v hv hne).1,
    fun v hv k hklt hpt hdata hkNot => ?_⟩
  by_cases hne : nodeData c.table st v = []
  · exact .inl fun d hd => by rw [hne] at hd; simp at hd
  have hkPos : k ∈ posSet := mem_posSet_of_tbox_posSubterm c hpos hpt
  have hkIn := mem_of_contains_array (by
    have h1 := allHashSet_sound hdaOk k hkPos
    simp only [hklt, decide_true, hdata, Bool.and_self, Bool.not_true, Bool.false_or] at h1
    exact h1)
  have h2 := array_all_sound (hvOk v hv hne).2 k hkIn
  have hnotB : (st.labels.getD v {}).contains k = false := by
    cases hc : (st.labels.getD v {}).contains k with
    | false => rfl
    | true => exact absurd (Std.HashSet.contains_iff_mem.mp hc) hkNot
  rw [hnotB, Bool.false_or] at h2
  rcases Bool.or_eq_true_iff.mp h2 with hsr | hall
  · exact .inr hsr
  · refine .inl fun d hd low hlow => ?_
    have h3 := List.all_eq_true.mp hall d hd
    rw [hlow] at h3; dsimp only at h3
    exact beq_iff_eq.mp h3

/-- Untrusted backward-BFS witness for verifying `AutoExistClosed` over chain-affected
    antecedent existentials using exact nominal-collapsed graph steps. -/
private structure ChainExistWitness where
  reachByRole : Std.HashMap Nat (Std.HashSet Nat)
  accStatesForFiller : Std.HashMap Nat (Array Nat)
  revStepMap : Array (Std.HashMap Nat (Array Nat))
  witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat)
  initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat)

private def buildChainExistWitness (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (chainExistTriples : Array (Nat × Nat × Nat)) :
    ChainExistWitness := Id.run do
  let n := st.rep.size
  let canonOf (u : Nat) : Nat := nomTbl.canonArr.getD u u
  let mut reachByRole : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut accStatesForFiller : Std.HashMap Nat (Array Nat) := {}
  let mut initToChainAntesF : Std.HashMap (Nat × Nat) (Array Nat) := {}
  for (k, r, f) in chainExistTriples do
    let q0 := auto.init.getD r 0
    initToChainAntesF := initToChainAntesF.alter (q0, f) fun o => some ((o.getD #[]).push k)
    let rset ← match reachByRole[r]? with
      | some s => pure s
      | none =>
        let reach := autoReachableStates auto q0
        let mut s : Std.HashSet Nat := {}
        for q in reach do
          s := s.insert q
        reachByRole := reachByRole.insert r s
        pure s
    for q in rset do
      if auto.nullable.getD q false then
        accStatesForFiller := accStatesForFiller.alter f fun o =>
          let arr := o.getD #[]
          some (if arr.contains q then arr else arr.push q)
  let revStepMap := buildAutoRevStepMap auto
  let mut witnessedAt : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := {}
  let mut witQ : Array (Nat × Nat × Nat) := #[]
  for u in [0:n] do
    if !isActive st crit u || canonOf u != u then continue
    for f in st.labelList.getD u #[] do
      for q in accStatesForFiller.getD f #[] do
        if !(witnessedAt.getD (u, q) {}).contains f then
          witnessedAt := witnessedAt.alter (u, q) fun old => some ((old.getD {}).insert f)
          witQ := witQ.push (u, q, f)
  let mut wh := 0
  while wh < witQ.size do
    let (u', q', f) := witQ[wh]!
    wh := wh + 1
    let rmap := revStepMap.getD q' {}
    if rmap.isEmpty then continue
    for w in nomTbl.members.getD u' #[] do
      for (a, u) in st.inn.getD w #[] do
        if isActive st crit u && canonOf u == u then
          for q in rmap.getD a #[] do
            if !(witnessedAt.getD (u, q) {}).contains f then
              witnessedAt := witnessedAt.alter (u, q) fun old => some ((old.getD {}).insert f)
              witQ := witQ.push (u, q, f)
    for e in st.out.getD u' #[] do
      if isActive st crit e.target then
        let cu := canonOf e.target
        let a := ix.inverse.getD e.role e.role
        for q in rmap.getD a #[] do
          if !(witnessedAt.getD (cu, q) {}).contains f then
            witnessedAt := witnessedAt.alter (cu, q) fun old => some ((old.getD {}).insert f)
            witQ := witQ.push (cu, q, f)
    for a in st.loops.getD u' {} do
      for q in rmap.getD a #[] do
        if !(witnessedAt.getD (u', q) {}).contains f then
          witnessedAt := witnessedAt.alter (u', q) fun old => some ((old.getD {}).insert f)
          witQ := witQ.push (u', q, f)
  return { reachByRole, accStatesForFiller, revStepMap, witnessedAt, initToChainAntesF }

private def checkChainExistAuto (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (nomTbl : NomCanonTable) (chainExistTriples : Array (Nat × Nat × Nat)) : Bool :=
  if chainExistTriples.isEmpty then true
  else
    let n := st.rep.size
    let w := buildChainExistWitness ix st crit auto nomTbl chainExistTriples
    let reachOk := chainExistTriples.all fun krf =>
      let r := krf.2.1
      let q0 := auto.init.getD r 0
      let rset := w.reachByRole.getD r {}
      rset.contains q0 &&
      allHashSet rset fun q =>
        (auto.stepList.getD q #[]).all fun aq => rset.contains aq.2
    let accMapOk := chainExistTriples.all fun krf =>
      let r := krf.2.1
      let f := krf.2.2
      allHashSet (w.reachByRole.getD r {}) fun q =>
        !auto.nullable.getD q false || (w.accStatesForFiller.getD f #[]).contains q
    let initMapOk := chainExistTriples.all fun krf =>
      let q0 := auto.init.getD krf.2.1 0
      (w.initToChainAntesF.getD (q0, krf.2.2) #[]).contains krf.1
    let revStepOk := allRange auto.numStates fun q =>
      (auto.stepList.getD q #[]).all fun aq =>
        ((w.revStepMap.getD aq.2 {}).getD aq.1 #[]).contains q
    let witBaseOk := allRange n fun u =>
      if !isActive st crit u || nomTbl.canonArr.getD u u != u then true
      else
        (st.labelList.getD u #[]).all fun f =>
          (w.accStatesForFiller.getD f #[]).all fun q =>
            (w.witnessedAt.getD (u, q) {}).contains f
    let witStepOk := allHashMap w.witnessedAt fun uq fs =>
      allCanonRevGraphSteps ix st crit nomTbl uq.1 fun a u =>
        !(isActive st crit u && nomTbl.canonArr.getD u u == u) ||
        ((w.revStepMap.getD uq.2 {}).getD a #[]).all fun q =>
          let dst := w.witnessedAt.getD (u, q) {}
          allHashSet fs fun f => dst.contains f
    let witInitOk := allHashMap w.witnessedAt fun vq fs =>
      !isActive st crit vq.1 ||
      allHashSet fs fun f =>
        (w.initToChainAntesF.getD (vq.2, f) #[]).all (st.labels.getD vq.1 {}).contains
    reachOk && accMapOk && initMapOk && revStepOk && witBaseOk && witStepOk && witInitOk

private theorem checkChainExistAuto_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    {auto : RoleAuto} {nomTbl : NomCanonTable} {chainExistTriples : Array (Nat × Nat × Nat)}
    (hauto : RoleAutoCert c auto)
    (htbl : checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (h : checkChainExistAuto c.index st crit auto nomTbl chainExistTriples = true)
    {v k r f : Nat} (hv : ActiveNode st crit v) (hrlt : r < c.table.roles.size)
    (hmem : (k, r, f) ∈ chainExistTriples.toList)
    (hkNot : k ∉ st.labels.getD v {}) :
    AutoExistClosed c st crit auto v r f := by
  unfold checkChainExistAuto at h
  have hne : chainExistTriples.isEmpty = false := by
    cases hemp : chainExistTriples.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff.mp hemp] at hmem; simp at hmem
  rw [hne, ite_eq_right (by decide)] at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hreachOk, haccMapOk⟩, hinitMapOk⟩, hrevStepOk⟩, hwitBaseOk⟩,
    hwitStepOk⟩, hwitInitOk⟩
  have hcan := (checkNomCanonTable_sound c htbl).1
  let w := buildChainExistWitness c.index st crit auto nomTbl chainExistTriples
  let q0 := auto.init.getD r 0
  have hrTriple := Bool.and_eq_true_iff.mp (array_all_sound hreachOk (k, r, f) hmem)
  have hreach : ∀ q, AutoReach auto q0 q →
      q < auto.numStates ∧ q ∈ w.reachByRole.getD r {} := by
    intro q hqr
    induction hqr with
    | refl =>
      exact ⟨hauto.wf.initLt r hrlt, Std.HashSet.contains_iff_mem.mp hrTriple.1⟩
    | step _ hst ih =>
      obtain ⟨hq1lt, hq1Mem⟩ := ih
      obtain ⟨haMem, hq2lt⟩ := hauto.wf.stepMemList _ hq1lt _ _ hst
      have hq1All := allHashSet_sound hrTriple.2 _ hq1Mem
      exact ⟨hq2lt, Std.HashSet.contains_iff_mem.mp (array_all_sound hq1All (_, _) haMem)⟩
  have hinitK := mem_of_contains_array (array_all_sound hinitMapOk (k, r, f) hmem)
  refine ⟨fun u q => f ∈ w.witnessedAt.getD (u, q) {}, ?_, ?_, ?_⟩
  · -- ¬ B (canonNom v) q0
    intro hwt
    have hcvSpec := canonNom_spec_of_nomCoo c hll hcoo hv
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := allHashMap_sound hwitInitOk (canonNom c st crit v, q0) fs hget
    rw [isActive_iff.mpr hcvSpec.1, Bool.not_true, Bool.false_or] at h1
    have h2 := allHashSet_sound h1 f hfFs
    have hk := Std.HashSet.contains_iff_mem.mp (array_all_sound h2 k hinitK)
    exact hkNot ((hcvSpec.2.2.1 k).mpr hk)
  · -- nullable filler base
    intro u q hu huCan hqr hnull hfU
    have hqMem := (hreach q hqr).2
    have hacc1 := allHashSet_sound (array_all_sound haccMapOk (k, r, f) hmem) q hqMem
    rw [hnull, Bool.not_true, Bool.false_or] at hacc1
    have h1 := allRange_sound hwitBaseOk u hu.1
    rw [isActive_iff.mpr hu, hcan u hu, huCan] at h1
    simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := array_all_sound h1 f ((hll u hu f).mpr hfU)
    have h3 := array_all_sound h2 q (mem_of_contains_array hacc1)
    exact Std.HashSet.contains_iff_mem.mp h3
  · -- backward step
    intro u u' a q q' hu huCan _ _ hqr hrev hst hwt
    have hqlt := (hreach q hqr).1
    have haMem := (hauto.wf.stepMemList q hqlt a q' hst).1
    have hqRev := mem_of_contains_array (array_all_sound (allRange_sound hrevStepOk q hqlt) (a, q') haMem)
    obtain ⟨fs, hget, hfFs⟩ := mem_getD_hashMap_hashSet hwt
    have h1 := allCanonRevGraphSteps_sound c htbl (allHashMap_sound hwitStepOk (u', q') fs hget) hrev
    rw [isActive_iff.mpr hu, hcan u hu, huCan, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.false_or] at h1
    have h2 := array_all_sound h1 q hqRev
    exact Std.HashSet.contains_iff_mem.mp (allHashSet_sound h2 f hfFs)

/-- Sub-checker 7: all 6 TBox antecedent closure fields of `SatClosed` in O(|active| + |posSet| + |tbox|). -/
private def certTBox (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool)
    (posSet affSet : Std.HashSet Nat) (auto? : Option RoleAuto) (nomTbl : NomCanonTable) : Bool :=
  let t := c.table
  let toldMap : Std.HashMap Nat (Array Nat) :=
    c.tbox.foldl (init := {}) fun m e => mapPush m e.1 e.2
  let toldMapOk := c.tbox.all fun e => (toldMap.getD e.1 #[]).contains e.2
  let (conjByL, disjByArg, existByRole, chainExistTriples) :=
    posSet.fold (init := (({} : Std.HashMap Nat (Array (Nat × Nat))),
        ({} : Std.HashMap Nat (Array Nat)), ({} : Std.HashMap Nat (Array (Nat × Nat))),
        (#[] : Array (Nat × Nat × Nat))))
      fun (cM, dM, eM, chE) k =>
        if k < t.nodes.size then
          match t.nodes.getD k .top with
          | .conj l r => (mapPush cM l (r, k), dM, eM, chE)
          | .disj l r => (cM, mapPush (mapPush dM l k) r k, eM, chE)
          | .some r f | .min 1 r f =>
            (cM, dM, mapPush eM r (f, k), if affSet.contains r then chE.push (k, r, f) else chE)
          | _ => (cM, dM, eM, chE)
        else (cM, dM, eM, chE)
  let conjSet := mapArrSet conjByL
  let disjSet := mapArrSet disjByArg
  let existSet := mapArrSet existByRole
  let posMapsOk := allHashSet posSet fun k =>
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjSet.contains (l, (r, k))
      | .disj l r => disjSet.contains (l, k) && disjSet.contains (r, k)
      | .some r f | .min 1 r f =>
        existSet.contains (r, (f, k)) && (!affSet.contains r || chainExistTriples.contains (k, r, f))
      | .atom (.nom _ true) =>
        match st.nodeOf[k]? with | some r => isActive st crit r | none => false
      | _ => true
    else true
  let selfByRole : Std.HashMap Nat (Array Nat) := Id.run do
    let mut m : Std.HashMap Nat (Array Nat) := {}
    for k in [0:t.nodes.size] do
      if let .atom (.self r true) := t.nodes.getD k .top then
        if let some ρ := t.lookupRole r then m := mapPush m ρ k
    return m
  let selfMapOk := allRange t.nodes.size fun k =>
    match t.nodes.getD k .top with
    | .atom (.self r true) =>
      match t.lookupRole r with | some ρ => (selfByRole.getD ρ #[]).contains k | none => true
    | _ => true
  let chainAutoOk := match auto? with
    | some auto => checkChainExistAuto ix st crit auto nomTbl chainExistTriples
    | none => true
  let nodesOk := allRange st.rep.size fun v =>
    if !isActive st crit v then true
    else
      let lab := st.labels.getD v {}
      let ll := st.labelList.getD v #[]
      let edges := st.out.getD v #[]
      let inc := st.inn.getD v #[]
      let loops := st.loops.getD v {}
      let lblRules := ll.all fun a =>
        (toldMap.getD a #[]).all lab.contains &&
        (conjByL.getD a #[]).all (fun rk => !lab.contains rk.1 || lab.contains rk.2) &&
        (disjByArg.getD a #[]).all lab.contains
      let loopRules := allHashSet loops fun ρ =>
        (selfByRole.getD ρ #[]).all lab.contains &&
        (ix.superRoles.getD ρ #[]).all fun r =>
          (existByRole.getD r #[]).all fun fk => !lab.contains fk.1 || lab.contains fk.2
      let outRules := edges.all fun e =>
        let lw := st.labels.getD e.target {}
        (ix.superRoles.getD e.role #[]).all fun r =>
          (existByRole.getD r #[]).all fun fk => !lw.contains fk.1 || lab.contains fk.2
      let innRules := inc.all fun p =>
        let lu := st.labels.getD p.2 {}
        (ix.superRoles.getD (ix.inverse.getD p.1 p.1) #[]).all fun r =>
          affSet.contains r ||
          (existByRole.getD r #[]).all fun fk => !lu.contains fk.1 || lab.contains fk.2
      let chainRules := match auto? with
        | some _ => true
        | none =>
          (edges.isEmpty && inc.isEmpty && loops.isEmpty) ||
          chainExistTriples.all fun krf => lab.contains krf.1
      lblRules && loopRules && outRules && innRules && chainRules
  toldMapOk && posMapsOk && selfMapOk && chainAutoOk && nodesOk

private theorem certTBox_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool} {posSet affSet : Std.HashSet Nat} {auto? : Option RoleAuto}
    {nomTbl : NomCanonTable}
    (hpos : checkPosSetClosed c posSet = true)
    (haff : checkAffSetClosed c c.index affSet = true)
    (hauto : ∀ a, auto? = some a → RoleAutoCert c a)
    (hnomTbl : ∀ a, auto? = some a → checkNomCanonTable c st crit nomTbl = true)
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (hcoo : ∀ v, ActiveNode st crit v → ∀ j ∈ st.labels.getD v {}, ∀ a,
      c.table.nodes.getD j .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[j]? = some r ∧ ActiveNode st crit r ∧
        (∀ k, k ∈ st.labels.getD v {} ↔ k ∈ st.labels.getD r {}))
    (h : certTBox c c.index st crit posSet affSet auto? nomTbl = true) :
    (∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList, e.1 ∈ st.labels.getD v {} → e.2 ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ l r, c.table.nodes.getD k .top = .conj l r →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      l ∈ st.labels.getD v {} → r ∈ st.labels.getD v {} → k ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ l r, c.table.nodes.getD k .top = .disj l r →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      (l ∈ st.labels.getD v {} ∨ r ∈ st.labels.getD v {}) → k ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ r f, (c.table.nodes.getD k .top = .some r f ∨ c.table.nodes.getD k .top = .min 1 r f) →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      ((∃ ρ ∈ st.loops.getD v {}, r ∈ (c.index.superRoles.getD ρ #[]).toList ∧ f ∈ st.labels.getD v {}) ∨
       (∃ e ∈ (st.out.getD v #[]).toList, r ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∨
       ((∃ ρ u, (ρ, u) ∈ (st.inn.getD v #[]).toList ∧
           r ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList ∧
           f ∈ st.labels.getD u {}) ∧
         ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f) ∨
       (AffectedRole p (c.role r) ∧
         (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) ∧
         ¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f)) →
      k ∈ st.labels.getD v {}) ∧
    (∀ v, ActiveNode st crit v → ∀ k, k < c.table.nodes.size →
      ∀ r, c.table.nodes.getD k .top = .atom (.self r true) →
      ∀ ρ, c.table.lookupRole r = some ρ → ρ ∈ st.loops.getD v {} → k ∈ st.labels.getD v {}) ∧
    (∀ k, k < c.table.nodes.size →
      (∃ e ∈ c.tbox.toList, PosSubterm c.table e.1 k) →
      ∀ a, c.table.nodes.getD k .top = .atom (.nom a true) →
      ∃ r, st.nodeOf[k]? = some r ∧ ActiveNode st crit r) := by
  unfold certTBox at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨htoldOk, hposOk⟩, hselfOk⟩, hchainAutoOk⟩, hnodes⟩
  generalize hmapsEq : posSet.fold (init := (({} : Std.HashMap Nat (Array (Nat × Nat))),
      ({} : Std.HashMap Nat (Array Nat)), ({} : Std.HashMap Nat (Array (Nat × Nat))),
      (#[] : Array (Nat × Nat × Nat))))
    (fun (cM, dM, eM, chE) k =>
      if k < c.table.nodes.size then
        match c.table.nodes.getD k .top with
        | .conj l r => (mapPush cM l (r, k), dM, eM, chE)
        | .disj l r => (cM, mapPush (mapPush dM l k) r k, eM, chE)
        | .some r f | .min 1 r f =>
          (cM, dM, mapPush eM r (f, k), if affSet.contains r then chE.push (k, r, f) else chE)
        | _ => (cM, dM, eM, chE)
      else (cM, dM, eM, chE)) = maps at hposOk hchainAutoOk hnodes
  have hvOk : ∀ v, ActiveNode st crit v → _ := fun v hv => by
    have h1 := allRange_sound hnodes v hv.1
    have hact : isActive st crit v = true := isActive_iff.mpr hv
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- tboxTold
    intro v hv e he he1
    have h1 := array_all_sound (hvOk v hv).1.1.1.1 e.1 ((hll v hv e.1).mpr he1)
    simp only [Bool.and_eq_true] at h1
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.1.1 e.2 (mem_of_contains_array (array_all_sound htoldOk e he)))
  · -- tboxConj
    intro v hv k hklt l r hnd hpt hl hr
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    simp only [hklt, ↓reduceIte, hnd] at hpm
    have h1 := array_all_sound (hvOk v hv).1.1.1.1 l ((hll v hv l).mpr hl)
    simp only [Bool.and_eq_true] at h1
    have h2 := array_all_sound h1.1.2 (r, k) (mapArrSet_sound hpm)
    rw [Std.HashSet.contains_iff_mem.mpr hr] at h2
    simp only [Bool.not_true, Bool.false_or] at h2
    exact Std.HashSet.contains_iff_mem.mp h2
  · -- tboxDisj
    intro v hv k hklt l r hnd hpt hlr
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm
    rcases hlr with hl | hr
    · have h1 := array_all_sound (hvOk v hv).1.1.1.1 l ((hll v hv l).mpr hl)
      simp only [Bool.and_eq_true] at h1
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mapArrSet_sound hpm.1))
    · have h1 := array_all_sound (hvOk v hv).1.1.1.1 r ((hll v hv r).mpr hr)
      simp only [Bool.and_eq_true] at h1
      exact Std.HashSet.contains_iff_mem.mp (array_all_sound h1.2 k (mapArrSet_sound hpm.2))
  · -- tboxExist
    intro v hv k hklt r f hnd hpt hcase
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    have hpm' : (mapArrSet maps.2.2.1).contains (r, (f, k)) = true ∧
        (!affSet.contains r || maps.2.2.2.contains (k, r, f)) = true := by
      rcases hnd with hnd | hnd <;> (simp only [hklt, ↓reduceIte, hnd, Bool.and_eq_true] at hpm; exact hpm)
    have hfkMem := mapArrSet_sound hpm'.1
    have hrlt : r < c.table.roles.size := by
      have hok := c.wf.nodes k hklt
      have hget : c.table.nodes[k]? = some (c.table.nodes.getD k .top) := by
        simp [Array.getD_eq_getD_getElem?, hklt]
      unfold Table.NodeOK at hok; rw [hget] at hok
      cases hck : c.table.concepts[k]? with
      | none =>
        rcases hnd with hnd | hnd <;> (rw [hnd, hck] at hok; exact absurd hok id)
      | some _ =>
        rcases hnd with hnd | hnd
        · rw [hnd, hck] at hok; obtain ⟨_, _, _, hrr, _, _⟩ := hok; exact Table.lt_of_getElem? hrr
        · rw [hnd, hck] at hok; obtain ⟨_, _, _, hrr, _, _⟩ := hok; exact Table.lt_of_getElem? hrr
    have hchainClose : affSet.contains r = true →
        (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) →
        (¬ ∃ auto, RoleAutoCert c auto ∧ AutoExistClosed c st crit auto v r f) →
        k ∈ st.labels.getD v {} := by
      intro hrAff hinc hnoAuto
      have hkCh := hpm'.2
      rw [hrAff] at hkCh; simp only [Bool.not_true, Bool.false_or] at hkCh
      have hkrfMem := mem_of_contains_array hkCh
      cases hautoEq : auto? with
      | some auto =>
        rw [hautoEq] at hchainAutoOk; dsimp only at hchainAutoOk
        exact Classical.byContradiction fun hkNot =>
          hnoAuto ⟨auto, hauto auto hautoEq,
            checkChainExistAuto_sound c (hauto auto hautoEq) (hnomTbl auto hautoEq) hll hcoo
              hchainAutoOk hv hrlt hkrfMem hkNot⟩
      | none =>
        have hcr := (hvOk v hv).2
        rw [hautoEq] at hcr; dsimp only at hcr
        have hne : ((st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty) = false := by
          cases h1 : (st.out.getD v #[]).isEmpty && (st.inn.getD v #[]).isEmpty && (st.loops.getD v {}).isEmpty with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true] at h1
            rcases hinc with ho | hi | ⟨ρ, hlo⟩
            · exact absurd (Array.isEmpty_iff.mp h1.1.1) ho
            · exact absurd (Array.isEmpty_iff.mp h1.1.2) hi
            · exact absurd hlo (not_mem_of_hashSet_isEmpty h1.2 ρ)
        rw [hne, Bool.false_or] at hcr
        exact Std.HashSet.contains_iff_mem.mp (array_all_sound hcr (k, r, f) hkrfMem)
    rcases hcase with ⟨ρ, hlo, hsup, hf⟩ | ⟨e, he, hsup, hf⟩ | ⟨⟨ρ, u, hin, hsup, hf⟩, hnoAuto⟩ | ⟨haffR, hinc, hnoAuto⟩
    · have h1 := allHashSet_sound (hvOk v hv).1.1.1.2 ρ hlo
      have h2 := array_all_sound (array_all_sound (Bool.and_eq_true_iff.mp h1).2 r hsup) (f, k) hfkMem
      rw [Std.HashSet.contains_iff_mem.mpr hf] at h2
      simp only [Bool.not_true, Bool.false_or] at h2
      exact Std.HashSet.contains_iff_mem.mp h2
    · have h1 := array_all_sound (hvOk v hv).1.1.2 e he
      have h2 := array_all_sound (array_all_sound h1 r hsup) (f, k) hfkMem
      rw [Std.HashSet.contains_iff_mem.mpr hf] at h2
      simp only [Bool.not_true, Bool.false_or] at h2
      exact Std.HashSet.contains_iff_mem.mp h2
    · cases hrAff : affSet.contains r with
      | false =>
        have h1 := array_all_sound (array_all_sound (hvOk v hv).1.2 (ρ, u) hin) r hsup
        rw [hrAff, Bool.false_or] at h1
        have h2 := array_all_sound h1 (f, k) hfkMem
        rw [Std.HashSet.contains_iff_mem.mpr hf] at h2
        simp only [Bool.not_true, Bool.false_or] at h2
        exact Std.HashSet.contains_iff_mem.mp h2
      | true =>
        exact hchainClose hrAff (.inr (.inl fun hemp => by rw [hemp] at hin; simp at hin)) hnoAuto
    · have hrAff : affSet.contains r = true :=
        Std.HashSet.contains_iff_mem.mpr (mem_affSet_of_affected c hcore haff hrlt haffR)
      exact hchainClose hrAff hinc hnoAuto
  · -- tboxSelf
    intro v hv k hklt r hnd ρ hlk hlo
    have hsm := allRange_sound hselfOk k hklt
    rw [hnd] at hsm; dsimp only at hsm
    rw [hlk] at hsm; dsimp only at hsm
    have h1 := allHashSet_sound (hvOk v hv).1.1.1.2 ρ hlo
    exact Std.HashSet.contains_iff_mem.mp (array_all_sound (Bool.and_eq_true_iff.mp h1).1 k (mem_of_contains_array hsm))
  · -- tboxNomSeeded
    intro k hklt hpt a hnd
    have hkPos := mem_posSet_of_tbox_posSubterm c hpos hpt
    have hpm := allHashSet_sound hposOk k hkPos
    simp only [hklt, ↓reduceIte, hnd] at hpm
    cases hno : st.nodeOf[k]? with
    | none => rw [hno] at hpm; cases hpm
    | some r =>
      rw [hno] at hpm
      exact ⟨r, rfl, isActive_iff.mp hpm⟩

/-- Sub-checker 8: ABox consistency & assertion closure (`aboxLabels`, `aboxDiffInds`, `aboxNegObj`). -/
private def certABox (c : CoreTBox p) (ix : CoreTBox.Index) (st : State) (crit : Array Bool) : Bool :=
  let t := c.table
  let labelsOk := (aboxSeeds p).labels.all fun ac =>
    match t.lookup (.nom ac.1 true), t.lookup ac.2 with
    | some j, some l =>
      match st.nodeOf[j]? with
      | some v => isActive st crit v && (st.labels.getD v {}).contains l
      | none => false
    | _, _ => false
  let diffOk := p.diffInds.all fun ab =>
    match t.lookup (.nom ab.1 true), t.lookup (.nom ab.2 true) with
    | some ja, some jb =>
      match st.nodeOf[ja]?, st.nodeOf[jb]? with
      | some va, some vb =>
        isActive st crit va && isActive st crit vb && !(st.labels.getD va {}).contains jb
      | _, _ => false
    | _, _ => false
  let negObjOk := p.negObjAssertions.isEmpty ||
    (p.chains.isEmpty && p.negObjAssertions.all fun rab =>
      match t.lookup (.nom rab.2.1 true), t.lookup (.nom rab.2.2 true), t.lookupRole (rab.1, false) with
      | some ja, some jb, some ρ =>
        match st.nodeOf[ja]?, st.nodeOf[jb]? with
        | some va, some vb =>
          let invρ := ix.inverse.getD ρ ρ
          isActive st crit va && isActive st crit vb &&
          allHashMap st.nodeOf fun _ u =>
            if !isActive st crit u then true
            else
              let lu := st.labels.getD u {}
              let edges := st.out.getD u #[]
              (!lu.contains ja ||
                (!((st.loops.getD u {}).contains ρ && lu.contains jb) &&
                 edges.all fun e =>
                   !((ix.superRoles.getD e.role #[]).contains ρ && (st.labels.getD e.target {}).contains jb))) &&
              (!lu.contains jb ||
                edges.all fun e =>
                  !((ix.superRoles.getD e.role #[]).contains invρ && (st.labels.getD e.target {}).contains ja))
        | _, _ => false
      | _, _, _ => false)
  labelsOk && diffOk && negObjOk

private theorem certABox_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (h : certABox c c.index st crit = true) :
    (∀ ac ∈ (aboxSeeds p).labels,
      ∃ j v l, c.table.lookup (.nom ac.1 true) = some j ∧ st.nodeOf[j]? = some v ∧
        ActiveNode st crit v ∧ c.table.lookup ac.2 = some l ∧ l ∈ st.labels.getD v {}) ∧
    (∀ ab ∈ p.diffInds,
      ∃ ja va jb vb,
        c.table.lookup (.nom ab.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
        c.table.lookup (.nom ab.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
        jb ∉ st.labels.getD va {}) ∧
    (∀ rab ∈ p.negObjAssertions,
      p.chains = [] ∧
      ∃ ja va jb vb ρ,
        c.table.lookup (.nom rab.2.1 true) = some ja ∧ st.nodeOf[ja]? = some va ∧ ActiveNode st crit va ∧
        c.table.lookup (.nom rab.2.2 true) = some jb ∧ st.nodeOf[jb]? = some vb ∧ ActiveNode st crit vb ∧
        c.table.lookupRole (rab.1, false) = some ρ ∧
        (∀ (jc u : Nat), st.nodeOf[jc]? = some u → ActiveNode st crit u → ja ∈ st.labels.getD u {} →
          ¬ (ρ ∈ st.loops.getD u {} ∧ jb ∈ st.labels.getD u {}) ∧
          ∀ e ∈ (st.out.getD u #[]).toList,
            ¬ (ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ jb ∈ st.labels.getD e.target {})) ∧
        (∀ (jd u : Nat), st.nodeOf[jd]? = some u → ActiveNode st crit u → jb ∈ st.labels.getD u {} →
          ∀ e ∈ (st.out.getD u #[]).toList,
            ¬ (c.index.inverse.getD ρ ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧
               ja ∈ st.labels.getD e.target {}))) := by
  unfold certABox at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hlbl, hdiff⟩, hneg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ac hac
    have h1 := List.all_eq_true.mp hlbl ac hac
    cases hlk1 : c.table.lookup (.nom ac.1 true) with
    | none => rw [hlk1] at h1; cases h1
    | some j =>
      cases hlk2 : c.table.lookup ac.2 with
      | none => rw [hlk1, hlk2] at h1; cases h1
      | some l =>
        rw [hlk1, hlk2] at h1; dsimp only at h1
        cases hno : st.nodeOf[j]? with
        | none => rw [hno] at h1; cases h1
        | some v =>
          rw [hno] at h1; dsimp only at h1
          obtain ⟨hvAct, hl⟩ := Bool.and_eq_true_iff.mp h1
          exact ⟨j, v, l, rfl, hno, isActive_iff.mp hvAct, rfl, Std.HashSet.contains_iff_mem.mp hl⟩
  · intro ab hab
    have h1 := List.all_eq_true.mp hdiff ab hab
    cases hlka : c.table.lookup (.nom ab.1 true) with
    | none => rw [hlka] at h1; cases h1
    | some ja =>
      cases hlkb : c.table.lookup (.nom ab.2 true) with
      | none => rw [hlka, hlkb] at h1; cases h1
      | some jb =>
        rw [hlka, hlkb] at h1; dsimp only at h1
        cases hnoa : st.nodeOf[ja]? with
        | none => rw [hnoa] at h1; cases h1
        | some va =>
          cases hnob : st.nodeOf[jb]? with
          | none => rw [hnoa, hnob] at h1; cases h1
          | some vb =>
            rw [hnoa, hnob] at h1; dsimp only at h1
            simp only [Bool.and_eq_true] at h1
            exact ⟨ja, va, jb, vb, rfl, hnoa, isActive_iff.mp h1.1.1, rfl, hnob, isActive_iff.mp h1.1.2,
              fun hmem => by rw [Std.HashSet.contains_iff_mem.mpr hmem] at h1; simp at h1⟩
  · intro rab hrab
    rcases Bool.or_eq_true_iff.mp hneg with hemp | hrest
    · rw [List.isEmpty_iff.mp hemp] at hrab; simp at hrab
    · obtain ⟨hch, hall⟩ := Bool.and_eq_true_iff.mp hrest
      refine ⟨List.isEmpty_iff.mp hch, ?_⟩
      have h1 := List.all_eq_true.mp hall rab hrab
      cases hlka : c.table.lookup (.nom rab.2.1 true) with
      | none => rw [hlka] at h1; cases h1
      | some ja =>
        cases hlkb : c.table.lookup (.nom rab.2.2 true) with
        | none => rw [hlka, hlkb] at h1; cases h1
        | some jb =>
          cases hlkρ : c.table.lookupRole (rab.1, false) with
          | none => rw [hlka, hlkb, hlkρ] at h1; cases h1
          | some ρ =>
            rw [hlka, hlkb, hlkρ] at h1; dsimp only at h1
            cases hnoa : st.nodeOf[ja]? with
            | none => rw [hnoa] at h1; cases h1
            | some va =>
              cases hnob : st.nodeOf[jb]? with
              | none => rw [hnoa, hnob] at h1; cases h1
              | some vb =>
                rw [hnoa, hnob] at h1; dsimp only at h1
                simp only [Bool.and_eq_true] at h1
                refine ⟨ja, va, jb, vb, ρ, rfl, hnoa, isActive_iff.mp h1.1.1,
                  rfl, hnob, isActive_iff.mp h1.1.2, rfl, ?_, ?_⟩
                · intro jc u hnou huAct hja
                  have h2 := allHashMap_sound h1.2 jc u hnou
                  have huB := isActive_iff.mpr huAct
                  simp only [huB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
                  have h2a := h2.1
                  rw [Std.HashSet.contains_iff_mem.mpr hja] at h2a
                  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2a
                  refine ⟨fun ⟨hlo, hjb⟩ => by
                    rw [Std.HashSet.contains_iff_mem.mpr hlo, Std.HashSet.contains_iff_mem.mpr hjb] at h2a
                    simp at h2a,
                    fun e he ⟨hsup, hjb⟩ => by
                      have h3 := array_all_sound h2a.2 e he
                      have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
                      rw [hc, Std.HashSet.contains_iff_mem.mpr hjb] at h3; cases h3⟩
                · intro jd u hnou huAct hjb e he ⟨hsup, hja⟩
                  have h2 := allHashMap_sound h1.2 jd u hnou
                  have huB := isActive_iff.mpr huAct
                  simp only [huB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
                  have h2b := h2.2
                  rw [Std.HashSet.contains_iff_mem.mpr hjb] at h2b
                  simp only [Bool.not_true, Bool.false_or] at h2b
                  have h3 := array_all_sound h2b e he
                  have hc := Array.contains_iff_mem.mpr (Array.mem_def.mpr hsup)
                  rw [hc, Std.HashSet.contains_iff_mem.mpr hja] at h3; cases h3

/-- Check whether a conjunction antecedent `k` is refuted at `st.labels[v]` (either by an absent
    positive sub-conjunct or by a sub-conjunct whose dual is present in `st.labels[v]`). -/
private def conjRefutedBool (c : CoreTBox p) (st : State) (v : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) &&
       !isUnsupportedAntecedent c.table (k + 1) k &&
       !(st.labels.getD v {}).contains k then true
    else if (match c.table.lookup (c.concept k).dual with
        | some nk => (st.labels.getD v {}).contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedBool c st v fuel l || conjRefutedBool c st v fuel r
      | _ => false
    else false

private theorem conjRefutedBool_sound (c : CoreTBox p) {st : State} {v fuel k : Nat}
    (h : conjRefutedBool c st v fuel k = true) : ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedBool at h
    by_cases h1 : (decide (k < c.table.concepts.size) &&
        !isUnsupportedAntecedent c.table (k + 1) k &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact .posAbsent h1.1.1 h1.1.2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [ite_eq_right h1] at h
      by_cases hdual : (match c.table.lookup (c.concept k).dual with
          | some nk => (st.labels.getD v {}).contains nk
          | none => false) = true
      · cases hlk : c.table.lookup (c.concept k).dual with
        | none => rw [hlk] at hdual; cases hdual
        | some nk =>
          rw [hlk] at hdual
          have hsp := Table.lookup_spec hlk
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hdual)
      · rw [ite_eq_right hdual] at h
        by_cases hkN : k < c.table.nodes.size
        · rw [ite_eq_left hkN] at h
          cases hnd : c.table.nodes.getD k .top with
          | conj l r =>
            rw [hnd] at h; dsimp only at h
            rcases Bool.or_eq_true_iff.mp h with hl | hr
            · exact .conjL hkN hnd (ih hl)
            · exact .conjR hkN hnd (ih hr)
          | _ => rw [hnd] at h; cases h
        · rw [ite_eq_right hkN] at h; cases h

/-- `conjRefutedBool` with per-concept unsupported flags and dual ids precomputed. -/
private def conjRefutedBoolFast (c : CoreTBox p) (unsupArr : Array Bool)
    (dualArr : Array (Option Nat)) (lab : Std.HashSet Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) && !unsupArr.getD k true && !lab.contains k then true
    else if (match dualArr.getD k none with
        | some nk => lab.contains nk
        | none => false) then true
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r => conjRefutedBoolFast c unsupArr dualArr lab fuel l ||
          conjRefutedBoolFast c unsupArr dualArr lab fuel r
      | _ => false
    else false

private def mkUnsupArr (c : CoreTBox p) : Array Bool :=
  Array.ofFn (n := c.table.concepts.size) fun i => isUnsupportedAntecedent c.table (i.1 + 1) i.1

private def mkDualArr (c : CoreTBox p) : Array (Option Nat) :=
  Array.ofFn (n := c.table.concepts.size) fun i => c.table.lookup (c.concept i.1).dual

private theorem mkUnsupArr_getD (c : CoreTBox p) {k : Nat} (hk : k < c.table.concepts.size) :
    (mkUnsupArr c).getD k true = isUnsupportedAntecedent c.table (k + 1) k := by
  simp [mkUnsupArr, Array.getD_eq_getD_getElem?, hk]

private theorem mkDualArr_getD (c : CoreTBox p) {k nk : Nat}
    (h : (mkDualArr c).getD k none = some nk) :
    c.table.lookup (c.concept k).dual = some nk := by
  unfold mkDualArr at h
  by_cases hk : k < c.table.concepts.size
  · simpa [Array.getD_eq_getD_getElem?, hk] using h
  · simp [Array.getD_eq_getD_getElem?, hk] at h

private theorem conjRefutedBoolFast_sound (c : CoreTBox p) {st : State} {v fuel k : Nat}
    (h : conjRefutedBoolFast c (mkUnsupArr c) (mkDualArr c) (st.labels.getD v {}) fuel k = true) :
    ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjRefutedBoolFast at h
    by_cases h1 : (decide (k < c.table.concepts.size) && !(mkUnsupArr c).getD k true &&
        !(st.labels.getD v {}).contains k) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      have h2 := h1.1.2
      rw [mkUnsupArr_getD c h1.1.1] at h2
      exact .posAbsent h1.1.1 h2 (fun hm => by rw [Std.HashSet.contains_iff_mem.mpr hm] at h1; cases h1.2)
    · rw [ite_eq_right h1] at h
      by_cases hdual : (match (mkDualArr c).getD k none with
          | some nk => (st.labels.getD v {}).contains nk
          | none => false) = true
      · cases hlk : (mkDualArr c).getD k none with
        | none => rw [hlk] at hdual; cases hdual
        | some nk =>
          rw [hlk] at hdual
          have hsp := Table.lookup_spec (mkDualArr_getD c hlk)
          exact .dualPresent (Table.lt_of_getElem? hsp) (c.concept_eq_of_getElem? hsp)
            (Std.HashSet.contains_iff_mem.mp hdual)
      · rw [ite_eq_right hdual] at h
        by_cases hkN : k < c.table.nodes.size
        · rw [ite_eq_left hkN] at h
          cases hnd : c.table.nodes.getD k .top with
          | conj l r =>
            rw [hnd] at h; dsimp only at h
            rcases Bool.or_eq_true_iff.mp h with hl | hr
            · exact .conjL hkN hnd (ih hl)
            · exact .conjR hkN hnd (ih hr)
          | _ => rw [hnd] at h; cases h
        · rw [ite_eq_right hkN] at h; cases h

/-- A supported positive conjunct of `k` (descending through conjunctions): wherever it is
    missing, `k` is refuted. -/
private def conjKey (c : CoreTBox p) (ua : Array Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    if decide (k < c.table.concepts.size) && !ua.getD k true then some k
    else if k < c.table.nodes.size then
      match c.table.nodes.getD k .top with
      | .conj l r =>
        match conjKey c ua fuel l with
        | some key => some key
        | none => conjKey c ua fuel r
      | _ => none
    else none

private theorem conjKey_refuted (c : CoreTBox p) {st : State} {v fuel k key : Nat}
    (h : conjKey c (mkUnsupArr c) fuel k = some key) (hmiss : key ∉ st.labels.getD v {}) :
    ConjRefuted c st v k := by
  induction fuel generalizing k with
  | zero => cases h
  | succ fuel ih =>
    unfold conjKey at h
    by_cases h1 : (decide (k < c.table.concepts.size) && !(mkUnsupArr c).getD k true) = true
    · rw [if_pos h1] at h
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      have h2 := h1.2
      rw [mkUnsupArr_getD c h1.1] at h2
      exact .posAbsent h1.1 h2 hmiss
    · rw [if_neg h1] at h
      by_cases hkN : k < c.table.nodes.size
      · rw [if_pos hkN] at h
        cases hnd : c.table.nodes.getD k .top with
        | conj l r =>
          rw [hnd] at h; dsimp only at h
          cases hl : conjKey c (mkUnsupArr c) fuel l with
          | some kl =>
            rw [hl] at h; cases h
            exact .conjL hkN hnd (ih hl)
          | none =>
            rw [hl] at h
            exact .conjR hkN hnd (ih h)
        | _ => rw [hnd] at h; cases h
      · rw [if_neg hkN] at h; cases h

private def parAllRangeC (n : Nat) (f : Nat → Bool) : Bool :=
  if n < 8192 then allRange n f
  else
    let q := n / 4
    let t1 := Task.spawn fun _ => allRangeAux f q 0
    let t2 := Task.spawn fun _ => allRangeAux f q q
    let t3 := Task.spawn fun _ => allRangeAux f q (2 * q)
    let b4 := allRangeAux f (n - 3 * q) (3 * q)
    t1.get && t2.get && t3.get && b4

private theorem parAllRangeC_sound {n : Nat} {f : Nat → Bool} (h : parAllRangeC n f = true) :
    ∀ k, k < n → f k = true := by
  unfold parAllRangeC at h
  by_cases hlt : n < 8192
  · rw [if_pos hlt] at h
    exact allRange_sound h
  · rw [if_neg hlt] at h
    dsimp only at h
    simp only [Task.spawn, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro k hk
    by_cases hk1 : k < n / 4
    · exact allRangeAux_sound f (n / 4) 0 h1 k (Nat.zero_le _) (by omega)
    · by_cases hk2 : k < 2 * (n / 4)
      · exact allRangeAux_sound f (n / 4) (n / 4) h2 k (by omega) (by omega)
      · by_cases hk3 : k < 3 * (n / 4)
        · exact allRangeAux_sound f (n / 4) (2 * (n / 4)) h3 k (by omega) (by omega)
        · exact allRangeAux_sound f (n - 3 * (n / 4)) (3 * (n / 4)) h4 k (by omega) (by omega)

/-- Sub-checker 7b: `tboxAnteHandled` (non-positive TBox antecedents are either satisfied
    by their RHS or refuted by a missing positive conjunct on every active node). Antecedents are
    bucketed by their `conjKey`; a node only examines the buckets of its own labels (any other
    keyed antecedent misses its key there) plus the keyless antecedents. -/
private def certTBoxAnte (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let t := c.table
  let unsup : Array (Nat × Nat) :=
    c.tbox.filter fun e => isUnsupportedAntecedent t (t.nodes.size + 1) e.1
  if unsup.isEmpty then true
  else
    let ua := mkUnsupArr c
    let da := mkDualArr c
    let keyOf : Array (Option Nat) := unsup.map fun e => conjKey c ua (t.nodes.size + 1) e.1
    let byKey : Std.HashMap Nat (Array Nat) :=
      (Array.range keyOf.size).foldl (fun m i => match keyOf[i]! with
        | some k => m.alter k fun o => some ((o.getD #[]).push i)
        | none => m) {}
    let noKey : Array Nat := (Array.range keyOf.size).filter fun i => keyOf[i]! == none
    let indexOk := allRange keyOf.size fun i =>
      match keyOf[i]? with
      | some (some k) => (byKey.getD k #[]).contains i
      | some none => noKey.contains i
      | none => true
    indexOk &&
    allRange st.rep.size fun v =>
      if !isActive st crit v then true
      else
        let lab := st.labels.getD v {}
        let entryOk := fun (i : Nat) =>
          match unsup[i]? with
          | none => true
          | some e => lab.contains e.2 || conjRefutedBoolFast c ua da lab (t.nodes.size + 1) e.1
        noKey.all entryOk &&
        (st.labelList.getD v #[]).all fun k => (byKey.getD k #[]).all entryOk

private theorem certTBoxAnte_sound (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hll : ∀ v, ActiveNode st crit v → ∀ j, j ∈ (st.labelList.getD v #[]).toList ↔ j ∈ st.labels.getD v {})
    (h : certTBoxAnte c st crit = true) :
    ∀ v, ActiveNode st crit v → ∀ e ∈ c.tbox.toList,
      isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 = false ∨
      e.2 ∈ st.labels.getD v {} ∨
      ConjRefuted c st v e.1 := by
  intro v hv e he
  cases hu : isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 with
  | false => exact .inl rfl
  | true =>
    refine .inr ?_
    unfold certTBoxAnte at h
    dsimp only at h
    have heIn : e ∈ c.tbox.filter fun e => isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1 :=
      Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp he, hu⟩
    generalize hU : (c.tbox.filter fun e => isUnsupportedAntecedent c.table (c.table.nodes.size + 1) e.1) = unsup at h heIn
    have hne : unsup.isEmpty = false := by
      cases hemp : unsup.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff.mp hemp] at heIn; simp at heIn
    rw [hne, if_neg (by decide)] at h
    generalize hK : unsup.map (fun e => conjKey c (mkUnsupArr c) (c.table.nodes.size + 1) e.1) = keyOf at h
    generalize hB : ((Array.range keyOf.size).foldl (fun m i => match keyOf[i]! with
        | some k => m.alter k fun o => some ((o.getD #[]).push i)
        | none => m) ({} : Std.HashMap Nat (Array Nat))) = byKey at h
    generalize hN : (Array.range keyOf.size).filter (fun i => keyOf[i]! == none) = noKey at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hidx, hnodes⟩ := h
    have hv1 := allRange_sound hnodes v hv.1
    rw [isActive_iff.mpr hv, Bool.not_true, if_neg (by decide)] at hv1
    try dsimp only at hv1
    rw [Bool.and_eq_true] at hv1
    obtain ⟨hnoK, hlabs⟩ := hv1
    obtain ⟨i, hi, hei⟩ := Array.mem_iff_getElem.mp heIn
    have hentry : ∀ ix ∈ (noKey.toList ++ []), ix = i → e.2 ∈ st.labels.getD v {} ∨ ConjRefuted c st v e.1 := by
      intro ix hix hixi
      subst hixi
      have := array_all_sound hnoK ix (by simpa using hix)
      rw [Array.getElem?_eq_getElem hi, hei] at this
      try dsimp only at this
      rcases Bool.or_eq_true_iff.mp this with hs | hc
      · exact .inl (Std.HashSet.contains_iff_mem.mp hs)
      · exact .inr (conjRefutedBoolFast_sound c hc)
    have hiK : i < keyOf.size := by rw [← hK, Array.size_map]; exact hi
    have hki := allRange_sound hidx i hiK
    have hkeyEq : keyOf[i]? = some (conjKey c (mkUnsupArr c) (c.table.nodes.size + 1) e.1) := by
      rw [← hK, Array.getElem?_map, Array.getElem?_eq_getElem hi, hei]; rfl
    rw [hkeyEq] at hki
    try dsimp only at hki
    cases hck : conjKey c (mkUnsupArr c) (c.table.nodes.size + 1) e.1 with
    | none =>
      rw [hck] at hki
      exact hentry i (by simpa using mem_of_contains_array hki) rfl
    | some k =>
      rw [hck] at hki
      by_cases hkl : k ∈ st.labels.getD v {}
      · have hkLL := (hll v hv k).mpr hkl
        have hb := array_all_sound hlabs k hkLL
        have := array_all_sound hb i (mem_of_contains_array hki)
        rw [Array.getElem?_eq_getElem hi, hei] at this
        try dsimp only at this
        rcases Bool.or_eq_true_iff.mp this with hs | hc
        · exact .inl (Std.HashSet.contains_iff_mem.mp hs)
        · exact .inr (conjRefutedBoolFast_sound c hc)
      · exact .inr (conjKey_refuted c hck hkl)

private def certRoleAutoOpt (c : CoreTBox p) (ix : CoreTBox.Index) : Option RoleAuto :=
  if p.chains.isEmpty then none
  else
    match RoleAuto.build c ix with
    | some auto => if certifyRoleAuto c auto then some auto else none
    | none => none

private theorem certRoleAutoOpt_sound (c : CoreTBox p)
    {auto : RoleAuto} (h : certRoleAutoOpt c c.index = some auto) : RoleAutoCert c auto := by
  unfold certRoleAutoOpt at h
  by_cases hemp : p.chains.isEmpty = true
  · rw [ite_eq_left hemp] at h; cases h
  · rw [ite_eq_right hemp] at h
    cases hb : RoleAuto.build c c.index with
    | none => rw [hb] at h; cases h
    | some a =>
      rw [hb] at h; dsimp only at h
      cases hc : certifyRoleAuto c a with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc] at h; simp only [↓reduceIte] at h
        have ha : a = auto := Option.some.inj h
        subst ha
        exact certifyRoleAuto_sound c a hc

private def parAnd5 (large : Bool) (f1 f2 f3 f4 f5 : Unit → Bool) : Bool :=
  if !large then f1 () && f2 () && f3 () && f4 () && f5 ()
  else
    let t1 := Task.spawn f1
    let t2 := Task.spawn f2
    let t3 := Task.spawn f3
    let t4 := Task.spawn f4
    let t5 := Task.spawn f5
    t1.get && t2.get && t3.get && t4.get && t5.get

private theorem parAnd5_eq (large : Bool) (f1 f2 f3 f4 f5 : Unit → Bool) :
    parAnd5 large f1 f2 f3 f4 f5 = (f1 () && f2 () && f3 () && f4 () && f5 ()) := by
  unfold parAnd5
  cases large <;> simp [Task.spawn]

/-- Executable O(|active graph|) verifier for `SatClosed c st crit`.
    On large graphs (`st.rep.size ≥ 256`), independent closure checks run concurrently via
    `Task.spawn` (kernel-definitionally equal to the sequential conjunction). -/
def certifySatClosed (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  let ix := c.index
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl : NomCanonTable :=
    match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  let nomTblOk :=
    match auto? with
    | some _ => checkNomCanonTable c st crit nomTbl
    | none => true
  parAnd5 (decide (st.rep.size ≥ 4096))
    (fun () =>
      checkPosSetClosed c posSet &&
      checkAffSetClosed c ix affSet &&
      certSizesAndNodes c st crit &&
      certEdges c st crit)
    (fun () =>
      certLoopsAndChars c ix st crit affSet &&
      certLabelsBasic c ix st crit affSet)
    (fun () =>
      nomTblOk &&
      certLabelsChainMax c ix st crit affSet auto? nomTbl)
    (fun () =>
      certNominals c ix st crit &&
      certData c st crit posSet)
    (fun () =>
      certTBox c ix st crit posSet affSet auto? nomTbl &&
      certTBoxAnte c st crit &&
      certABox c ix st crit)

/-- Diagnostic only (no proof uses it): the individual checks of `certifySatClosed`, by name. -/
def certifySatClosedParts (c : CoreTBox p) (st : State) (crit : Array Bool) : List (String × Bool) :=
  let ix := c.index
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl : NomCanonTable :=
    match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  [("posSet", checkPosSetClosed c posSet), ("affSet", checkAffSetClosed c ix affSet),
   ("sizesAndNodes", certSizesAndNodes c st crit), ("edges", certEdges c st crit),
   ("loopsAndChars", certLoopsAndChars c ix st crit affSet),
   ("labelsBasic", certLabelsBasic c ix st crit affSet),
   ("nomTbl", match auto? with | some _ => checkNomCanonTable c st crit nomTbl | none => true),
   ("labelsChainMax", certLabelsChainMax c ix st crit affSet auto? nomTbl),
   ("nominals", certNominals c ix st crit), ("data", certData c st crit posSet),
   ("tbox", certTBox c ix st crit posSet affSet auto? nomTbl),
   ("tboxAnte", certTBoxAnte c st crit), ("abox", certABox c ix st crit)]

/-- Diagnostic only (no proof uses it): report why `certLabelsChainMax` fails. -/
def certLabelsChainMaxFailures (c : CoreTBox p) (st : State) (crit : Array Bool)
    (limit : Nat := 10) : Array (Nat × String) := Id.run do
  let ix := c.index
  let t := c.table
  let n := st.rep.size
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let nomTbl := match auto? with
    | some _ => buildNomCanonTable c st crit
    | none => { canonArr := #[], members := #[] }
  let visByPair := match auto? with
    | some auto => buildChainAllVis c ix st crit affSet auto nomTbl
    | none => {}
  let mut out : Array (Nat × String) := #[]
  if let some auto := auto? then
    for (pg, vis) in visByPair do
      if out.size ≥ limit then break
      let g := pg.2
      for (u, q) in vis do
        if out.size ≥ limit then break
        if auto.nullable.getD q false && !(st.labels.getD u {}).contains g then
          out := out.push (u, s!"visOk nullable g={g} q={q} rho={pg.1}")
  let tightList : Array (Array (Nat × Nat)) := Id.run do
    let mut res : Array (Array (Nat × Nat)) := Array.replicate n #[]
    for w in [0:n] do
      if isActive st crit w then
        let mut ts : Array (Nat × Nat) := #[]
        for j in st.labelList.getD w #[] do
          if let .max m s d := t.nodes.getD j .top then
            if mergeCandidates c ix st w s d == m then
              ts := ts.push (s, d)
        if !ts.isEmpty then res := res.set! w ts
    return res
  let decidedAt (w d : Nat) : Bool :=
    let lw := st.labels.getD w {}
    lw.contains d || match t.lookup (c.concept d).dual with
      | some nd => lw.contains nd
      | none => false
  for v in [0:n] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    let edges := st.out.getD v #[]
    let loops := st.loops.getD v {}
    for j in st.labelList.getD v #[] do
      if out.size ≥ limit then break
      match t.nodes.getD j .top with
      | .all ρ' g =>
        if affSet.contains ρ' && !(edges.isEmpty && (st.inn.getD v #[]).isEmpty && loops.isEmpty) then
          if let some auto := auto? then
            let cv := nomTbl.canonArr.getD v v
            let q0 := auto.init.getD ρ' 0
            if auto.nullable.getD q0 false && !(st.labels.getD cv {}).contains g then
              out := out.push (v, s!"chainAll nullable cv={cv} rho={ρ'} g={g}")
      | .max m s d =>
        if affSet.contains s then
          out := out.push (v, s!"max affected s={s}")
        else if mergeCandidates c ix st v s d > m then
          out := out.push (v, s!"max bound mc={mergeCandidates c ix st v s d} > m={m} s={s} d={d}")
        else if loops.contains s && !decidedAt v d then
          out := out.push (v, s!"max loop undecided s={s} d={d}")
        else if edges.any (fun e => (ix.superRoles.getD e.role #[]).contains s && !decidedAt e.target d) then
          out := out.push (v, s!"max edge undecided s={s} d={d}")
      | _ => pure ()
    for e in edges do
      if out.size ≥ limit then break
      if !hasPosNomArr c st e.target then
        for (s, d) in tightList.getD e.target #[] do
          if (ix.superRoles.getD e.role #[]).contains (ix.inverse.getD s s) then
            let ok := !lab.contains d && match t.lookup (c.concept d).dual with
              | some nd => lab.contains nd
              | none => false
            if !ok then
              out := out.push (v, s!"tightParent e.role={e.role} target={e.target} s={s} d={d}")
  return out

/-- Diagnostic only (no proof uses it): mirrors `certTBox` and lists failures as
    `(node, label, rule)`; node `0` with a global rule name reports a failed global check. -/
def certTBoxFailures (c : CoreTBox p) (st : State) (crit : Array Bool) (limit : Nat := 20) :
    Array (Nat × Nat × String) := Id.run do
  let ix := c.index
  let t := c.table
  let posSet := posSubtermSet c
  let affSet := chainRoles c ix
  let auto? := certRoleAutoOpt c ix
  let toldMap : Std.HashMap Nat (Array Nat) :=
    c.tbox.foldl (init := {}) fun m e => mapPush m e.1 e.2
  let mut conjByL : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut disjByArg : Std.HashMap Nat (Array Nat) := {}
  let mut existByRole : Std.HashMap Nat (Array (Nat × Nat)) := {}
  let mut chainK : Array Nat := #[]
  let mut out : Array (Nat × Nat × String) := #[]
  for k in posSet.toArray do
    if k < t.nodes.size then
      match t.nodes.getD k .top with
      | .conj l r => conjByL := mapPush conjByL l (r, k)
      | .disj l r => disjByArg := mapPush (mapPush disjByArg l k) r k
      | .some r f | .min 1 r f =>
        existByRole := mapPush existByRole r (f, k)
        if affSet.contains r then chainK := chainK.push k
      | .atom (.nom _ true) =>
        let ok := match st.nodeOf[k]? with | some r => isActive st crit r | none => false
        if !ok then out := out.push (0, k, "posNom_inactive")
      | _ => pure ()
  if let some auto := auto? then
    let nomTbl := buildNomCanonTable c st crit
    let triples := chainK.filterMap fun k => match t.nodes.getD k .top with
      | .some r f | .min 1 r f => some (k, r, f) | _ => none
    if !checkChainExistAuto ix st crit auto nomTbl triples then out := out.push (0, 0, "chainAuto")
  for v in [0:st.rep.size] do
    if out.size ≥ limit then break
    if !isActive st crit v then continue
    let lab := st.labels.getD v {}
    for a in st.labelList.getD v #[] do
      for b in toldMap.getD a #[] do
        if !lab.contains b then out := out.push (v, b, s!"told from {a}")
      for (r, k) in conjByL.getD a #[] do
        if lab.contains r && !lab.contains k then out := out.push (v, k, s!"conj {a} {r}")
      for k in disjByArg.getD a #[] do
        if !lab.contains k then out := out.push (v, k, s!"disj from {a}")
    for e in st.out.getD v #[] do
      let lw := st.labels.getD e.target {}
      for r in ix.superRoles.getD e.role #[] do
        for (f, k) in existByRole.getD r #[] do
          if lw.contains f && !lab.contains k then
            out := out.push (v, k, s!"out exist via edge role {e.role} to {e.target} filler {f}")
    for (ρ, u) in st.inn.getD v #[] do
      let lu := st.labels.getD u {}
      for r in ix.superRoles.getD (ix.inverse.getD ρ ρ) #[] do
        if affSet.contains r then continue
        for (f, k) in existByRole.getD r #[] do
          if lu.contains f && !lab.contains k then
            out := out.push (v, k, s!"inn exist via pred {u} role {ρ} filler {f}")
    for ρ in (st.loops.getD v {}).toArray do
      for r in ix.superRoles.getD ρ #[] do
        for (f, k) in existByRole.getD r #[] do
          if lab.contains f && !lab.contains k then out := out.push (v, k, s!"loop role {ρ}")
  return out.extract 0 limit

/-- Soundness of the O(|active graph|) closure certifier: whenever `certifySatClosed` returns
    `true` on a core problem, all closure conditions of `SatClosed` hold. -/
theorem certifySatClosed_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosed c st crit = true) : SatClosed c st crit := by
  unfold certifySatClosed at h
  dsimp only at h
  rw [parAnd5_eq] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hpos, haff⟩, hsn⟩, hed⟩, ⟨hlc, hlb1⟩⟩, ⟨hntbl, hlb2⟩⟩, ⟨hnm, hdt⟩⟩, ⟨⟨htb, hta⟩, hab⟩⟩
  have hauto : ∀ a, certRoleAutoOpt c c.index = some a → RoleAutoCert c a :=
    fun _ ha => certRoleAutoOpt_sound c ha
  have hnomTbl : ∀ a, certRoleAutoOpt c c.index = some a →
      checkNomCanonTable c st crit
        (match certRoleAutoOpt c c.index with
          | some _ => buildNomCanonTable c st crit
          | none => { canonArr := #[], members := #[] }) = true := by
    intro a ha; rw [ha] at hntbl ⊢; exact hntbl
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hnoWf, hlabB, hrepL, htopL, hllIff⟩ :=
    certSizesAndNodes_sound c hsn
  obtain ⟨houtWf, hgrpEq, hactOut⟩ := certEdges_sound c hed
  obtain ⟨hlWf, hlUp, hlInv, hlRef, hlIrr, hlAsy, hlDisj, heAsy, heDisj, hgChr, hnChr, hnsChr⟩ :=
    certLoopsAndChars_sound c hcore haff hllIff houtWf hactOut hlc
  obtain ⟨hnoBot, hnoComp, hconj, hdisj, hsome, hmin, hallL, hallO, hallI,
    hselfP, hselfN, hatomV⟩ :=
    certLabelsBasic_sound c hcore haff hlabB hllIff hactOut hlb1
  obtain ⟨hallCh, hmaxNA, hmaxB, hmaxLD, hmaxOD, hmaxTP⟩ :=
    certLabelsChainMax_sound c hcore haff hauto hnomTbl hlabB hllIff hactOut hlb2
  obtain ⟨hcoo, hcole, hnegN, hcnt1⟩ := certNominals_sound c hllIff hactOut hnm
  obtain ⟨hdCSP, hdAnte⟩ := certData_sound c hpos hdt
  obtain ⟨htTold, htConj, htDisj, htExist, htSelf, htNom⟩ :=
    certTBox_sound c hcore hpos haff hauto hnomTbl hllIff hcoo htb
  have htAnte := certTBoxAnte_sound c hllIff hta
  obtain ⟨haLbl, haDiff, haNegObj⟩ := certABox_sound c hab
  exact {
    labelsSize := hs1, labelListSize := hs2, outSize := hs3, innSize := hs4
    loopsSize := hs5, clashedSize := hs6, critSize := hs7, nodeOfWf := hnoWf
    labelInBounds := hlabB, repInLabels := hrepL, topInLabels := htopL, labelListIff := hllIff
    outWf := houtWf, groupTargetEq := hgrpEq, activeOut := hactOut
    loopsWf := hlWf, loopsUpClosed := hlUp, loopsInvClosed := hlInv
    loopsReflexive := hlRef, loopsIrref := hlIrr, loopsAsym := hlAsy, loopsDisj := hlDisj
    edgeAsym := heAsy, edgeDisj := heDisj, groupCharNoConflict := hgChr
    nomEdgeNoChar := hnChr, nonSimpleChar := hnsChr
    noBottom := hnoBot, noComplement := hnoComp, conjClosed := hconj, disjClosed := hdisj
    someClosed := hsome
    minClosed := hmin, allClosedLoop := hallL, allClosedOut := hallO
    allClosedInn := hallI, allChainClosed := hallCh
    maxNotAffected := hmaxNA, maxBound := hmaxB, maxLoopDecided := hmaxLD
    maxOutDecided := hmaxOD, maxTightParent := hmaxTP
    selfPosClosed := hselfP, selfNegClosed := hselfN, atomValid := hatomV
    nomCoo := hcoo, nomCoLe := hcole, nomNegHasNode := hnegN, nomTargetCountOne := hcnt1
    dataCSPClosed := hdCSP, dataAnteClosed := hdAnte
    tboxAnteHandled := htAnte, tboxTold := htTold, tboxConj := htConj, tboxDisj := htDisj
    tboxExist := htExist, tboxSelf := htSelf, tboxNomSeeded := htNom
    aboxLabels := haLbl, aboxDiffInds := haDiff, aboxNegObj := haNegObj
  }

/-- Every active node of a certified graph that passes `rootOkB` can serve as the root of the
    unravelling (the certifier also accepts predecessor witnessing, which a root cannot use). -/
theorem certifySatClosed_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosed c st crit = true) :
    ∀ v, ActiveNode st crit v → rootOkB c c.index st crit v = true → RootSomeOk c st crit v := by
  have hcl := certifySatClosed_sound c hcore h
  exact fun v hv hr => rootSomeOk_of_rootOkB hcl.labelListIff hcl.activeOut hv hr

/-- `certifySatClosed` plus the root condition at every active node: the certifier of the plain
    saturation paths, where any active node may be the root of the unravelling. -/
def certifySatClosedStrict (c : CoreTBox p) (st : State) (crit : Array Bool) : Bool :=
  certifySatClosed c st crit &&
  let ix := c.index
  allRange st.rep.size fun v => !isActive st crit v || rootOkB c ix st crit v

theorem certifySatClosedStrict_sound (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosedStrict c st crit = true) : SatClosed c st crit :=
  certifySatClosed_sound c hcore (Bool.and_eq_true_iff.mp h).1

theorem certifySatClosedStrict_rootSomeOk (c : CoreTBox p) (hcore : CoreProblem c)
    {st : State} {crit : Array Bool}
    (h : certifySatClosedStrict c st crit = true) :
    ∀ v, ActiveNode st crit v → RootSomeOk c st crit v := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  intro v hv
  have hr := allRange_sound h2 v hv.1
  rw [isActive_iff.mpr hv, Bool.not_true, Bool.false_or] at hr
  exact certifySatClosed_rootSomeOk c hcore h1 v hv hr

/-! #### 8.4 Combined soundness & completeness headline theorems -/

private theorem statusWithPaths_state' (c : CoreTBox p) (ix : CoreTBox.Index)
    (paths : PathConsequences) (st : State) :
    (statusWithPaths c ix paths st).state = st := by
  unfold statusWithPaths
  dsimp only
  let P (r : Result) : Prop := r.state = st
  refine id_bind_const' (P := P) (fun _ => id_bind_const' (P := P) (fun _ =>
    id_bind_const' (P := P) (fun _ => id_bind_const' (P := P) (fun _ => ?_))))
  rfl

private theorem nodeAt_eq_lit_of_concept (c : CoreTBox p) {st : State} {crit : Array Bool}
    (hcl : SatClosed c st crit) {v j : Nat} (hv : ActiveNode st crit v)
    (hj : j ∈ st.labels.getD v {}) {b : IRI} (hcj : c.concept j = .lit b true) :
    c.table.nodes.getD j .top = .lit b true := by
  have hjlt := hcl.labelInBounds v hv j hj
  have hjN : j < c.table.nodes.size := c.wf.size ▸ hjlt
  have hok := c.wf.nodes j hjN
  have hgetN : c.table.nodes[j]? = some (c.table.nodes.getD j .top) := by
    simp [Array.getD_eq_getD_getElem?, hjN]
  have hgetC : c.table.concepts[j]? = some (c.concept j) := by
    simp [CoreTBox.concept, Array.getD_eq_getD_getElem?, hjlt]
  unfold Table.NodeOK at hok
  rw [hgetN, hgetC, hcj] at hok
  cases hnd : c.table.nodes.getD j .top with
  | lit b' pos =>
    rw [hnd] at hok
    cases hok; rfl
  | atom c' =>
    rw [hnd] at hok
    have hav := hcl.atomValid v hv j hj c' hnd
    rw [← hok] at hav
    exact absurd hav id
  | top | bottom | conj _ _ | disj _ _ | some _ _ | all _ _ | min _ _ _ | max _ _ _ =>
    rw [hnd] at hok
    simp_all

private theorem subsumers_mem_of_label (c : CoreTBox p) {res : Result}
    (hcl : SatClosed c res.state res.critical) {signature : Std.HashSet IRI}
    {idx v j : Nat} {b : IRI}
    (hno : res.state.nodeOf[idx]? = some v) (hv : ActiveNode res.state res.critical v)
    (hj : j ∈ res.state.labels.getD v {}) (hcj : c.concept j = .lit b true)
    (hsig : b ∈ signature) :
    b ∈ (subsumers c res signature idx).toList := by
  unfold subsumers
  rw [hno]; dsimp only
  have hjLL : j ∈ (res.state.labelList.getD v #[]).toList := (hcl.labelListIff v hv j).mpr hj
  have hnd : c.table.nodes.getD j .top = .lit b true := nodeAt_eq_lit_of_concept c hcl hv hj hcj
  have hstep : ∀ (l : List Nat) (out : Array IRI),
      (b ∈ out.toList ∨ j ∈ l) →
      b ∈ (ForIn.forIn (m := Id) l out fun k __s =>
        match c.table.nodes.getD k .top with
        | .lit a true =>
          if signature.contains a = true then pure (ForInStep.yield (__s.push a))
          else pure (ForInStep.yield __s)
        | _ => pure (ForInStep.yield __s)).run.toList := by
    intro l
    induction l with
    | nil =>
      intro out hor
      rcases hor with h0 | h1
      · exact h0
      · simp at h1
    | cons k rest ih =>
      intro out hor
      simp only [List.forIn_cons]
      have hmono : ∀ (a : Array IRI), (∀ x ∈ out.toList, x ∈ a.toList) →
          (b ∈ out.toList ∨ j ∈ rest) → (b ∈ a.toList ∨ j ∈ rest) :=
        fun a hm h => h.elim (fun h0 => .inl (hm b h0)) .inr
      cases hnk : c.table.nodes.getD k .top with
      | lit a pos =>
        cases pos with
        | false =>
          apply ih out
          rcases hor with h0 | h1
          · exact .inl h0
          · rcases List.mem_cons.mp h1 with rfl | hrest
            · rw [hnd] at hnk; cases hnk
            · exact .inr hrest
        | true =>
          dsimp only
          by_cases hcs : signature.contains a = true
          · rw [ite_eq_left hcs]
            apply ih (out.push a)
            rcases hor with h0 | h1
            · exact .inl (by simp [Array.toList_push, h0])
            · rcases List.mem_cons.mp h1 with rfl | hrest
              · rw [hnd] at hnk; cases hnk
                exact .inl (by simp [Array.toList_push])
              · exact .inr hrest
          · rw [ite_eq_right hcs]
            apply ih out
            rcases hor with h0 | h1
            · exact .inl h0
            · rcases List.mem_cons.mp h1 with rfl | hrest
              · rw [hnd] at hnk; cases hnk
                exact absurd (Std.HashSet.contains_iff_mem.mpr hsig) hcs
              · exact .inr hrest
      | _ =>
        apply ih out
        rcases hor with h0 | h1
        · exact .inl h0
        · rcases List.mem_cons.mp h1 with rfl | hrest
          · rw [hnd] at hnk; cases hnk
          · exact .inr hrest
  rw [← Array.forIn_toList]
  exact hstep (res.state.labelList.getD v #[]).toList #[] (.inr hjLL)

/-- Soundness for `runWithABox` subsumers (mirrors `run_subsumers_sound`). -/
theorem runWithABox_subsumers_sound (c : CoreTBox p) (i : Interpretation datatypeMap)
    (hm : p.Models i) (classes : List IRI) (signature : Std.HashSet IRI)
    {a b : IRI} {idx : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hsub : b ∈ (subsumers c (runWithABox c classes (aboxSeeds p)).2.1 signature idx).toList) :
    ∀ x, i.classes a x → i.classes b x := by
  intro x hx
  unfold runWithABox at hsub
  dsimp only at hsub
  let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
    ∀ sl ∈ me.2.toList, ∀ y, holds i y (c.concept sl.1) → holds i y (c.concept sl.2)
  let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
    b ∈ (subsumers c res.2.1 signature idx).toList → i.classes b x
  suffices hQ : Q (runWithABox c classes (aboxSeeds p)) from hQ hsub
  unfold runWithABox; dsimp only
  refine id_bind_inv Pex Q ?_ ?_
  · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
    intro ac hac ⟨miss, ex⟩ hex
    cases h1 : c.table.lookup (.nom ac.1 true) with
    | none => simp only [Id.run_pure]; exact hex
    | some n =>
      cases h2 : c.table.lookup ac.2 with
      | none => simp only [Id.run_pure]; exact hex
      | some l =>
        simp only [Id.run_pure]
        intro sl hsl y hy
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
        rcases hsl with h0 | rfl
        · exact hex sl h0 y hy
        · rw [c.concept_eq_of_getElem? (Table.lookup_spec h1)] at hy
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h2)]
          have hyEq : y = i.individuals ac.1 := hy
          rw [hyEq]
          exact aboxSeeds_labels_sound i hm hac
  · intro ⟨missing, extra⟩ hextra
    obtain ⟨spec⟩ := pathConsequences_sound c i hm
    have hsat := saturateWithPaths_sound c i hm spec
      (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
       (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
      extra hextra
    generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
        (Relevance.build c c.index)
        (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
         (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
        extra = st at hsat
    have hresOk : Q (classes.toArray.map (fun a => (a, c.table.lookup (.lit a true))),
        statusWithPaths c c.index (PathConsequences.build c c.index) st, {}) := by
      intro hsub'
      unfold subsumers at hsub'
      rw [statusWithPaths_state'] at hsub'
      cases hno : st.nodeOf[idx]? with
      | none => rw [hno] at hsub'; dsimp only at hsub'; simp [Id.run_pure] at hsub'
      | some v =>
        rw [hno] at hsub'; dsimp only at hsub'
        obtain ⟨sc, hs⟩ := hsat
        obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound idx v hno
        have hprem : nodePremise c i st.rep sc v x := by
          refine ⟨?_, by simp [hvsc]⟩
          rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
          exact hx
        let P (out : Array IRI) : Prop := ∀ cls ∈ out.toList, i.classes cls x
        have hall : P (do
            let __s ← forIn (st.labelList.getD v #[]) #[] fun j __s =>
              match c.table.nodes.getD j .top with
              | .lit a_1 true =>
                if signature.contains a_1 = true then pure (ForInStep.yield (__s.push a_1))
                else pure (ForInStep.yield __s)
              | _ => pure (ForInStep.yield __s)
            pure __s : Id _).run := by
          apply forIn_array_inv (P := P) (fun _ h => by simp at h)
          intro j hj out hout
          cases hnd : c.table.nodes.getD j .top with
          | lit cls pos =>
            cases pos with
            | false => simp only [Id.run_pure]; exact hout
            | true =>
              by_cases hsig : signature.contains cls = true
              · simp only [hsig, ↓reduceIte, Id.run_pure]
                intro cls' hcls'
                simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hcls'
                rcases hcls' with h0 | rfl
                · exact hout cls' h0
                · have hjH := hs.labelListSound hvlt hj x hprem
                  have hjlt : j < c.table.nodes.size := Classical.byContradiction fun hge => by
                    have : c.table.nodes.getD j .top = .top := by
                      simp [Array.getD_eq_getD_getElem?, Nat.le_of_not_lt hge]
                    rw [this] at hnd; cases hnd
                  have hnode : c.table.nodes[j]? = some (.lit cls' true) := by
                    have h1 := Array.getElem?_eq_getElem hjlt
                    have h2 : c.table.nodes.getD j .top = c.table.nodes[j] := by
                      simp [Array.getD_eq_getD_getElem?, h1]
                    exact h1.trans (congrArg some (h2.symm.trans hnd))
                  rw [c.concept_of_node_lit hnode] at hjH
                  exact hjH
              · dsimp only; rw [ite_eq_right hsig]; simp only [Id.run_pure]; exact hout
          | _ => simp only [Id.run_pure]; exact hout
        exact hall b hsub'
    refine id_bind_const' (P := Q) fun _ =>
      id_bind_const' (P := Q) fun _ => ?_
    by_cases hne : (!p.negObjAssertions.isEmpty) = true
    · rw [ite_eq_left hne]
      refine id_bind_const' (P := Q) fun _ => ?_
      split <;> exact hresOk
    · rw [ite_eq_right hne]
      split <;> exact hresOk

/-- Certified satisfiability of a non-critical, non-clashed named class in `run`. -/
theorem certified_run_noncritical_sat (c : CoreTBox p) (classes : List IRI)
    {a : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (run c classes).2.state (run c classes).2.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (run c classes).2.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (run c classes).2.state (run c classes).2.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, hholds, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  have hrep : (run c classes).2.state.rep.getD v 0 = idx := (hcl.nodeOfWf idx v hno).2
  rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)] at hholds
  exact ⟨_, hm, _, hholds⟩

/-- End-to-end soundness and completeness for non-critical classes in `run`:
    for a certified saturated graph, a core named class `b ∈ signature` is returned by
    `subsumers` for `a` iff `a ⊑ b` holds in every model of `p`. -/
theorem certified_run_noncritical_subsumers_iff (c : CoreTBox p) (classes : List IRI)
    (signature : Std.HashSet IRI) {a b : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (run c classes).2.state (run c classes).2.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (run c classes).2.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (run c classes).2.state (run c classes).2.critical v)
    (hcoreB_cls : isCoreClassIRI b = true)
    (hsigB : b ∈ signature) :
    b ∈ (subsumers c (run c classes).2 signature idx).toList ↔
      ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x := by
  constructor
  · intro hsub i hm x hx
    exact run_subsumers_sound c i hm classes signature hlook hsub x hx
  · intro hent
    have hcore := certifyCoreProblem_sound c hcoreB
    have hcl := certifySatClosedStrict_sound c hcore hcert
    obtain ⟨_, _, hcomp⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
    have hrep : (run c classes).2.state.rep.getD v 0 = idx := (hcl.nodeOfWf idx v hno).2
    have hconc : c.concept ((run c classes).2.state.rep.getD v 0) = .lit a true := by
      rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
    obtain ⟨j, hj, hcj⟩ := hcomp b hcoreB_cls fun i hm x hx =>
      hent i hm x (by rw [hconc] at hx; exact hx)
    exact subsumers_mem_of_label c hcl hno hact hj hcj hsigB

/-- End-to-end soundness and completeness for non-critical classes in `runWithABox`. -/
theorem certified_runWithABox_noncritical_subsumers_iff (c : CoreTBox p) (classes : List IRI)
    (signature : Std.HashSet IRI) {a b : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (runWithABox c classes (aboxSeeds p)).2.1.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical v)
    (hcoreB_cls : isCoreClassIRI b = true)
    (hsigB : b ∈ signature) :
    b ∈ (subsumers c (runWithABox c classes (aboxSeeds p)).2.1 signature idx).toList ↔
      ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x, i.classes a x → i.classes b x := by
  constructor
  · intro hsub i hm x hx
    exact runWithABox_subsumers_sound c i hm classes signature hlook hsub x hx
  · intro hent
    have hcore := certifyCoreProblem_sound c hcoreB
    have hcl := certifySatClosedStrict_sound c hcore hcert
    obtain ⟨_, _, hcomp⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
    have hrep : (runWithABox c classes (aboxSeeds p)).2.1.state.rep.getD v 0 = idx :=
      (hcl.nodeOfWf idx v hno).2
    have hconc : c.concept ((runWithABox c classes (aboxSeeds p)).2.1.state.rep.getD v 0) = .lit a true := by
      rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
    obtain ⟨j, hj, hcj⟩ := hcomp b hcoreB_cls fun i hm x hx =>
      hent i hm x (by rw [hconc] at hx; exact hx)
    exact subsumers_mem_of_label c hcl hno hact hj hcj hsigB

/-- Every IRI returned by `subsumers` belongs to `signature`. -/
theorem subsumers_mem_signature (c : CoreTBox p) (res : Result)
    (signature : Std.HashSet IRI) (idx : Nat) {b : IRI}
    (hb : b ∈ (subsumers c res signature idx).toList) : b ∈ signature := by
  unfold subsumers at hb
  cases hno : res.state.nodeOf[idx]? with
  | none => rw [hno] at hb; simp at hb
  | some v =>
    rw [hno] at hb; dsimp only at hb
    let P (out : Array IRI) : Prop := ∀ x ∈ out.toList, x ∈ signature
    have hall : P (do
        let __s ← forIn (res.state.labelList.getD v #[]) #[] fun j __s =>
          match c.table.nodes.getD j .top with
          | .lit a true =>
            if signature.contains a = true then pure (ForInStep.yield (__s.push a))
            else pure (ForInStep.yield __s)
          | _ => pure (ForInStep.yield __s)
        pure __s : Id _).run := by
      apply forIn_array_inv (P := P) (fun _ h => by simp at h)
      intro j _ out hout
      cases c.table.nodes.getD j .top with
      | lit cls pos =>
        cases pos with
        | false => simp only [Id.run_pure]; exact hout
        | true =>
          by_cases hsig : signature.contains cls = true
          · simp only [hsig, ↓reduceIte, Id.run_pure]
            intro x hx
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with h0 | rfl
            · exact hout x h0
            · exact Std.HashSet.contains_iff_mem.mp hsig
          · dsimp only; rw [ite_eq_right hsig]; simp only [Id.run_pure]; exact hout
      | _ => simp only [Id.run_pure]; exact hout
    exact hall b hb

/-- Soundness for clashed named classes in `runWithABox`. -/
theorem runWithABox_clashed_unsat (c : CoreTBox p) (i : Interpretation datatypeMap)
    (hm : p.Models i) (classes : List IRI) {a : IRI} {idx v : Nat}
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (runWithABox c classes (aboxSeeds p)).2.1.state.nodeOf[idx]? = some v)
    (hcl : (runWithABox c classes (aboxSeeds p)).2.1.state.clashed.getD v false = true) :
    ∀ x, ¬ i.classes a x := by
  intro x hx
  let Pex (me : Bool × Array (Nat × Nat)) : Prop :=
    ∀ sl ∈ me.2.toList, ∀ y, holds i y (c.concept sl.1) → holds i y (c.concept sl.2)
  let Q (res : Array (IRI × Option Nat) × Result × ABoxStatus) : Prop :=
    res.2.1.state.nodeOf[idx]? = some v → res.2.1.state.clashed.getD v false = true → False
  suffices hQ : Q (runWithABox c classes (aboxSeeds p)) from hQ hno hcl
  unfold runWithABox; dsimp only
  refine id_bind_inv Pex Q ?_ ?_
  · apply forIn_list_inv (P := Pex) (fun _ h => by simp at h)
    intro ac hac ⟨miss, ex⟩ hex
    cases h1 : c.table.lookup (.nom ac.1 true) with
    | none => simp only [Id.run_pure]; exact hex
    | some n =>
      cases h2 : c.table.lookup ac.2 with
      | none => simp only [Id.run_pure]; exact hex
      | some l =>
        simp only [Id.run_pure]
        intro sl hsl y hy
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hsl
        rcases hsl with h0 | rfl
        · exact hex sl h0 y hy
        · rw [c.concept_eq_of_getElem? (Table.lookup_spec h1)] at hy
          rw [c.concept_eq_of_getElem? (Table.lookup_spec h2)]
          have hyEq : y = i.individuals ac.1 := hy
          rw [hyEq]
          exact aboxSeeds_labels_sound i hm hac
  · intro ⟨missing, extra⟩ hextra
    obtain ⟨spec⟩ := pathConsequences_sound c i hm
    have hsat := saturateWithPaths_sound c i hm spec
      (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
       (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
      extra hextra
    generalize hstEq : saturateWithPaths c c.index (PathConsequences.build c c.index)
        (Relevance.build c c.index)
        (((classes.toArray.map fun a => (a, c.table.lookup (.lit a true))).filterMap (·.2)) ++
         (((aboxSeeds p).individuals.map fun a => c.table.lookup (.nom a true)).filterMap id))
        extra = st at hsat
    have hresOk : Q (classes.toArray.map (fun a => (a, c.table.lookup (.lit a true))),
        statusWithPaths c c.index (PathConsequences.build c c.index) st, {}) := by
      intro hno' hcl'
      rw [statusWithPaths_state'] at hno' hcl'
      obtain ⟨sc, hs⟩ := hsat
      obtain ⟨hvlt, hvrep, hvsc⟩ := hs.nodeOfSound idx v hno'
      have hprem : nodePremise c i st.rep sc v x := by
        refine ⟨?_, by simp [hvsc]⟩
        rw [hvrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)]
        exact hx
      exact hs.clashedSound v hvlt hcl' x hprem
    refine id_bind_const' (P := Q) fun _ =>
      id_bind_const' (P := Q) fun _ => ?_
    by_cases hne : (!p.negObjAssertions.isEmpty) = true
    · rw [ite_eq_left hne]
      refine id_bind_const' (P := Q) fun _ => ?_
      split <;> exact hresOk
    · rw [ite_eq_right hne]
      split <;> exact hresOk

/-- Certified satisfiability of a non-critical, non-clashed named class in `runWithABox`. -/
theorem certified_runWithABox_noncritical_sat (c : CoreTBox p) (classes : List IRI)
    {a : IRI} {idx v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical = true)
    (hlook : c.table.lookup (.lit a true) = some idx)
    (hno : (runWithABox c classes (aboxSeeds p)).2.1.state.nodeOf[idx]? = some v)
    (hact : ActiveNode (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i ∧ ∃ x, i.classes a x := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, hholds, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  have hrep : (runWithABox c classes (aboxSeeds p)).2.1.state.rep.getD v 0 = idx :=
    (hcl.nodeOfWf idx v hno).2
  rw [hrep, c.concept_eq_of_getElem? (Table.lookup_spec hlook)] at hholds
  exact ⟨_, hm, _, hholds⟩

/-- Certified ontology satisfiability from any active node in `runWithABox`. -/
theorem certified_runWithABox_sat_of_active (c : CoreTBox p) (classes : List IRI) {v : Nat}
    (hcoreB : certifyCoreProblem c = true)
    (hcert : certifySatClosedStrict c (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical = true)
    (hact : ActiveNode (runWithABox c classes (aboxSeeds p)).2.1.state
      (runWithABox c classes (aboxSeeds p)).2.1.critical v) :
    ∃ (i : Interpretation datatypeMap), p.Models i := by
  have hcore := certifyCoreProblem_sound c hcoreB
  have hcl := certifySatClosedStrict_sound c hcore hcert
  obtain ⟨hm, _, _⟩ := unravel_root_sat_and_complete c hcl hcore hact (certifySatClosedStrict_rootSomeOk c hcore hcert _ hact)
  exact ⟨_, hm⟩

end Sabrina.OWL2.SatGraph.Verification
