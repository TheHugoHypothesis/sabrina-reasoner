import Sabrina.Kernel.SatHelpers
import Sabrina.Kernel.SatCheck

namespace Sabrina.OWL2.SatGraph.Verification

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Interned
open Sabrina.OWL2.SatGraph
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD.Termination

/-! ### 1. Semantic role hierarchy and canonical table invariant -/

abbrev flipRole (r : Sabrina.ALC.OrientedRole) : Sabrina.ALC.OrientedRole := (r.1, !r.2)

/-- Reflexive-transitive-converse closure of `p.rules`. -/
inductive RoleSubStar (p : Problem) : Sabrina.ALC.OrientedRole → Sabrina.ALC.OrientedRole → Prop
  | refl (r) : RoleSubStar p r r
  | step {r₁ r₂ r₃} : RoleSubStar p r₁ r₂ → (r₂, r₃) ∈ p.rules → RoleSubStar p r₁ r₃
  | stepConv {r₁ r₂ r₃} : RoleSubStar p r₁ r₂ →
      (flipRole r₂, flipRole r₃) ∈ p.rules → RoleSubStar p r₁ r₃

/-- A role is chain-affected when some role chain head (or its converse) is below it. -/
def AffectedRole (p : Problem) (r : Sabrina.ALC.OrientedRole) : Prop :=
  ∃ ch ∈ p.chains, RoleSubStar p (ch.head, false) r ∨ RoleSubStar p (ch.head, true) r

/-- Canonical interning invariant: distinct ids decode to distinct concepts and roles,
    and `lookup` / `lookupRole` are complete on all interned entries. -/
structure TableCanon (t : Table) : Prop where
  lookupComplete : ∀ j (h : j < t.concepts.size), t.lookup (t.concepts[j]'h) = some j
  lookupRoleComplete : ∀ r (h : r < t.roles.size), t.lookupRole (t.roles[r]'h) = some r

/-! ### 3. Core-problem conditions and `SatClosed` specification -/

/-- Well-formed core OWL 2 DL problem conditions assumed by the unravelling lemma:
    no keys, role chains of length ≥ 2, and all interned/problem IRIs are core (non-reserved). -/
structure CoreProblem (c : CoreTBox p) : Prop where
  canon : TableCanon c.table
  keysCore : ∀ k ∈ p.keys,
    (∀ r ∈ k.objProps, isCoreObjPropIRI r.1 = true) ∧
    (∀ dp ∈ k.dataProps, isCoreDataPropIRI dp = true)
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

/-- Exact nominal-collapsed upward step from canonical node `u` to canonical node `u'`
    along role id `a` (projection of backward tree edges and backward nominal edges). -/
def CanonUpStep (c : CoreTBox p) (st : State) (crit : Array Bool) (u a u' : Nat) : Prop :=
  ∃ w ρ_in, ActiveNode st crit w ∧ canonNom c st crit w = u ∧
    (ρ_in, u') ∈ (st.inn.getD w #[]).toList ∧ c.index.inverse.getD ρ_in ρ_in = a

/-- Exact nominal-collapsed downward step from canonical node `u` to canonical node `u'`
    along role id `a` (projection of forward tree edges and forward nominal edges). -/
def CanonDownStep (c : CoreTBox p) (st : State) (crit : Array Bool) (u a u' : Nat) : Prop :=
  ∃ e ∈ (st.out.getD u #[]).toList,
    ActiveNode st crit e.target ∧ e.role = a ∧ canonNom c st crit e.target = u'

/-- Exact transpose of `CanonUpStep`: `u` is reached from `u'` via an outgoing edge of `u'`
    (projection of backward tree edges and backward nominal edges `u --a--> u'`). -/
def CanonRevUpStep (c : CoreTBox p) (st : State) (crit : Array Bool) (u' a u : Nat) : Prop :=
  ∃ e ∈ (st.out.getD u' #[]).toList,
    ActiveNode st crit e.target ∧ canonNom c st crit e.target = u ∧
    c.index.inverse.getD e.role e.role = a

/-- Exact transpose of `CanonDownStep`: `u'` is reached from `u` via an incoming edge at a member
    of `u'` (projection of forward tree edges and forward nominal edges `u --a--> u'`). -/
def CanonRevDownStep (c : CoreTBox p) (st : State) (crit : Array Bool) (u' a u : Nat) : Prop :=
  ∃ w, ActiveNode st crit w ∧ canonNom c st crit w = u' ∧
    (a, u) ∈ (st.inn.getD w #[]).toList

/-- Self-returning automaton state transitions at canonical node `u` staying inside the
    non-nominal tree rooted at `u`: loops, transitive composition, and group-matched
    downward-then-upward excursions through a non-nominal child. -/
inductive RoundTrip (c : CoreTBox p) (st : State) (crit : Array Bool) (auto : RoleAuto) :
    Nat → Nat → Nat → Prop
  | refl (u q : Nat) : RoundTrip c st crit auto u q q
  | loop {u q1 a q2 : Nat} :
      a ∈ st.loops.getD u {} →
      (auto.step.getD q1 {})[a]? = some q2 →
      RoundTrip c st crit auto u q1 q2
  | trans {u q1 q2 q3 : Nat} :
      RoundTrip c st crit auto u q1 q2 →
      RoundTrip c st crit auto u q2 q3 →
      RoundTrip c st crit auto u q1 q3
  | excursion {u q1 qa qb q2 : Nat} {e1 e2 : WitnessEdge} :
      e1 ∈ (st.out.getD u #[]).toList →
      e2 ∈ (st.out.getD u #[]).toList →
      e1.group = e2.group →
      ActiveNode st crit e1.target →
      ¬ hasPosNom c st e1.target →
      (auto.step.getD q1 {})[e1.role]? = some qa →
      RoundTrip c st crit auto e1.target qa qb →
      (auto.step.getD qb {})[c.index.inverse.getD e2.role e2.role]? = some q2 →
      RoundTrip c st crit auto u q1 q2

/-- Tree-exact co-inductive safe-set closure of universal `∀ρ'.g` at node `v` under a certified
    `RoleAuto` over nominal-collapsed tree walks (`dir = false`: Up+Down allowed; `dir = true`:
    Down-only, blocking spurious V-paths across distinct parents of a shared non-nominal node). -/
def TreeAutoAllClosed (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (v ρ' g : Nat) : Prop :=
  ∃ R : Nat → Nat → Bool → Prop,
    R (canonNom c st crit v) (auto.init.getD ρ' 0) false ∧
    (∀ u q d, R u q d → auto.nullable.getD q false = true → g ∈ st.labels.getD u {}) ∧
    (∀ u q q' d, R u q d → RoundTrip c st crit auto u q q' → R u q' d) ∧
    (∀ u q, R u q false → ∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
      CanonUpStep c st crit u a u' →
      ∀ q', (auto.step.getD q {})[a]? = some q' → R u' q' false) ∧
    (∀ u q d, R u q d → ∀ a u', ActiveNode st crit u' → canonNom c st crit u' = u' →
      CanonDownStep c st crit u a u' →
      ∀ q', (auto.step.getD q {})[a]? = some q' →
      (hasPosNom c st u' → R u' q' false) ∧ (¬ hasPosNom c st u' → R u' q' true))

/-- Tree-exact backward-closed refutation certificate showing no active tree-unravelled path in
    `RoleAuto` from `(canonNom v, init[r])` can witness `∃r.f`. -/
def TreeAutoExistClosed (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (v r f : Nat) : Prop :=
  ∃ B : Nat → Nat → Bool → Prop,
    ¬ B (canonNom c st crit v) (auto.init.getD r 0) false ∧
    (∀ u q d, ActiveNode st crit u → canonNom c st crit u = u →
      AutoReach auto (auto.init.getD r 0) q →
      auto.nullable.getD q false = true → f ∈ st.labels.getD u {} → B u q d) ∧
    (∀ u q q' d, ActiveNode st crit u → canonNom c st crit u = u →
      AutoReach auto (auto.init.getD r 0) q →
      RoundTrip c st crit auto u q q' → B u q' d → B u q d) ∧
    (∀ u u' a q q', ActiveNode st crit u → canonNom c st crit u = u →
      ActiveNode st crit u' → canonNom c st crit u' = u' →
      AutoReach auto (auto.init.getD r 0) q →
      CanonRevUpStep c st crit u' a u → (auto.step.getD q {})[a]? = some q' →
      B u' q' false → B u q false) ∧
    (∀ u u' a q q' d, ActiveNode st crit u → canonNom c st crit u = u →
      ActiveNode st crit u' → canonNom c st crit u' = u' →
      AutoReach auto (auto.init.getD r 0) q →
      CanonRevDownStep c st crit u' a u → (auto.step.getD q {})[a]? = some q' →
      ((hasPosNom c st u' ∧ B u' q' false) ∨ (¬ hasPosNom c st u' ∧ B u' q' true)) →
      B u q d)

/-- Either collapsed or tree-exact universal automaton closure. -/
abbrev AnyAutoAllClosed (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (v ρ' g : Nat) : Prop :=
  AutoAllClosed c st crit auto v ρ' g ∨ TreeAutoAllClosed c st crit auto v ρ' g

/-- Either collapsed or tree-exact existential automaton refutation closure. -/
abbrev AnyAutoExistClosed (c : CoreTBox p) (st : State) (crit : Array Bool)
    (auto : RoleAuto) (v r f : Nat) : Prop :=
  AutoExistClosed c st crit auto v r f ∨ TreeAutoExistClosed c st crit auto v r f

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
    (via an incoming edge `(ρ', u)`) carries `f`, and either `ρ` is a super-role of `ρ'⁻` directly
    or every outgoing edge `e` from `u` to `v` shares its group with some `e'` (`e.count ≤ e'.count`)
    whose inverse role satisfies `e'.role⁻ ⊑ ρ`. In the tree unravelling every copy of `v` other
    than the root is a child of a copy of such a `u` carrying every role in `e.group`, so the
    parent witnesses `∃ρ.f`; the root case is excluded by `RootSomeOk`. -/
def PredSome (c : CoreTBox p) (st : State) (crit : Array Bool) (v ρ f : Nat) : Prop :=
  ¬ hasPosNom c st v ∧
  (∃ ρ' u, (ρ', u) ∈ (st.inn.getD v #[]).toList ∧ ActiveNode st crit u) ∧
  ∀ ρ' u, (ρ', u) ∈ (st.inn.getD v #[]).toList → ActiveNode st crit u →
    f ∈ st.labels.getD u {} ∧
    (ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ' ρ') #[]).toList ∨
     ∀ e ∈ (st.out.getD u #[]).toList, e.target = v →
       ∃ e' ∈ (st.out.getD u #[]).toList,
         e'.group = e.group ∧ e.count ≤ e'.count ∧
         ρ ∈ (c.index.superRoles.getD (c.index.inverse.getD e'.role e'.role) #[]).toList)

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
  | .dataMin (n + 1) dp dr =>
    dr.isSROIQD &&
    decide ((sol.filter fun e => e.1 == dp && e.2.1 == 0 && evalDataRange dr e.2.2).length < n + 1)
  | _ => false

/-- What labels must say about a concept `k` that holds: `k` itself or, if `k` is only ever the whole left side of
axioms, what these conclude. -/
def Covers (c : CoreTBox p) (lab : Std.HashSet Nat) (k : Nat) : Prop :=
  k ∈ lab ∨ ((∀ e ∈ c.tbox.toList, PosSubterm c.table e.1 k → e.1 = k) ∧ ∀ e ∈ c.tbox.toList, e.1 = k → e.2 ∈ lab)

theorem Covers.congr {c : CoreTBox p} {lab lab' : Std.HashSet Nat} {k : Nat} (h : Covers c lab k)
    (hiff : ∀ j, j ∈ lab ↔ j ∈ lab') : Covers c lab' k :=
  h.imp (hiff k).mp fun h => ⟨h.1, fun e he hek => (hiff e.2).mp (h.2 e he hek)⟩

/-- A proper part of a left side must be a label. -/
theorem Covers.mem {c : CoreTBox p} {lab : Std.HashSet Nat} {k : Nat} (h : Covers c lab k) {e : Nat × Nat}
    (he : e ∈ c.tbox.toList) (hsub : PosSubterm c.table e.1 k) (hne : e.1 ≠ k) : k ∈ lab :=
  h.elim id fun h => absurd (h.1 e he hsub) hne

/-- Per-node solved data edges from `solveDataCSP`. -/
def nodeDataSol (c : CoreTBox p) (st : State) (v : Nat) : List DataEdge :=
  let ds := nodeData c.table st v
  if ds.isEmpty then []
  else (solveDataCSP (mkSubjectsDataCSP p [(0, ds)] [])).getD []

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
    (∃ auto, RoleAutoCert c auto ∧ AnyAutoAllClosed c st crit auto v ρ' g) ∨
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
      ∀ ρ u, ActiveNode st crit u →
        (ρ, u) ∈ (st.inn.getD v #[]).toList →
        s ∈ (c.index.superRoles.getD (c.index.inverse.getD ρ ρ) #[]).toList →
        (∃ nd ∈ st.labels.getD u {}, c.concept nd = (c.concept d).dual) ∨
        (hasPosNom c st u ∧
          ∃ r, ActiveNode st crit r ∧
            (∃ j0 ∈ st.labels.getD v {}, ∃ a0, c.table.nodes.getD j0 .top = .atom (.nom a0 true) ∧
              st.nodeOf[j0]? = some r) ∧
            (∀ jn ∈ st.labels.getD v {}, ∀ a r', c.table.nodes.getD jn .top = .atom (.nom a true) →
              st.nodeOf[jn]? = some r' → r ≤ r') ∧
            ((s ∈ st.loops.getD r {} ∧
                (u = r ∨
                  ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
                    jn ∈ st.labels.getD r {})) ∨
              ∃ e' ∈ (st.out.getD r #[]).toList,
                s ∈ (c.index.superRoles.getD e'.role #[]).toList ∧
                (e'.target = u ∨
                  ∃ jn ∈ st.labels.getD u {}, ∃ a, c.table.nodes.getD jn .top = .atom (.nom a true) ∧
                    jn ∈ st.labels.getD e'.target {})))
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
    isPosDataConcept (c.concept k) = true →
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
       ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto v r f) ∨
     (AffectedRole p (c.role r) ∧
       (st.out.getD v #[] ≠ #[] ∨ st.inn.getD v #[] ≠ #[] ∨ ∃ ρ, ρ ∈ st.loops.getD v {}) ∧
       ¬ ∃ auto, RoleAutoCert c auto ∧ AnyAutoExistClosed c st crit auto v r f)) →
    Covers c (st.labels.getD v {}) k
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
    ¬ AffectedRole p (rab.1, false) ∧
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
  -- 9. HasKey closure on distinct active nodes
  keysClosed : ∀ k ∈ p.keys, ∀ u v, ActiveNode st crit u → ActiveNode st crit v → u ≠ v →
    (∃ nd ∈ st.labels.getD u {}, c.concept nd = k.cls.dual) ∨
    (∃ nd ∈ st.labels.getD v {}, c.concept nd = k.cls.dual) ∨
    (∃ dp ∈ k.dataProps, ∀ val : Value,
      ¬ ((dp, 0, val) ∈ nodeDataSol c st u ∧ (dp, 0, val) ∈ nodeDataSol c st v)) ∨
    (∃ r ∈ k.objProps, ¬ AffectedRole p r ∧
      ∃ ρ, c.table.lookupRole r = some ρ ∧
        ∀ w, ActiveNode st crit w →
          ρ ∉ st.loops.getD w {} ∧
          (∀ e ∈ (st.out.getD w #[]).toList,
            ρ ∉ (c.index.superRoles.getD e.role #[]).toList ∧
            ρ ∉ (c.index.superRoles.getD (c.index.inverse.getD e.role e.role) #[]).toList))

/-- Root condition for the tree unravelling at `v₀`: every existential label of `v₀` is witnessed
    by a self-loop or an outgoing edge (the root has no parent, so `PredSome` cannot be used there). -/
def RootSomeOk (c : CoreTBox p) (st : State) (crit : Array Bool) (v₀ : Nat) : Prop :=
  (∀ j ∈ st.labels.getD v₀ {}, ∀ ρ f, c.table.nodes.getD j .top = .some ρ f →
    (ρ ∈ st.loops.getD v₀ {} ∧ f ∈ st.labels.getD v₀ {}) ∨
    ∃ e ∈ (st.out.getD v₀ #[]).toList,
      ρ ∈ (c.index.superRoles.getD e.role #[]).toList ∧ f ∈ st.labels.getD e.target {}) ∧
  (∀ j ∈ st.labels.getD v₀ {}, ∀ n ρ f, c.table.nodes.getD j .top = .min n ρ f → n ≥ 1 →
    MinOld c st crit v₀ n ρ f)

end Sabrina.OWL2.SatGraph.Verification
