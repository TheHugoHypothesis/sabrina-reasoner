import Std.Data.HashSet
import Std.Data.HashMap
import Sabrina.Frontend.Preprocess.PackedIndex
import Sabrina.Semantics.SROIQD.Semantics
import Sabrina.Logics.RoleChains.Model
import Proofs.Semantics.SROIQD.Semantics

/-! Finite model checker for unified SROIQ(D) problems, proved sound directly
    against OWL 2 Direct Semantics over the 33-datatype map. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole)
open Sabrina.RoleChains (Graph checkRoleAxioms)
open Sabrina.OWL2.Datatypes (Value datatypeMap decodeLiteral)
open Sabrina.OWL2.DataRanges (compile Compiled)

/-- Positive atomic, nominal, self, and data-value conjunctions (of arbitrary arity)
    can be tested directly against node labels without splitting inactive antecedents. -/
def Concept.absorptionPremises : Concept → Option (List Concept)
  | .top => Option.some []
  | .lit a true => Option.some [.atom a]
  | .nom ind true => Option.some [.nom ind true]
  | .self r true => Option.some [.self r true]
  | .dataValue dp l true => Option.some [.dataValue dp l true]
  | .conj a b => do
    let pa ← a.absorptionPremises
    let pb ← b.absorptionPremises
    return pa ++ pb
  | _ => none

theorem Concept.absorptionPremises_sound {c : Concept} {ps : List Concept}
    (h : c.absorptionPremises = Option.some ps) (i : Interpretation datatypeMap) (x : i.Object)
    (hp : ∀ d ∈ ps, holds i x d) : holds i x c := by
  induction c generalizing ps with
  | top => trivial
  | lit a b =>
    cases b <;> simp [Concept.absorptionPremises] at h
    subst ps
    exact hp _ (by simp)
  | nom ind b =>
    cases b <;> simp [Concept.absorptionPremises] at h
    subst ps
    exact hp _ (by simp)
  | self r b =>
    cases b <;> simp [Concept.absorptionPremises] at h
    subst ps
    exact hp _ (by simp)
  | dataValue dp l b =>
    cases b <;> simp [Concept.absorptionPremises] at h
    subst ps
    exact hp _ (by simp)
  | conj a b iha ihb =>
    simp only [Concept.absorptionPremises, bind, Option.bind, pure] at h
    cases ha : a.absorptionPremises with
    | none => rw [ha] at h; cases h
    | some pa =>
      rw [ha] at h; dsimp only at h
      cases hb : b.absorptionPremises with
      | none => rw [hb] at h; cases h
      | some pb =>
        rw [hb] at h; dsimp only at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨iha ha fun d hd => hp d (List.mem_append_left _ hd),
               ihb hb fun d hd => hp d (List.mem_append_right _ hd)⟩
  | _ => simp [Concept.absorptionPremises] at h

/-- Extract a finite disjunction of positive nominals `(a₁ ⊔ … ⊔ aₖ)` (including a singleton `{a}`). -/
def Concept.nominalDisj? : Concept → Option (List Individual)
  | .nom a true => Option.some [a]
  | .disj a b => do
    let ia ← a.nominalDisj?
    let ib ← b.nominalDisj?
    return ia ++ ib
  | _ => none

/-- Extract a nominal guard `(inds, rest)` from a nominal-anchored antecedent such as
    `{a} ⊓ B` or `({a₁} ⊔ … ⊔ {aₖ}) ⊓ B`, where `B` may be an arbitrary complex concept. -/
def Concept.nominalGuard? : Concept → Option (List Individual × Concept)
  | .nom a true => Option.some ([a], .top)
  | .disj a b => (Concept.nominalDisj? (.disj a b)).map (·, .top)
  | .conj a b =>
    match a.nominalDisj? with
    | Option.some inds => Option.some (inds, b)
    | Option.none =>
      match b.nominalDisj? with
      | Option.some inds => Option.some (inds, a)
      | Option.none =>
        match a.nominalGuard? with
        | Option.some (inds, rest) => Option.some (inds, if rest == .top then b else .conj rest b)
        | Option.none =>
          match b.nominalGuard? with
          | Option.some (inds, rest) => Option.some (inds, if rest == .top then a else .conj a rest)
          | Option.none => Option.none
  | _ => Option.none

/-- Prefer the whole antecedent if it is already labelled, otherwise try
    unfolding the positive atomic/nominal premises of an absorbable conjunction. -/
def Concept.triggeringPremises (c : Concept) (known : Concept → Bool)
    (absorb : Bool := true) :
    Option { ps : List Concept // (∀ d ∈ ps, known d = true) ∧
      ∀ (i : Interpretation datatypeMap) (x : i.Object), (∀ d ∈ ps, holds i x d) → holds i x c } :=
  if hc : known c then
    Option.some ⟨[c], fun _ hd => (List.mem_singleton.mp hd).symm ▸ hc,
      fun _ _ hp => hp c (List.mem_singleton_self _)⟩
  else if absorb then
    match h : c.absorptionPremises with
    | none => none
    | .some ps =>
      if hp : ps.all known then
        Option.some ⟨ps, List.all_eq_true.mp hp, Concept.absorptionPremises_sound h⟩
      else none
  else none

/-- Positive/existential concepts that evaluate to `false` in the minimal canonical model
    unless explicitly witnessed in the tableau branch. Used to defer inactive GCIs in
    `undecidedGCI` until `tryBranchModel` checks the candidate model. -/
def Concept.isDeferrable : Concept → Bool
  | .top | .bottom => true
  | .lit _ true | .nom _ true | .self _ true | .dataValue _ _ true => true
  | .some _ _ | .dataSome _ _ => true
  | .conj a b => a.isDeferrable || b.isDeferrable
  | .disj a b => a.isDeferrable && b.isDeferrable
  | _ => false

/-- A local contradiction with explicit label dependencies. Its proof holds at
    any object in any model of the problem, regardless of the branch's node IDs. -/
structure NodeClash (p : Problem) where
  node : Nat
  premises : List Concept
  sound : ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
    (∀ c ∈ premises, holds i x c) → False

def NodeClash.bottom (p : Problem) (node : Nat) : NodeClash p :=
  ⟨node, [.bottom], fun _ _ _ hs => hs .bottom (by simp)⟩

def NodeClash.dual (p : Problem) (node : Nat) (c : Concept) : NodeClash p :=
  ⟨node, [c, c.dual], fun i _ x hs => (holds_dual i x c).mp (hs _ (by simp)) (hs _ (by simp))⟩

/-- Premises and alternatives of a rule that adds a label to one node. This
    information lets search discharge a choice from a downstream conflict. -/
structure LocalLabelRule (p : Problem) where
  node : Nat
  premises : List Concept
  alternatives : List Concept
  sound : ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
    (∀ c ∈ premises, holds i x c) → ∃ c ∈ alternatives, holds i x c

def LocalLabelRule.unary {p : Problem} (node : Nat) (ps : List Concept) (c : Concept)
    (deriveLabel : ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
      (∀ d ∈ ps, holds i x d) → holds i x c) : LocalLabelRule p :=
  ⟨node, ps, [c], fun i hm x hp => ⟨c, by simp, deriveLabel i hm x hp⟩⟩

def LocalLabelRule.binary {p : Problem} (node : Nat) (ps : List Concept) (a b : Concept)
    (deriveChoice : ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
      (∀ d ∈ ps, holds i x d) → holds i x a ∨ holds i x b) : LocalLabelRule p :=
  ⟨node, ps, [a, b], fun i hm x hp => by
    rcases deriveChoice i hm x hp with ha | hb
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩⟩

def LocalLabelRule.gci {p : Problem} (node : Nat) (q : Inclusion) (hq : q ∈ p.tbox) :
    LocalLabelRule p :=
  .binary node [] q.sub.dual q.sup fun i hm x _ => by
    classical
    by_cases hs : holds i x q.sub
    · exact .inr (hm.tbox q hq x hs)
    · exact .inl ((holds_dual i x q.sub).mpr hs)

def LocalLabelRule.split (p : Problem) (node : Nat) (c : Concept) : LocalLabelRule p :=
  .binary node [] c c.dual fun i _ x _ => by
    classical
    by_cases h : holds i x c
    · exact .inl h
    · exact .inr ((holds_dual i x c).mpr h)

private def dischargeAlternatives {p : Problem} (node : Nat) :
    (alternatives : List Concept) → List (Option (NodeClash p)) →
    Option { ps : List Concept // ∀ (i : Interpretation datatypeMap), p.Models i → ∀ x : i.Object,
      (∀ c ∈ ps, holds i x c) → ∀ c ∈ alternatives, ¬ holds i x c }
  | [], [] => some ⟨[], fun _ _ _ _ _ hc => nomatch hc⟩
  | a :: as, some clash :: rest => do
    if clash.node != node then none else
      let remaining ← dischargeAlternatives node as rest
      let ps := clash.premises.filter (· != a) ++ remaining.val
      return ⟨ps, fun i hm x hp c hc hholds => by
        rcases List.mem_cons.mp hc with rfl | hc
        · apply clash.sound i hm x
          intro d hd
          if he : d = c then exact he ▸ hholds
          else exact hp d (List.mem_append_left _ (List.mem_filter.mpr ⟨hd, by simp [he]⟩))
        · exact remaining.property i hm x (fun d hd => hp d (List.mem_append_right _ hd)) c hc hholds⟩
  | _, _ => none

/-- Resolve a local conflict in every alternative against the rule that split them. -/
def LocalLabelRule.resolve {p : Problem} (rule : LocalLabelRule p)
    (clashes : List (Option (NodeClash p))) : Option (NodeClash p) := do
  let remaining ← dischargeAlternatives rule.node rule.alternatives clashes
  return ⟨rule.node, (rule.premises ++ remaining.val).eraseDups, fun i hm x hp => by
    have labels (c : Concept) (hc : c ∈ rule.premises ++ remaining.val) : holds i x c :=
      hp c (List.mem_eraseDups.mpr hc)
    obtain ⟨c, hc, holdsC⟩ := rule.sound i hm x (fun c hc => labels c (List.mem_append_left _ hc))
    exact remaining.property i hm x (fun c hc => labels c (List.mem_append_right _ hc)) c hc holdsC⟩

structure SROIQDModel where
  graph : Graph
  nominals : List (IRI × graph.World) := []
  anons : List ((String × String) × graph.World) := []
  dataEdges : List (IRI × graph.World × Value) := []

def SROIQDModel.nomVal (m : SROIQDModel) (a : IRI) : m.graph.World :=
  (m.nominals.lookup a).getD ⟨0, Nat.zero_lt_succ _⟩

def SROIQDModel.anonVal (m : SROIQDModel) (k : String × String) : m.graph.World :=
  (m.anons.lookup k).getD ⟨0, Nat.zero_lt_succ _⟩

def SROIQDModel.indVal (m : SROIQDModel) : Individual → m.graph.World
  | .named a => m.nomVal a
  | .anonymous doc lid => m.anonVal (doc, lid)

def SROIQDModel.isNamedWorld (m : SROIQDModel) (x : m.graph.World) : Bool :=
  (x.val == 0) || m.nominals.any (fun (_, w) => w == x)

private theorem isNamedWorld_nomVal (m : SROIQDModel) (a : IRI) :
    m.isNamedWorld (m.nomVal a) = true := by
  unfold SROIQDModel.isNamedWorld SROIQDModel.nomVal
  cases h : m.nominals.lookup a with
  | none => simp
  | some w =>
    simp only [Option.getD_some, Bool.or_eq_true, List.any_eq_true]
    right
    have hmem : (a, w) ∈ m.nominals := by
      have aux : ∀ xs : List (IRI × m.graph.World), xs.lookup a = some w → (a, w) ∈ xs := fun xs hx => by
        induction xs with
        | nil => simp [List.lookup] at hx
        | cons hd tail ih =>
          rcases hd with ⟨k, v⟩
          simp only [List.lookup] at hx
          cases hb : (a == k) with
          | true =>
            simp only [hb, Option.some.injEq] at hx
            have hk := beq_iff_eq.mp hb; subst hk hx; exact List.mem_cons_self ..
          | false =>
            simp only [hb] at hx; exact List.mem_cons_of_mem _ (ih hx)
      exact aux m.nominals h
    exact ⟨(a, w), hmem, beq_self_eq_true w⟩

def SROIQDModel.hasDataEdge (m : SROIQDModel) (dp : IRI) (x : m.graph.World) (v : Value) : Bool :=
  m.dataEdges.any fun (r, w, val) => r == dp && w == x && val == v

def SROIQDModel.dataValues (m : SROIQDModel) (dp : IRI) (x : m.graph.World) : List Value :=
  (m.dataEdges.filterMap fun (r, w, val) =>
    if r == dp && w == x then some val else none).eraseDups

abbrev SROIQDModel.toInterpretation (m : SROIQDModel) : Interpretation datatypeMap where
  Object := m.graph.World
  objectNonempty := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  Data := Option Value
  dataNonempty := ⟨none⟩
  embedValue := some
  embedValue_injective := Option.some.inj
  classes r x := if r = thing then True else if r = nothing then False else m.graph.atom r x = true
  objectProperties r x y :=
    if r = topObjectProperty then True else if r = bottomObjectProperty then False
    else m.graph.edge r x y = true
  dataProperties r x y :=
    if r = topDataProperty then True else if r = bottomDataProperty then False
    else ∃ v, y = some v ∧ m.hasDataEdge r x v = true
  individuals := m.indVal
  datatypes t y := t = literalDatatype ∨ ∃ v, datatypeMap.valueSpace t v ∧ some v = y
  literalValue l := decodeLiteral l
  lexicalAgreement := fun _ _ h => h
  named x := m.isNamedWorld x = true
  namedIndividual a := isNamedWorld_nomVal m a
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
  literalDatatypeExt := by simp
  datatypeAgreement := by
    intro t ht y
    have hn : t ≠ literalDatatype := fun e => datatypeMap.literal_not_builtin (e ▸ ht)
    simp [hn]; exact Iff.rfl

def isOrdinaryClass (r : IRI) : Bool := r != thing && r != nothing

def isOrdinaryObjProp (r : IRI) : Bool := r != topObjectProperty && r != bottomObjectProperty

def isOrdinaryDataProp (r : IRI) : Bool := r != topDataProperty && r != bottomDataProperty

def evalOriented (g : Graph) (r : OrientedRole) (x y : g.World) : Bool :=
  if r.2 then g.edge r.1 y x else g.edge r.1 x y

/-- Executable evaluation of an SROIQ(D) concept on a finite model.
    Returns `some b` when all referenced symbols are ordinary and all data
    ranges compile; `none` rejects the model conservatively. -/
def eval? (m : SROIQDModel) (x : m.graph.World) : Concept → Option Bool
  | .top => some true
  | .bottom => some false
  | .lit p sign =>
    if isOrdinaryClass p then some (if sign then m.graph.atom p x else !m.graph.atom p x)
    else none
  | .nom a sign => some (if sign then x == m.indVal a else x != m.indVal a)
  | .self r sign =>
    if isOrdinaryObjProp r.1 then
      some (if sign then evalOriented m.graph r x x else !evalOriented m.graph r x x)
    else none
  | .conj a b => do return (← eval? m x a) && (← eval? m x b)
  | .disj a b => do return (← eval? m x a) || (← eval? m x b)
  | .some r c =>
    if isOrdinaryObjProp r.1 then
      -- `c` is evaluated only at `r`-successors, so nested restrictions cost the edges they
      -- follow rather than `|worlds|` per level.
      (m.graph.worlds.mapM fun y => if evalOriented m.graph r x y then eval? m y c else some false).map (·.any id)
    else none
  | .all r c =>
    if isOrdinaryObjProp r.1 then
      (m.graph.worlds.mapM fun y => if evalOriented m.graph r x y then eval? m y c else some true).map (·.all id)
    else none
  | .min n r c =>
    if isOrdinaryObjProp r.1 then
      (m.graph.worlds.mapM fun y => (eval? m y c).map fun b => (y, evalOriented m.graph r x y && b)).map
        fun vals => decide (n ≤ (vals.filter Prod.snd).length)
    else none
  | .max n r c =>
    if isOrdinaryObjProp r.1 then
      (m.graph.worlds.mapM fun y => (eval? m y c).map fun b => (y, evalOriented m.graph r x y && b)).map
        fun vals => !decide (n + 1 ≤ (vals.filter Prod.snd).length)
    else none
  | .dataSome dp d =>
    if isOrdinaryDataProp dp then (compile d).map fun c => (m.dataValues dp x).any c.holds
    else none
  | .dataAll dp d =>
    if isOrdinaryDataProp dp then (compile d).map fun c => (m.dataValues dp x).all c.holds
    else none
  | .dataValue dp l sign =>
    if isOrdinaryDataProp dp then
      (decodeLiteral l).map fun v => if sign then m.hasDataEdge dp x v else !m.hasDataEdge dp x v
    else none
  | .dataMin n dp d =>
    if isOrdinaryDataProp dp then
      (compile d).map fun c => decide (n ≤ ((m.dataValues dp x).filter c.holds).length)
    else none
  | .dataMax n dp d =>
    if isOrdinaryDataProp dp then
      (compile d).map fun c => !decide (n + 1 ≤ ((m.dataValues dp x).filter c.holds).length)
    else none

def setOfList {α : Type} [BEq α] [Hashable α] (xs : List α) : Std.HashSet α :=
  xs.foldl (fun s a => s.insert a) {}

def groupList {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) :
    Std.HashMap α (List β) :=
  xs.foldl (fun m (k, v) => m.insert k (v :: m.getD k [])) {}

def lookupMap {α β : Type} [BEq α] [Hashable α] (xs : List (α × β)) : Std.HashMap α β :=
  xs.foldr (fun (k, v) m => m.insert k v) {}

structure ModelIndex (m : SROIQDModel) where
  atomSet : PackedIndex m.graph.World String
  edgeSet : PackedIndex (m.graph.World × m.graph.World) String
  atomWorlds : Std.HashMap String (List m.graph.World)
  outAdj : Std.HashMap (String × m.graph.World) (List m.graph.World)
  inAdj : Std.HashMap (String × m.graph.World) (List m.graph.World)
  edgesByRole : Std.HashMap String (List (m.graph.World × m.graph.World))
  edgeSources : Std.HashMap OrientedRole (List m.graph.World)
  dataByPropWorld : Std.HashMap (IRI × m.graph.World) (List Value)
  dataSources : Std.HashMap IRI (List m.graph.World)
  nomMap : Std.HashMap IRI m.graph.World
  anonMap : Std.HashMap (String × String) m.graph.World
  namedWorldSet : Std.HashSet m.graph.World

def ModelIndex.build (m : SROIQDModel) : ModelIndex m :=
  { atomSet := PackedIndex.ofList (m.graph.atoms.map Prod.swap)
    edgeSet := PackedIndex.ofList (m.graph.edges.map Prod.swap)
    atomWorlds := groupList m.graph.atoms
    outAdj := groupList (m.graph.edges.map fun (r, x, y) => ((r, x), y))
    inAdj := groupList (m.graph.edges.map fun (r, x, y) => ((r, y), x))
    edgesByRole := groupList (m.graph.edges.map fun (r, x, y) => (r, (x, y)))
    edgeSources := groupList (m.graph.edges.flatMap fun (r, x, y) => [((r, false), x), ((r, true), y)])
    dataByPropWorld := groupList (m.dataEdges.map fun (dp, w, v) => ((dp, w), v))
    dataSources := groupList (m.dataEdges.map fun (dp, w, _) => (dp, w))
    nomMap := lookupMap m.nominals
    anonMap := lookupMap m.anons
    namedWorldSet := setOfList (m.nominals.map Prod.snd) }

def ModelIndex.indVal {m : SROIQDModel} (idx : ModelIndex m) : Individual → m.graph.World
  | .named a => idx.nomMap.getD a ⟨0, Nat.zero_lt_succ _⟩
  | .anonymous doc lid => idx.anonMap.getD (doc, lid) ⟨0, Nat.zero_lt_succ _⟩

def ModelIndex.hasOriented {m : SROIQDModel} (idx : ModelIndex m)
    (r : OrientedRole) (x y : m.graph.World) : Bool :=
  if r.2 then idx.edgeSet.containsAt (y, x) r.1 else idx.edgeSet.containsAt (x, y) r.1

def ModelIndex.neighbors {m : SROIQDModel} (idx : ModelIndex m)
    (r : OrientedRole) (x : m.graph.World) : List m.graph.World :=
  if r.2 then idx.inAdj.getD (r.1, x) [] else idx.outAdj.getD (r.1, x) []

def ModelIndex.dataVals {m : SROIQDModel} (idx : ModelIndex m)
    (dp : IRI) (x : m.graph.World) : List Value :=
  (idx.dataByPropWorld.getD (dp, x) []).eraseDups

def ModelIndex.isNamedWorld {m : SROIQDModel} (idx : ModelIndex m) (x : m.graph.World) : Bool :=
  (x.val == 0) || idx.namedWorldSet.contains x

def evalFast? {m : SROIQDModel} (idx : ModelIndex m) (x : m.graph.World) :
    Concept → Option Bool
  | .top => some true
  | .bottom => some false
  | .lit p sign =>
    if isOrdinaryClass p then some (if sign then idx.atomSet.containsAt x p else !idx.atomSet.containsAt x p)
    else none
  | .nom a sign => some (if sign then x == idx.indVal a else x != idx.indVal a)
  | .self r sign =>
    if isOrdinaryObjProp r.1 then
      some (if sign then idx.hasOriented r x x else !idx.hasOriented r x x)
    else none
  | .conj a b => do
    match ← evalFast? idx x a with
    | false => return false
    | true => evalFast? idx x b
  | .disj a b => do
    match ← evalFast? idx x a with
    | true => return true
    | false => evalFast? idx x b
  | .some r c =>
    if isOrdinaryObjProp r.1 then
      let rec goSome : List m.graph.World → Option Bool
        | [] => some false
        | y :: ys => do
          match ← evalFast? idx y c with
          | true => return true
          | false => goSome ys
      goSome (idx.neighbors r x)
    else none
  | .all r c =>
    if isOrdinaryObjProp r.1 then
      let rec goAll : List m.graph.World → Option Bool
        | [] => some true
        | y :: ys => do
          match ← evalFast? idx y c with
          | false => return false
          | true => goAll ys
      goAll (idx.neighbors r x)
    else none
  | .min n r c =>
    if isOrdinaryObjProp r.1 then
      ((idx.neighbors r x).eraseDups.mapM fun y => evalFast? idx y c).map fun bs =>
        decide (n ≤ (bs.filter id).length)
    else none
  | .max n r c =>
    if isOrdinaryObjProp r.1 then
      ((idx.neighbors r x).eraseDups.mapM fun y => evalFast? idx y c).map fun bs =>
        !decide (n + 1 ≤ (bs.filter id).length)
    else none
  | .dataSome dp d =>
    if isOrdinaryDataProp dp then (compile d).map fun c => (idx.dataVals dp x).any c.holds
    else none
  | .dataAll dp d =>
    if isOrdinaryDataProp dp then (compile d).map fun c => (idx.dataVals dp x).all c.holds
    else none
  | .dataValue dp l sign =>
    if isOrdinaryDataProp dp then
      (decodeLiteral l).map fun v =>
        let has := (idx.dataVals dp x).contains v
        if sign then has else !has
    else none
  | .dataMin n dp d =>
    if isOrdinaryDataProp dp then
      (compile d).map fun c => decide (n ≤ ((idx.dataVals dp x).filter c.holds).length)
    else none
  | .dataMax n dp d =>
    if isOrdinaryDataProp dp then
      (compile d).map fun c => !decide (n + 1 ≤ ((idx.dataVals dp x).filter c.holds).length)
    else none

def gciAnchorWorlds {m : SROIQDModel} (idx : ModelIndex m) :
    Concept → Option (List m.graph.World)
  | .nom a true => some [idx.indVal a]
  | .lit p true => if isOrdinaryClass p then some (idx.atomWorlds.getD p []) else none
  | .some r _ => if isOrdinaryObjProp r.1 then some (idx.edgeSources.getD r []) else none
  | .dataSome dp _ => if isOrdinaryDataProp dp then some (idx.dataSources.getD dp []) else none
  | .conj a b => gciAnchorWorlds idx a <|> gciAnchorWorlds idx b
  | _ => none

def walkTargets {m : SROIQDModel} (idx : ModelIndex m) (x : m.graph.World) :
    List OrientedRole → List m.graph.World
  | [] => [x]
  | r :: rs => (idx.neighbors r x).flatMap fun y => walkTargets idx y rs

def checkChainFast {m : SROIQDModel} (idx : ModelIndex m) (c : RoleChains.Chain) : Bool :=
  match c.body with
  | [] => m.graph.worlds.all fun x => idx.edgeSet.containsAt (x, x) c.head
  | r0 :: rs =>
    (idx.edgesByRole.getD r0.1 []).all fun (u, v) =>
      let x := if r0.2 then v else u
      let mid := if r0.2 then u else v
      (walkTargets idx mid rs).all fun y => idx.edgeSet.containsAt (x, y) c.head

def checkGCIFast {m : SROIQDModel} (idx : ModelIndex m) (q : Inclusion) : Bool :=
  let checkAt (x : m.graph.World) : Bool :=
    match evalFast? idx x q.sub with
    | some false => true
    | some true => evalFast? idx x q.sup == some true
    | none => false
  match q.sub, q.sup with
  | .top, .all r _ =>
    if isOrdinaryObjProp r.1 then (idx.edgeSources.getD r []).all checkAt
    else m.graph.worlds.all checkAt
  | .top, .max _ r _ =>
    if isOrdinaryObjProp r.1 then (idx.edgeSources.getD r []).all checkAt
    else m.graph.worlds.all checkAt
  | _, _ =>
    match gciAnchorWorlds idx q.sub with
    | some ws => ws.all checkAt
    | none => m.graph.worlds.all checkAt

/-- Evaluate the key's class once per world. Only named instances of that
    class can share a key, so they are the only worlds paired below. -/
def checkKeyFast {m : SROIQDModel} (idx : ModelIndex m) (k : KeyAxiom) : Bool :=
  let evaluated := m.graph.worlds.map fun x => (x, evalFast? idx x k.cls)
  if evaluated.any (fun (_, b) => b.isNone) then false
  else
    let instances := evaluated.filterMap fun (x, b) =>
      if idx.isNamedWorld x && b == some true then some x else none
    instances.all fun x => instances.all fun y =>
      x == y ||
      !(k.objProps.all (fun r => (idx.neighbors r x).any fun z =>
          idx.isNamedWorld z && idx.hasOriented r y z) &&
        k.dataProps.all (fun dp => (idx.dataVals dp x).any fun v => (idx.dataVals dp y).contains v))

def checkModelBody (p : Problem) (m : SROIQDModel) : Bool :=
  let objOrdinary :=
    p.rules.all (fun (r, s) => isOrdinaryObjProp r.1 && isOrdinaryObjProp s.1) &&
    p.chains.all (fun c => isOrdinaryObjProp c.head && c.bodyNames.all isOrdinaryObjProp) &&
    p.chars.reflexive.all isOrdinaryObjProp &&
    p.chars.irreflexive.all isOrdinaryObjProp &&
    p.chars.asymmetric.all isOrdinaryObjProp &&
    p.chars.disjoint.all (fun (r, s) => isOrdinaryObjProp r.1 && isOrdinaryObjProp s.1) &&
    p.subData.all (fun (r, s) => isOrdinaryDataProp r && isOrdinaryDataProp s) &&
    p.disjointData.all (fun (r, s) => isOrdinaryDataProp r && isOrdinaryDataProp s) &&
    p.keys.all (fun k => k.objProps.all (fun r => isOrdinaryObjProp r.1) && k.dataProps.all isOrdinaryDataProp) &&
    p.objAssertions.all (fun (r, _, _) => isOrdinaryObjProp r) &&
    p.negObjAssertions.all (fun (r, _, _) => isOrdinaryObjProp r) &&
    p.funcData.all isOrdinaryDataProp &&
    p.dataRanges.all (fun (r, _) => isOrdinaryDataProp r) &&
    p.dataAssertions.all (fun (r, _, _) => isOrdinaryDataProp r) &&
    p.negDataAssertions.all (fun (r, _, _) => isOrdinaryDataProp r)
  if !objOrdinary then false
  else
    let idx := ModelIndex.build m
    p.rules.all (fun (r, s) =>
      (idx.edgesByRole.getD r.1 []).all fun (u, v) =>
        let x := if r.2 then v else u
        let y := if r.2 then u else v
        idx.hasOriented s x y) &&
    p.chains.all (checkChainFast idx) &&
    p.chars.reflexive.all (fun r =>
      let hasEdge := idx.edgeSet.lookup r
      m.graph.worlds.all fun x => hasEdge (x, x)) &&
    p.chars.irreflexive.all (fun r => (idx.edgesByRole.getD r []).all fun (x, y) => x != y) &&
    p.chars.asymmetric.all (fun r =>
      let hasEdge := idx.edgeSet.lookup r
      (idx.edgesByRole.getD r []).all fun (x, y) => !hasEdge (y, x)) &&
    p.chars.disjoint.all (fun (r, s) =>
      (idx.edgesByRole.getD r.1 []).all fun (u, v) =>
        let x := if r.2 then v else u
        let y := if r.2 then u else v
        !idx.hasOriented s x y) &&
    p.subData.all (fun (r, s) => (idx.dataSources.getD r []).all fun x =>
      (idx.dataVals r x).all fun v => (idx.dataVals s x).contains v) &&
    p.disjointData.all (fun (r, s) => (idx.dataSources.getD r []).all fun x =>
      (idx.dataVals r x).all fun v => !(idx.dataVals s x).contains v) &&
    p.funcData.all (fun dp => (idx.dataSources.getD dp []).all fun x => (idx.dataVals dp x).length ≤ 1) &&
    p.dataRanges.all (fun (dp, d) =>
      match compile d with
      | some comp => (idx.dataSources.getD dp []).all fun x => (idx.dataVals dp x).all comp.holds
      | none => false) &&
    p.tbox.all (checkGCIFast idx) &&
    p.keys.all (checkKeyFast idx) &&
    p.classAssertions.all (fun (a, c) => evalFast? idx (idx.indVal a) c == some true) &&
    p.objAssertions.all (fun (r, a, b) => idx.edgeSet.containsAt (idx.indVal a, idx.indVal b) r) &&
    p.negObjAssertions.all (fun (r, a, b) => !idx.edgeSet.containsAt (idx.indVal a, idx.indVal b) r) &&
    p.sameInds.all (fun (a, b) => idx.indVal a == idx.indVal b) &&
    p.diffInds.all (fun (a, b) => idx.indVal a != idx.indVal b) &&
    p.dataAssertions.all (fun (dp, a, l) =>
      match decodeLiteral l with | some v => (idx.dataVals dp (idx.indVal a)).contains v | none => false) &&
    p.negDataAssertions.all (fun (dp, a, l) =>
      match decodeLiteral l with | some v => !(idx.dataVals dp (idx.indVal a)).contains v | none => false)

def checkModel (p : Problem) (m : SROIQDModel) : Bool :=
  checkModelBody p m &&
  m.graph.worlds.any (fun x => eval? m x p.root == some true)

/-- Hash-indexed extraction of all `(c, d)` pairs (`c ∈ srcClasses`, `d ∈ dstClasses`,
    non-built-in) separated at some world of `m` (`c` holds and `d` does not). -/
def SROIQDModel.separatedPairsFrom (m : SROIQDModel) (srcClasses dstClasses : List IRI) :
    List (IRI × IRI) :=
  let idx := ModelIndex.build m
  srcClasses.flatMap fun c =>
    if c == thing || c == nothing then []
    else
      let ws := idx.atomWorlds.getD c []
      if ws.isEmpty then []
      else dstClasses.filterMap fun d =>
        let hasAtom := idx.atomSet.lookup d
        if d != thing && d != nothing && d != c && ws.any (fun w => !hasAtom w) then
          some (c, d)
        else none

/-- Hash-indexed extraction of all classes in `namedClasses` satisfied at some world of `m`. -/
def SROIQDModel.satClasses (m : SROIQDModel) (namedClasses : List IRI) : List IRI :=
  let idx := ModelIndex.build m
  namedClasses.filter fun c =>
    c != thing && c != nothing && !(idx.atomWorlds.getD c []).isEmpty

end Sabrina.OWL2.SROIQD
