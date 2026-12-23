import Sabrina.Calculi.Tableau.SROIQD.Termination.DataCSP
import Sabrina.Frontend.Preprocess.Normalize
import Sabrina.Semantics.OWL2.RealTransfer
import Proofs.Calculi.Tableau.SROIQD.Termination.DataCSP
import Proofs.Semantics.Data.Datatypes.RealDatatype
import Proofs.Semantics.OWL2.RealTransfer

/-! # Checked positive ABox closure

`computePositiveABoxClosure` forward-chains types, edges and data values over a normalized
problem. It also writes a log: for every fact it adds, the rule that produced it and the earlier
facts it used. `checkClosureLog` replays the log. It recomputes each fact from its justification
and keeps it only if the premises are facts it already kept. `checkClosureLog_sound` shows that
every fact it keeps holds in every model of the problem. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (Value datatypeMap realDatatypeMap decodeLiteral decodeLiteral_not_witness realDatatypeMap_lexical)
open Sabrina.ALC (OrientedRole)
open Sabrina.RoleChains (Chain)

/-- The conjuncts of a concept. -/
def collectPosLeaves : Concept → List Concept
  | .conj a b => collectPosLeaves a ++ collectPosLeaves b
  | c => [c]

/-- Why an individual is in a concept. `j` names an earlier concept fact. -/
inductive MemJ where
  | assert (k : Nat)
  | top (k : Nat) (a : IRI)
  | gci (k : Nat) (a : IRI)
  | leaf (j idx : Nat)
  | allE (j : Nat) (b : IRI)
  | super (a cls sup : IRI)

/-- Why an edge holds. -/
inductive EdgeJ where
  | assert (k : Nat)
  | refl (k : Nat) (a : IRI)
  | rule (k : Nat) (u v : IRI)
  | chainNil (k : Nat) (a : IRI)
  | chain (k : Nat) (u v : IRI) (path : List IRI)
  | self (j : Nat)

/-- Why a data value holds. -/
inductive DataJ where
  | assert (k : Nat)
  | sub (k : Nat) (a : IRI) (v : Value)
  | value (j : Nat)

inductive PStep where
  | mem (j : MemJ)
  | edge (j : EdgeJ)
  | data (j : DataJ)

/-- The problem's axioms, indexed. -/
structure PArrays where
  tbox : Array Inclusion
  rules : Array (OrientedRole × OrientedRole)
  chains : Array Chain
  refl : Array IRI
  subData : Array (IRI × IRI)
  cas : Array (Individual × Concept)
  oas : Array (IRI × Individual × Individual)
  das : Array (IRI × Individual × Literal)

def PArrays.of (p : Problem) : PArrays :=
  ⟨p.tbox.toArray, p.rules.toArray, p.chains.toArray, p.chars.reflexive.toArray,
   p.subData.toArray, p.classAssertions.toArray, p.objAssertions.toArray, p.dataAssertions.toArray⟩

/-- The facts kept so far. `mems` has one slot per concept step, `none` when it failed. -/
structure CState where
  types : Std.HashMap IRI (Std.HashSet IRI) := {}
  edges : Std.HashSet (IRI × IRI × IRI) := {}
  outAdj : Std.HashMap (IRI × IRI) (List IRI) := {}
  inAdj : Std.HashMap (IRI × IRI) (List IRI) := {}
  data : Std.HashMap (IRI × IRI) (List Value) := {}
  mems : Array (Option (IRI × Concept)) := #[]

def CState.hasEdgeO (st : CState) (r : OrientedRole) (a b : IRI) : Bool :=
  if r.2 then st.edges.contains (r.1, b, a) else st.edges.contains (r.1, a, b)

def CState.nbrs (st : CState) (r : OrientedRole) (a : IRI) : List IRI :=
  if r.2 then st.inAdj.getD (r.1, a) [] else st.outAdj.getD (r.1, a) []

/-- Positive concepts that the kept facts already prove at `a`. -/
def CState.posHolds (st : CState) (a : IRI) : Concept → Bool
  | .top => true
  | .lit cls true => (st.types.getD a {}).contains cls
  | .nom (.named j) true => j == a
  | .self r true => st.edges.contains (r.1, a, a)
  | .conj c1 c2 => st.posHolds a c1 && st.posHolds a c2
  | .disj c1 c2 => st.posHolds a c1 || st.posHolds a c2
  | .some r body => (st.nbrs r a).any fun b => st.posHolds b body
  | .min 0 _ _ => true
  | .min 1 r body => (st.nbrs r a).any fun b => st.posHolds b body
  | .dataSome dp dr => dr.isSROIQD && (st.data.getD (dp, a) []).any fun v =>
      SROIQD.Termination.evalDataRange dr v
  | .dataMin 0 _ _ => true
  | .dataMin 1 dp dr => dr.isSROIQD && (st.data.getD (dp, a) []).any fun v =>
      SROIQD.Termination.evalDataRange dr v
  | .dataValue dp l true =>
    match decodeLiteral l with
    | some v => (st.data.getD (dp, a) []).contains v
    | none => false
  | _ => false

/-- The end of a role path from `x` through the listed individuals. -/
def CState.pathEnd (st : CState) : List OrientedRole → IRI → List IRI → Option IRI
  | [], x, [] => some x
  | r :: rs, x, z :: zs => if st.hasEdgeO r x z then st.pathEnd rs z zs else none
  | _, _, _ => none

def memFact (P : PArrays) (sm : Std.HashMap IRI (List IRI)) (st : CState) : MemJ → Option (IRI × Concept)
  | .assert k => match P.cas[k]? with
    | some (.named a, c) => some (a, c)
    | _ => none
  | .top k a => match P.tbox[k]? with
    | some q => match q.sub with
      | .top => some (a, q.sup)
      | _ => none
    | none => none
  | .gci k a => match P.tbox[k]? with
    | some q => if st.posHolds a q.sub then some (a, q.sup) else none
    | none => none
  | .leaf j idx => match st.mems[j]? with
    | some (some (a, c)) => ((collectPosLeaves c)[idx]?).map fun l => (a, l)
    | _ => none
  | .allE j b => match st.mems[j]? with
    | some (some (a, .all r body)) => if st.hasEdgeO r a b then some (b, body) else none
    | _ => none
  | .super a cls sup =>
    if (st.types.getD a {}).contains cls && (sm.getD cls []).contains sup then some (a, .lit sup true)
    else none

def edgeFact (P : PArrays) (st : CState) : EdgeJ → Option (IRI × IRI × IRI)
  | .assert k => match P.oas[k]? with
    | some (r, .named a, .named b) => some (r, a, b)
    | _ => none
  | .refl k a => P.refl[k]?.map fun r => (r, a, a)
  | .rule k u v => match P.rules[k]? with
    | some (r, t) =>
      if st.edges.contains (r.1, u, v) then
        let xy := if r.2 then (v, u) else (u, v)
        some (if t.2 then (t.1, xy.2, xy.1) else (t.1, xy.1, xy.2))
      else none
    | none => none
  | .chainNil k a => match P.chains[k]? with
    | some c => match c.body with
      | [] => some (c.head, a, a)
      | _ => none
    | none => none
  | .chain k u v path => match P.chains[k]? with
    | some c => match c.body with
      | r0 :: rs =>
        if st.edges.contains (r0.1, u, v) then
          let xm := if r0.2 then (v, u) else (u, v)
          (st.pathEnd rs xm.2 path).map fun y => (c.head, xm.1, y)
        else none
      | [] => none
    | none => none
  | .self j => match st.mems[j]? with
    | some (some (a, .self r true)) => some (r.1, a, a)
    | _ => none

def dataFact (P : PArrays) (st : CState) : DataJ → Option (IRI × IRI × Value)
  | .assert k => match P.das[k]? with
    | some (dp, .named a, l) => (decodeLiteral l).map fun v => (dp, a, v)
    | _ => none
  | .sub k a v => match P.subData[k]? with
    | some (r, t) => if (st.data.getD (r, a) []).contains v then some (t, a, v) else none
    | none => none
  | .value j => match st.mems[j]? with
    | some (some (a, .dataValue dp l true)) => (decodeLiteral l).map fun v => (dp, a, v)
    | _ => none

def CState.addType (st : CState) (a cls : IRI) : CState :=
  { st with types := st.types.insert a ((st.types.getD a {}).insert cls) }

def CState.addEdge (st : CState) (r a b : IRI) : CState :=
  if st.edges.contains (r, a, b) then st
  else { st with edges := st.edges.insert (r, a, b),
                 outAdj := st.outAdj.insert (r, a) (b :: st.outAdj.getD (r, a) []),
                 inAdj := st.inAdj.insert (r, b) (a :: st.inAdj.getD (r, b) []) }

def CState.addData (st : CState) (dp a : IRI) (v : Value) : CState :=
  let cur := st.data.getD (dp, a) []
  if cur.contains v then st else { st with data := st.data.insert (dp, a) (v :: cur) }

def checkStep (P : PArrays) (sm : Std.HashMap IRI (List IRI)) (st : CState) : PStep → CState
  | .mem j =>
    let f := memFact P sm st j
    let st' := { st with mems := st.mems.push f }
    match f with
    | some (a, .lit cls true) => st'.addType a cls
    | _ => st'
  | .edge j => match edgeFact P st j with
    | some (r, a, b) => st.addEdge r a b
    | none => st
  | .data j => match dataFact P st j with
    | some (dp, a, v) => st.addData dp a v
    | none => st

/-- Replay a closure log, keeping only the facts whose justification checks. -/
def checkClosureLog (p : Problem) (sm : Std.HashMap IRI (List IRI)) (log : Array PStep) : CState :=
  let P := PArrays.of p
  log.foldl (checkStep P sm) {}

section Sound

/-- Embedding of solver `Value`s into an arbitrary `DatatypeMap`, matching `decodeLiteral`
    and `evalDataRange` on `isSROIQD` ranges. -/
structure ValEmbed (dm : DatatypeMap) where
  emb : Value → dm.Value
  ok : Value → Prop
  lex : ∀ l v, decodeLiteral l = some v → ok v ∧ dm.lexicalValue l = some (emb v)
  evalDR : ∀ (I : Interpretation dm) {d : DataRange}, d.isSROIQD = true →
    ∀ v, ok v → (SROIQD.Termination.evalDataRange d v = true ↔ dataHolds I (I.embedValue (emb v)) d)

private theorem realFree_of_isExactAtomic {d : DataRange}
    (h : isExactAtomicDataRange d = true) : d.realFree = true := by
  cases d with
  | datatype t =>
    simp only [DataRange.realFree, bne_iff_ne, ne_eq]
    intro heq; subst heq
    exact absurd h (by decide)
  | restriction t fs =>
    simp only [DataRange.realFree, bne_iff_ne, ne_eq]
    intro heq; subst heq
    simp only [isExactAtomicDataRange, Bool.and_eq_true] at h
    exact absurd h.1 (by decide)
  | oneOf ls => rfl
  | complement _ | intersection _ _ | union _ _ => cases h

private theorem realFree_of_isSROIQD {d : DataRange} (h : d.isSROIQD = true) :
    d.realFree = true := by
  induction d with
  | complement r ih => exact ih h
  | intersection a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨iha ha, ihb hb⟩
  | union a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨iha ha, ihb hb⟩
  | datatype _ | restriction _ _ | oneOf _ =>
    exact realFree_of_isExactAtomic h

def ValEmbed.std : ValEmbed datatypeMap where
  emb := id
  ok _ := True
  lex _ _ h := ⟨trivial, h⟩
  evalDR I _ hd v _ := SROIQD.Termination.evalDataRange_iff hd I v

def ValEmbed.real : ValEmbed realDatatypeMap where
  emb := Sum.inl
  ok := Datatypes.Value.proper
  lex l v h :=
    ⟨⟨decodeLiteral_not_witness h, _, (datatypeMap.lexical_typed l v h).2⟩,
     realDatatypeMap_lexical l v h⟩
  evalDR I _ hd v hv := by
    have h1 := SROIQD.Termination.evalDataRange_iff hd I.ofReal v
    have h2 := I.ofRealSim.dataHolds_iff _ (realFree_of_isSROIQD hd) (I.embedValue (.inl v))
    have h3 := I.ofReal_embedValue_of_proper hv
    rw [h3] at h1
    exact h1.trans h2

/-- A named individual's denotation. -/
abbrev ιn {dm : DatatypeMap} (I : Interpretation dm) (a : IRI) : I.Object :=
  I.individuals (Individual.named a)

/-- Every kept fact holds in `I` (parameterized by `ValEmbed dm`). -/
def CSoundWith {dm : DatatypeMap} (ve : ValEmbed dm) (I : Interpretation dm) (st : CState) : Prop :=
  (∀ a cls, cls ∈ st.types.getD a {} → I.classes cls (ιn I a)) ∧
  (∀ r a b, (r, a, b) ∈ st.edges → I.objectProperties r (ιn I a) (ιn I b)) ∧
  (∀ r a b, b ∈ st.outAdj.getD (r, a) [] → I.objectProperties r (ιn I a) (ιn I b)) ∧
  (∀ r b a, a ∈ st.inAdj.getD (r, b) [] → I.objectProperties r (ιn I a) (ιn I b)) ∧
  (∀ dp a v, v ∈ st.data.getD (dp, a) [] → ve.ok v ∧ I.dataProperties dp (ιn I a) (I.embedValue (ve.emb v))) ∧
  (∀ (j : Nat) a c, st.mems[j]? = some (some (a, c)) → holds I (ιn I a) c)

/-- Every kept fact holds in `I` (at `datatypeMap`). -/
abbrev CSound (I : Interpretation datatypeMap) (st : CState) : Prop :=
  CSoundWith ValEmbed.std I st

/-- Every kept fact holds in `I` (at `realDatatypeMap`). -/
abbrev CSoundReal (I : Interpretation realDatatypeMap) (st : CState) : Prop :=
  CSoundWith ValEmbed.real I st

/-- The superclass map is sound in `I`. -/
def SmSound {dm : DatatypeMap} (I : Interpretation dm) (sm : Std.HashMap IRI (List IRI)) : Prop :=
  ∀ a b, b ∈ sm.getD a [] → ∀ x, I.classes a x → I.classes b x

end Sound

end Sabrina.OWL2.Classifiers
