import Sabrina.Semantics.OWL2.DirectSemantics
import Sabrina.Semantics.Rules.SWRL
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Certified Incremental OWL 2 RL + SWRL ABox Reasoning (DRed)

Extends SABRINA's Delete-and-Rederive (DRed) incremental ABox engine beyond EL++ to cover
the positive OWL 2 RL fragment (inverse/symmetric/transitive/functional/inverse-functional
object properties, `ObjectAllValuesFrom`, `ObjectPropertyDomain`/`Range`, `EquivalentClasses`,
`DisjointClasses`, `Irreflexive`/`Asymmetric`/`DisjointObjectProperties`, `SameIndividual` /
`DifferentIndividuals` congruence, `DataPropertyAssertion`) together with positive DL-safe
SWRL rules.

Architecture (proof-carrying / checker-verified, same pattern as `IncrementalABox`):
1. `RLProof` records explicit derivation trees tagged with assertion IDs (`Nat`).
2. `checkRLProof` is a small, pure, total kernel checker.
3. `checkRLProof_sound` proves soundness under **any** `DatatypeMap` and `BuiltinSemantics`
   (in particular `realDatatypeMap` and `realBuiltinSem`, with no `realFree` or grounding
   side-conditions).
4. `checkRLProof_retract_preserve` and `checkRLProof_mono_add` certify DRed incremental
   maintenance across `assert` and `retract`.
5. `RLDRedState` is the untrusted incremental forward-chaining + DRed engine whose results
   are always verified by `checkRLProof` before being returned to the caller.
-/

namespace Sabrina.OWL2.IncrementalRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SWRL

/-! ## 1. Ground RL Facts & Goals -/

/-- Ground ABox facts tracked by the incremental RL + SWRL engine. -/
local instance : Hashable Literal where
  hash l := hash (l.lexical, l.datatype)

inductive RLFact where
  | cls (c a : IRI)
  | obj (r a b : IRI)
  | negObj (r a b : IRI)
  | sameAs (a b : IRI)
  | diffFrom (a b : IRI)
  | data (dp a : IRI) (lit : Literal)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Convert an `RLFact` to its official OWL 2 `Axiom`. -/
def RLFact.toAxiom : RLFact → Axiom
  | .cls c a => .classAssertion (.named c) (.named a)
  | .obj r a b => .objectAssertion (.named r) (.named a) (.named b)
  | .negObj r a b => .negativeObjectAssertion (.named r) (.named a) (.named b)
  | .sameAs a b => .sameIndividuals [.named a, .named b]
  | .diffFrom a b => .differentIndividuals [.named a, .named b]
  | .data dp a lit => .dataAssertion dp (.named a) lit

/-- Extract an `RLFact` from a ground OWL 2 assertion axiom. -/
def RLFact.ofAxiom? : Axiom → Option RLFact
  | .classAssertion (.named c) (.named a) => some (.cls c a)
  | .objectAssertion (.named r) (.named a) (.named b) => some (.obj r a b)
  | .negativeObjectAssertion (.named r) (.named a) (.named b) => some (.negObj r a b)
  | .sameIndividuals [.named a, .named b] => some (.sameAs a b)
  | .differentIndividuals [.named a, .named b] => some (.diffFrom a b)
  | .dataAssertion dp (.named a) lit => some (.data dp a lit)
  | _ => none

/-- Convert an `RLFact` to its corresponding ground `SWRLAtom`, if one exists. -/
def RLFact.toSWRLAtom? : RLFact → Option SWRLAtom
  | .cls c a => some (.classAtom (.named c) (.ind (.named a)))
  | .obj r a b => some (.objectPropertyAtom (.named r) (.ind (.named a)) (.ind (.named b)))
  | .negObj _ _ _ => none
  | .sameAs a b => some (.sameIndividualAtom (.ind (.named a)) (.ind (.named b)))
  | .diffFrom a b => some (.differentIndividualsAtom (.ind (.named a)) (.ind (.named b)))
  | .data dp a lit => some (.dataPropertyAtom dp (.ind (.named a)) (.lit lit))

/-- Named individuals occurring in an `RLFact`. -/
def RLFact.individuals : RLFact → List IRI
  | .cls _ a => [a]
  | .obj _ a b => [a, b]
  | .negObj _ a b => [a, b]
  | .sameAs a b => [a, b]
  | .diffFrom a b => [a, b]
  | .data _ a _ => [a]

/-- Proof target for the RL kernel checker: either a ground fact or a contradiction (`clash`). -/
inductive RLGoal where
  | fact (f : RLFact)
  | clash
  deriving DecidableEq, Repr

/-- Semantics of an `RLGoal` in an OWL 2 interpretation. -/
def RLGoal.holds {dm : DatatypeMap} (i : Interpretation dm) : RLGoal → Prop
  | .fact f => axiomHolds i f.toAxiom
  | .clash => False

abbrev TaggedRLFact := Nat × RLFact

/-! ## 2. Proof Trees & Kernel Checker -/

/-- Explicit derivation tree for OWL 2 RL + DL-safe SWRL forward chaining, tagged with
    assertion IDs so DRed can precisely invalidate only proofs depending on a retracted ID. -/
inductive RLProof where
  | given (id : Nat) (f : RLFact)
  | topInst (a : IRI)
  | sub1 (a c1 c2 : IRI) (p : RLProof)
  | equivCls (a c1 c2 : IRI) (cs : List ClassExpr) (p : RLProof)
  | sub2 (a c1 c2 d : IRI) (p1 p2 : RLProof)
  | allValues (r a b c d : IRI) (pEdge pC : RLProof)
  | existL (r a b c d : IRI) (pEdge pC : RLProof)
  | domain (r a b c : IRI) (pEdge : RLProof)
  | range (r a b c : IRI) (pEdge : RLProof)
  | subRole (r s a b : IRI) (pEdge : RLProof)
  | invRole (r s a b : IRI) (pEdge : RLProof)
  | invRoleRev (r s a b : IRI) (pEdge : RLProof)
  | symRole (r a b : IRI) (pEdge : RLProof)
  | transRole (r a b c : IRI) (p1 p2 : RLProof)
  | roleChain (r1 r2 s a b c : IRI) (p1 p2 : RLProof)
  | funcMerge (r a b1 b2 : IRI) (p1 p2 : RLProof)
  | invFuncMerge (r a1 a2 b : IRI) (p1 p2 : RLProof)
  | sameSym (a b : IRI) (p : RLProof)
  | sameTrans (a b c : IRI) (p1 p2 : RLProof)
  | sameCls (a b c : IRI) (pEq pC : RLProof)
  | sameObjL (r a1 a2 b : IRI) (pEq pE : RLProof)
  | sameObjR (r a b1 b2 : IRI) (pEq pE : RLProof)
  | sameData (dp a1 a2 : IRI) (lit : Literal) (pEq pD : RLProof)
  | botClash (a : IRI) (p : RLProof)
  | disjClsClash (a c1 c2 : IRI) (cs : List ClassExpr) (p1 p2 : RLProof)
  | negObjClash (r a b : IRI) (pEdge pNeg : RLProof)
  | irreflClash (r a : IRI) (pEdge : RLProof)
  | asymClash (r a b : IRI) (p1 p2 : RLProof)
  | disjRoleClash (r1 r2 a b : IRI) (ps : List ObjectProperty) (p1 p2 : RLProof)
  | sameDiffClash (a b : IRI) (pSame pDiff : RLProof)
  | swrlStep (rule : SWRLRule) (envI : List (IRI × IRI)) (envD : List (IRI × Literal))
      (premises : List (RLFact × RLProof)) (headFact : RLFact)
  deriving Repr

/-- Does `pf` reference assertion ID `targetId` anywhere in its leaves? -/
def RLProof.usesId (targetId : Nat) : RLProof → Bool
  | .given id _ => id == targetId
  | .topInst _ => false
  | .sub1 _ _ _ p | .equivCls _ _ _ _ p | .domain _ _ _ _ p | .range _ _ _ _ p
  | .subRole _ _ _ _ p | .invRole _ _ _ _ p | .invRoleRev _ _ _ _ p | .symRole _ _ _ p
  | .sameSym _ _ p | .botClash _ p | .irreflClash _ _ p => p.usesId targetId
  | .sub2 _ _ _ _ p1 p2 | .allValues _ _ _ _ _ p1 p2 | .existL _ _ _ _ _ p1 p2
  | .transRole _ _ _ _ p1 p2 | .roleChain _ _ _ _ _ _ p1 p2 | .funcMerge _ _ _ _ p1 p2
  | .invFuncMerge _ _ _ _ p1 p2 | .sameTrans _ _ _ p1 p2 | .sameCls _ _ _ p1 p2
  | .sameObjL _ _ _ _ p1 p2 | .sameObjR _ _ _ _ p1 p2 | .sameData _ _ _ _ p1 p2
  | .disjClsClash _ _ _ _ p1 p2 | .negObjClash _ _ _ p1 p2 | .asymClash _ _ _ p1 p2
  | .disjRoleClash _ _ _ _ _ p1 p2 | .sameDiffClash _ _ p1 p2 =>
    p1.usesId targetId || p2.usesId targetId
  | .swrlStep _ _ _ premises _ =>
    usesIdList targetId premises
where
  usesIdList (targetId : Nat) : List (RLFact × RLProof) → Bool
    | [] => false
    | (_, p) :: rest => p.usesId targetId || usesIdList targetId rest

/-- Total kernel checker for `RLProof` against `(tbox, rules, namedInds, facts)`. -/
def checkRLProof (tbox : Ontology) (rules : List SWRLRule) (namedInds : List IRI)
    (facts : List TaggedRLFact) : RLProof → RLGoal → Bool
  | .given id f, .fact g => f == g && facts.contains (id, f)
  | .topInst a, .fact (.cls c a') => c == thing && a == a'
  | .sub1 a c1 c2 p, .fact (.cls c2' a') =>
    a == a' && c2 == c2' &&
    tbox.contains (.subClassOf (.named c1) (.named c2)) &&
    checkRLProof tbox rules namedInds facts p (.fact (.cls c1 a))
  | .equivCls a c1 c2 cs p, .fact (.cls c2' a') =>
    a == a' && c2 == c2' &&
    tbox.contains (.equivalentClasses cs) &&
    cs.contains (.named c1) && cs.contains (.named c2) &&
    checkRLProof tbox rules namedInds facts p (.fact (.cls c1 a))
  | .sub2 a c1 c2 d p1 p2, .fact (.cls d' a') =>
    a == a' && d == d' &&
    tbox.contains (.subClassOf (.intersection (.named c1) (.named c2)) (.named d)) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.cls c1 a)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.cls c2 a))
  | .allValues r a b c d pEdge pC, .fact (.cls d' b') =>
    b == b' && d == d' &&
    tbox.contains (.subClassOf (.named c) (.objectAll (.named r) (.named d))) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b)) &&
    checkRLProof tbox rules namedInds facts pC (.fact (.cls c a))
  | .existL r a b c d pEdge pC, .fact (.cls d' a') =>
    a == a' && d == d' &&
    tbox.contains (.subClassOf (.objectSome (.named r) (.named c)) (.named d)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b)) &&
    checkRLProof tbox rules namedInds facts pC (.fact (.cls c b))
  | .domain r a b c pEdge, .fact (.cls c' a') =>
    a == a' && c == c' &&
    tbox.contains (.objectPropertyDomain (.named r) (.named c)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b))
  | .range r a b c pEdge, .fact (.cls c' b') =>
    b == b' && c == c' &&
    tbox.contains (.objectPropertyRange (.named r) (.named c)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b))
  | .subRole r s a b pEdge, .fact (.obj s' a' b') =>
    s == s' && a == a' && b == b' &&
    tbox.contains (.subObjectProperty (.named r) (.named s)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b))
  | .invRole r s a b pEdge, .fact (.obj s' b' a') =>
    s == s' && b == b' && a == a' &&
    tbox.contains (.inverseObjectProperties (.named r) (.named s)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b))
  | .invRoleRev r s a b pEdge, .fact (.obj r' b' a') =>
    r == r' && b == b' && a == a' &&
    tbox.contains (.inverseObjectProperties (.named r) (.named s)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj s a b))
  | .symRole r a b pEdge, .fact (.obj r' b' a') =>
    r == r' && b == b' && a == a' &&
    tbox.contains (.symmetricObjectProperty (.named r)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b))
  | .transRole r a b c p1 p2, .fact (.obj r' a' c') =>
    r == r' && a == a' && c == c' &&
    tbox.contains (.transitiveObjectProperty (.named r)) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.obj r a b)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.obj r b c))
  | .roleChain r1 r2 s a b c p1 p2, .fact (.obj s' a' c') =>
    s == s' && a == a' && c == c' &&
    tbox.contains (.subObjectPropertyChain [.named r1, .named r2] (.named s)) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.obj r1 a b)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.obj r2 b c))
  | .funcMerge r a b1 b2 p1 p2, .fact (.sameAs b1' b2') =>
    b1 == b1' && b2 == b2' &&
    tbox.contains (.functionalObjectProperty (.named r)) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.obj r a b1)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.obj r a b2))
  | .invFuncMerge r a1 a2 b p1 p2, .fact (.sameAs a1' a2') =>
    a1 == a1' && a2 == a2' &&
    tbox.contains (.inverseFunctionalObjectProperty (.named r)) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.obj r a1 b)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.obj r a2 b))
  | .sameSym a b p, .fact (.sameAs b' a') =>
    b == b' && a == a' &&
    checkRLProof tbox rules namedInds facts p (.fact (.sameAs a b))
  | .sameTrans a b c p1 p2, .fact (.sameAs a' c') =>
    a == a' && c == c' &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.sameAs a b)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.sameAs b c))
  | .sameCls a b c pEq pC, .fact (.cls c' b') =>
    c == c' && b == b' &&
    checkRLProof tbox rules namedInds facts pEq (.fact (.sameAs a b)) &&
    checkRLProof tbox rules namedInds facts pC (.fact (.cls c a))
  | .sameObjL r a1 a2 b pEq pE, .fact (.obj r' a2' b') =>
    r == r' && a2 == a2' && b == b' &&
    checkRLProof tbox rules namedInds facts pEq (.fact (.sameAs a1 a2)) &&
    checkRLProof tbox rules namedInds facts pE (.fact (.obj r a1 b))
  | .sameObjR r a b1 b2 pEq pE, .fact (.obj r' a' b2') =>
    r == r' && a == a' && b2 == b2' &&
    checkRLProof tbox rules namedInds facts pEq (.fact (.sameAs b1 b2)) &&
    checkRLProof tbox rules namedInds facts pE (.fact (.obj r a b1))
  | .sameData dp a1 a2 lit pEq pD, .fact (.data dp' a2' lit') =>
    dp == dp' && a2 == a2' && lit == lit' &&
    checkRLProof tbox rules namedInds facts pEq (.fact (.sameAs a1 a2)) &&
    checkRLProof tbox rules namedInds facts pD (.fact (.data dp a1 lit))
  | .botClash a p, .clash =>
    checkRLProof tbox rules namedInds facts p (.fact (.cls nothing a))
  | .disjClsClash a c1 c2 cs p1 p2, .clash =>
    c1 != c2 &&
    tbox.contains (.disjointClasses cs) &&
    cs.contains (.named c1) && cs.contains (.named c2) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.cls c1 a)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.cls c2 a))
  | .negObjClash r a b pEdge pNeg, .clash =>
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a b)) &&
    checkRLProof tbox rules namedInds facts pNeg (.fact (.negObj r a b))
  | .irreflClash r a pEdge, .clash =>
    tbox.contains (.irreflexiveObjectProperty (.named r)) &&
    checkRLProof tbox rules namedInds facts pEdge (.fact (.obj r a a))
  | .asymClash r a b p1 p2, .clash =>
    tbox.contains (.asymmetricObjectProperty (.named r)) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.obj r a b)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.obj r b a))
  | .disjRoleClash r1 r2 a b ps p1 p2, .clash =>
    r1 != r2 &&
    tbox.contains (.disjointObjectProperties ps) &&
    ps.contains (.named r1) && ps.contains (.named r2) &&
    checkRLProof tbox rules namedInds facts p1 (.fact (.obj r1 a b)) &&
    checkRLProof tbox rules namedInds facts p2 (.fact (.obj r2 a b))
  | .sameDiffClash a b pSame pDiff, .clash =>
    checkRLProof tbox rules namedInds facts pSame (.fact (.sameAs a b)) &&
    checkRLProof tbox rules namedInds facts pDiff (.fact (.diffFrom a b))
  | .swrlStep rule envI envD premises headFact, .fact g =>
    headFact == g &&
    rules.contains rule &&
    rule.iVars.all (fun v => match envI.lookup v with | some a => namedInds.contains a | none => false) &&
    let gRule := rule.subst (envI.map fun (v, x) => (v, .named x)) envD
    match headFact.toSWRLAtom? with
    | none => false
    | some hAtom =>
      gRule.head.contains hAtom &&
      checkPremises tbox rules namedInds facts premises &&
      gRule.body.all (fun bAtom => premises.any (fun (f, _) => f.toSWRLAtom? == some bAtom))
  | _, _ => false
where
  checkPremises (tbox : Ontology) (rules : List SWRLRule) (namedInds : List IRI)
      (facts : List TaggedRLFact) : List (RLFact × RLProof) → Bool
    | [] => true
    | (f, p) :: rest =>
      checkRLProof tbox rules namedInds facts p (.fact f) &&
      checkPremises tbox rules namedInds facts rest

/-! ## 3. Kernel Soundness & DRed Maintenance Proofs -/

theorem toSWRLAtom_holds_iff {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    (i : Interpretation dm) (σI : IRI → i.Object) (σD : IRI → i.Data)
    {f : RLFact} {atom : SWRLAtom} (h : f.toSWRLAtom? = some atom) :
    atomHolds bSem i σI σD atom ↔ axiomHolds i f.toAxiom := by
  cases f with
  | cls c a =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
  | obj r a b =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
  | negObj r a b => simp [RLFact.toSWRLAtom?] at h
  | sameAs a b =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp only [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
    constructor
    · intro heq x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact heq
      · exact heq.symm
      · rfl
    · intro hall
      exact hall (.named a) (List.mem_cons_self ..) (.named b)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | diffFrom a b =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp only [atomHolds, evalIArg, RLFact.toAxiom, axiomHolds]
    constructor
    · intro hne
      refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_, List.pairwise_singleton ..⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      subst hb'; exact hne
    · intro hall
      exact (List.pairwise_cons.mp hall).1 (.named b) (List.mem_cons_self ..)
  | data dp a lit =>
    simp only [RLFact.toSWRLAtom?, Option.some.injEq] at h; subst h
    simp [atomHolds, evalIArg, evalDArg, RLFact.toAxiom, axiomHolds]

private theorem sameAs_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (a b : IRI) :
    axiomHolds i (RLFact.sameAs a b).toAxiom ↔
      i.individuals (.named a) = i.individuals (.named b) := by
  simp only [RLFact.toAxiom, axiomHolds]
  constructor
  · intro hall
    exact hall (.named a) (List.mem_cons_self ..) (.named b)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro heq x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact heq
    · exact heq.symm
    · rfl

private theorem diffFrom_holds_iff {dm : DatatypeMap} (i : Interpretation dm) (a b : IRI) :
    axiomHolds i (RLFact.diffFrom a b).toAxiom ↔
      i.individuals (.named a) ≠ i.individuals (.named b) := by
  simp only [RLFact.toAxiom, axiomHolds]
  constructor
  · intro h; exact (List.pairwise_cons.mp h).1 (.named b) (List.mem_cons_self ..)
  · intro hne
    refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_, List.pairwise_singleton ..⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'; exact hne

private theorem sizeOf_lt_swrlStep {rule : SWRLRule} {envI : List (IRI × IRI)}
    {envD : List (IRI × Literal)} {premises : List (RLFact × RLProof)} {headFact : RLFact}
    {f : RLFact} {p : RLProof} (hm : (f, p) ∈ premises) :
    sizeOf p < sizeOf (RLProof.swrlStep rule envI envD premises headFact) := by
  have h1 : sizeOf (f, p) < sizeOf premises := List.sizeOf_lt_of_mem hm
  have h2 : sizeOf p < sizeOf (f, p) := by simp; omega
  have h3 : sizeOf premises < sizeOf (RLProof.swrlStep rule envI envD premises headFact) := by
    simp [RLProof.swrlStep.sizeOf_spec]; omega
  omega

/-- Auxiliary lemma: `checkRLProof` soundness by well-founded recursion on `sizeOf pf`. -/
private theorem checkRLProof_sound_aux {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI} {facts : List TaggedRLFact}
    {i : Interpretation dm}
    (hT : satisfies i tbox)
    (hR : ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i r)
    (hF : ∀ tf ∈ facts, axiomHolds i tf.2.toAxiom)
    (pf : RLProof) (goal : RLGoal)
    (h : checkRLProof tbox rules namedInds facts pf goal = true) :
    goal.holds i := by
  have ih := fun (p : RLProof) (g : RLGoal) (hp : sizeOf p < sizeOf pf)
      (hchk : checkRLProof tbox rules namedInds facts p g = true) =>
    checkRLProof_sound_aux bSem hT hR hF p g hchk
  match pf with
  | .given id f =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      obtain ⟨rfl, hmem⟩ := h
      exact hF (id, f) hmem
  | .topInst a =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact i.thingExt _
      | _ => simp [checkRLProof] at h
  | .sub1 a c1 c2 p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c2' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hax⟩, hp⟩ := h
        exact hT _ hax _ (ih p _ (by simp; omega) hp)
      | _ => simp [checkRLProof] at h
  | .equivCls a c1 c2 cs p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c2' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hc1⟩, hc2⟩, hp⟩ := h
        exact (hT _ hax (.named c1) hc1 (.named c2) hc2 _).mp (ih p _ (by simp; omega) hp)
      | _ => simp [checkRLProof] at h
  | .sub2 a c1 c2 d p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls d' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact hT _ hax _ ⟨ih p1 _ (by simp; omega) hp1, ih p2 _ (by simp; omega) hp2⟩
      | _ => simp [checkRLProof] at h
  | .allValues r a b c d pEdge pC =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls d' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩, hpC⟩ := h
        exact hT _ hax _ (ih pC _ (by simp; omega) hpC) _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .existL r a b c d pEdge pC =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls d' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩, hpC⟩ := h
        exact hT _ hax _ ⟨_, ih pEdge _ (by simp; omega) hpE, ih pC _ (by simp; omega) hpC⟩
      | _ => simp [checkRLProof] at h
  | .domain r a b c pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .range r a b c pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .subRole r s a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj s' a' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .invRole r s a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj s' b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact (hT _ hax _ _).mp (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .invRoleRev r s a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact (hT _ hax _ _).mpr (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .symRole r a b pEdge =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hpE⟩ := h
        exact hT _ hax _ _ (ih pEdge _ (by simp; omega) hpE)
      | _ => simp [checkRLProof] at h
  | .transRole r a b c p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' a' c' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact hT _ hax _ _ _ (ih p1 _ (by simp; omega) hp1) (ih p2 _ (by simp; omega) hp2)
      | _ => simp [checkRLProof] at h
  | .roleChain r1 r2 s a b c p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj s' a' c' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact hT _ hax _ _ ⟨_, ih p1 _ (by simp; omega) hp1, _, ih p2 _ (by simp; omega) hp2, rfl⟩
      | _ => simp [checkRLProof] at h
  | .funcMerge r a b1 b2 p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs b1' b2' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact (sameAs_holds_iff i b1 b2).mpr
          (hT _ hax _ _ _ (ih p1 _ (by simp; omega) hp1) (ih p2 _ (by simp; omega) hp2))
      | _ => simp [checkRLProof] at h
  | .invFuncMerge r a1 a2 b p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs a1' a2' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hax⟩, hp1⟩, hp2⟩ := h
        exact (sameAs_holds_iff i a1 a2).mpr
          (hT _ hax _ _ _ (ih p1 _ (by simp; omega) hp1) (ih p2 _ (by simp; omega) hp2))
      | _ => simp [checkRLProof] at h
  | .sameSym a b p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs b' a' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hp⟩ := h
        exact (sameAs_holds_iff i b a).mpr ((sameAs_holds_iff i a b).mp (ih p _ (by simp; omega) hp)).symm
      | _ => simp [checkRLProof] at h
  | .sameTrans a b c p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | sameAs a' c' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hp1⟩, hp2⟩ := h
        exact (sameAs_holds_iff i a c).mpr
          (((sameAs_holds_iff i a b).mp (ih p1 _ (by simp; omega) hp1)).trans
            ((sameAs_holds_iff i b c).mp (ih p2 _ (by simp; omega) hp2)))
      | _ => simp [checkRLProof] at h
  | .sameCls a b c pEq pC =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | cls c' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hpEq⟩, hpC⟩ := h
        have heq := (sameAs_holds_iff i a b).mp (ih pEq _ (by simp; omega) hpEq)
        have hc := ih pC _ (by simp; omega) hpC
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at hc ⊢
        rw [← heq]; exact hc
      | _ => simp [checkRLProof] at h
  | .sameObjL r a1 a2 b pEq pE =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' a2' b' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpEq⟩, hpE⟩ := h
        have heq := (sameAs_holds_iff i a1 a2).mp (ih pEq _ (by simp; omega) hpEq)
        have he := ih pE _ (by simp; omega) hpE
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at he ⊢
        rw [← heq]; exact he
      | _ => simp [checkRLProof] at h
  | .sameObjR r a b1 b2 pEq pE =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | obj r' a' b2' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpEq⟩, hpE⟩ := h
        have heq := (sameAs_holds_iff i b1 b2).mp (ih pEq _ (by simp; omega) hpEq)
        have he := ih pE _ (by simp; omega) hpE
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at he ⊢
        rw [← heq]; exact he
      | _ => simp [checkRLProof] at h
  | .sameData dp a1 a2 lit pEq pD =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g with
      | data dp' a2' lit' =>
        simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpEq⟩, hpD⟩ := h
        have heq := (sameAs_holds_iff i a1 a2).mp (ih pEq _ (by simp; omega) hpEq)
        have hd := ih pD _ (by simp; omega) hpD
        simp only [RLGoal.holds, RLFact.toAxiom, axiomHolds] at hd ⊢
        rw [← heq]; exact hd
      | _ => simp [checkRLProof] at h
  | .botClash a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      have hbot := ih p _ (by simp; omega) h
      exact i.nothingExt _ hbot
  | .disjClsClash a c1 c2 cs p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hne, hax⟩, hc1⟩, hc2⟩, hp1⟩, hp2⟩ := h
      have hdisj := hT _ hax
      have h1 := ih p1 _ (by simp; omega) hp1
      have h2 := ih p2 _ (by simp; omega) hp2
      have hpw : ∀ {l : List ClassExpr}, l.Pairwise (fun x y => ∀ z, ¬ (classHolds i z x ∧ classHolds i z y)) →
          ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ z, ¬ (classHolds i z x ∧ classHolds i z y) := by
        intro l hp
        induction hp with
        | nil => intro _ _ hx; cases hx
        | cons hhd _ ihp =>
          intro x y hx hy hxy z
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hhd y hy' z
          · rcases List.mem_cons.mp hy with rfl | hy'
            · intro ⟨hcx, hcy⟩; exact hhd x hx' z ⟨hcy, hcx⟩
            · exact ihp x y hx' hy' hxy z
      exact hpw hdisj (.named c1) (.named c2) hc1 hc2 (fun he => hne (ClassExpr.named.inj he)) _ ⟨h1, h2⟩
  | .negObjClash r a b pEdge pNeg =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h
      exact (ih pNeg _ (by simp; omega) h.2) (ih pEdge _ (by simp; omega) h.1)
  | .irreflClash r a pEdge =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, List.contains_iff_mem] at h
      exact hT _ h.1 _ (ih pEdge _ (by simp; omega) h.2)
  | .asymClash r a b p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, List.contains_iff_mem] at h
      exact hT _ h.1.1 _ _ (ih p1 _ (by simp; omega) h.1.2) (ih p2 _ (by simp; omega) h.2)
  | .disjRoleClash r1 r2 a b ps p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
      obtain ⟨⟨⟨⟨⟨hne, hax⟩, hr1⟩, hr2⟩, hp1⟩, hp2⟩ := h
      have hdisj := hT _ hax
      have h1 := ih p1 _ (by simp; omega) hp1
      have h2 := ih p2 _ (by simp; omega) hp2
      have hpw : ∀ {l : List ObjectProperty},
          l.Pairwise (fun x y => ∀ u v, ¬ (objectHolds i x u v ∧ objectHolds i y u v)) →
          ∀ x y, x ∈ l → y ∈ l → x ≠ y → ∀ u v, ¬ (objectHolds i x u v ∧ objectHolds i y u v) := by
        intro l hp
        induction hp with
        | nil => intro _ _ hx; cases hx
        | cons hhd _ ihp =>
          intro x y hx hy hxy u v
          rcases List.mem_cons.mp hx with rfl | hx'
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd rfl hxy
            · exact hhd y hy' u v
          · rcases List.mem_cons.mp hy with rfl | hy'
            · intro ⟨hcx, hcy⟩; exact hhd x hx' u v ⟨hcy, hcx⟩
            · exact ihp x y hx' hy' hxy u v
      exact hpw hdisj (.named r1) (.named r2) hr1 hr2
        (fun he => hne (ObjectProperty.named.inj he)) _ _ ⟨h1, h2⟩
  | .sameDiffClash a b pSame pDiff =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h
      exact (diffFrom_holds_iff i a b).mp (ih pDiff _ (by simp; omega) h.2)
        ((sameAs_holds_iff i a b).mp (ih pSame _ (by simp; omega) h.1))
  | .swrlStep rule envI envD premises headFact =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      unfold checkRLProof at h
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at h
      cases hAtomEq : headFact.toSWRLAtom? with
      | none => rw [hAtomEq] at h; simp at h
      | some hAtom =>
        rw [hAtomEq] at h
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true,
          beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, hruleMem⟩, hBoundB⟩, ⟨⟨hHeadMem, hPremOk⟩, hBodyCov⟩⟩ := h
        have hBound : ∀ v ∈ rule.iVars, ∃ a ∈ namedInds, envI.lookup v = some a := by
          intro v hv
          have hv' := hBoundB v hv
          cases hlk : envI.lookup v with
          | none => rw [hlk] at hv'; cases hv'
          | some a =>
            rw [hlk] at hv'
            exact ⟨a, List.contains_iff_mem.mp hv', rfl⟩
        have hPremHolds : ∀ fp ∈ premises, axiomHolds i fp.1.toAxiom := by
          have hsub : ∀ l : List (RLFact × RLProof),
              (∀ fp ∈ l, fp ∈ premises) →
              checkRLProof.checkPremises tbox rules namedInds facts l = true →
              ∀ fp ∈ l, axiomHolds i fp.1.toAxiom := by
            intro l
            induction l with
            | nil => intro _ _ _ hm; cases hm
            | cons fp rest ihR =>
              intro hmem hok
              cases fp with
              | mk f p =>
                simp only [checkRLProof.checkPremises, Bool.and_eq_true] at hok
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ih p (.fact f) (sizeOf_lt_swrlStep (hmem (f, p) (List.mem_cons_self ..))) hok.1
                · exact ihR (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hok.2 x hx'
          exact hsub premises (fun _ h => h) hPremOk
        obtain ⟨x₀⟩ := i.objectNonempty
        obtain ⟨d₀⟩ := i.dataNonempty
        have hBody : ∀ a ∈ (rule.subst (envI.map fun (v, x) => (v, .named x)) envD).body,
            atomHolds bSem i (fun _ => x₀) (fun _ => d₀) a := by
          intro bAtom hbMem
          obtain ⟨⟨f, p⟩, hfpMem, hAtomF⟩ := hBodyCov bAtom hbMem
          exact (toSWRLAtom_holds_iff bSem i (fun _ => x₀) (fun _ => d₀) hAtomF).mpr
            (hPremHolds (f, p) hfpMem)
        have hHead := satisfiesDLSafeRule_ground_instance bSem (hR rule hruleMem)
          envI envD hBound (fun _ => x₀) (fun _ => d₀) hBody hAtom hHeadMem
        exact (toSWRLAtom_holds_iff bSem i (fun _ => x₀) (fun _ => d₀) hAtomEq).mp hHead
termination_by sizeOf pf

/-- **Kernel Soundness**: any accepted `RLProof` is a semantic consequence of `(tbox, rules, facts)`
    under **any** `DatatypeMap` and `BuiltinSemantics` (including `realDatatypeMap` and
    `realBuiltinSem`). -/
theorem checkRLProof_sound {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI} {facts : List TaggedRLFact}
    {i : Interpretation dm} {pf : RLProof} {goal : RLGoal}
    (hT : satisfies i tbox)
    (hR : ∀ r ∈ rules, satisfiesDLSafeRule bSem namedInds i r)
    (hF : ∀ tf ∈ facts, axiomHolds i tf.2.toAxiom)
    (h : checkRLProof tbox rules namedInds facts pf goal = true) :
    goal.holds i :=
  checkRLProof_sound_aux bSem hT hR hF pf goal h

/-- Entailment theorem: a verified fact proof implies `EntailsWithRules` under any `dm`/`bSem`. -/
theorem checkRLProof_entails {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {o tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI}
    {facts : List TaggedRLFact} {pf : RLProof} {f : RLFact}
    (hTsub : ∀ ax ∈ tbox, ax ∈ o)
    (hFsub : ∀ tf ∈ facts, tf.2.toAxiom ∈ o)
    (h : checkRLProof tbox rules namedInds facts pf (.fact f) = true) :
    EntailsWithRules dm bSem namedInds o rules [f.toAxiom] := by
  intro i ⟨assign, hsatO, hsatR⟩
  refine ⟨assign, fun ax hax => ?_⟩
  rw [List.mem_singleton.mp hax]
  exact checkRLProof_sound bSem
    (fun ax hax' => hsatO ax (hTsub ax hax'))
    hsatR
    (fun tf htf => hsatO tf.2.toAxiom (hFsub tf htf))
    h

/-- Inconsistency theorem: a verified clash proof implies `¬ SatisfiableWithRules`. -/
theorem checkRLProof_inconsistent {dm : DatatypeMap} (bSem : BuiltinSemantics dm)
    {o tbox : Ontology} {rules : List SWRLRule} {namedInds : List IRI}
    {facts : List TaggedRLFact} {pf : RLProof}
    (hTsub : ∀ ax ∈ tbox, ax ∈ o)
    (hFsub : ∀ tf ∈ facts, tf.2.toAxiom ∈ o)
    (h : checkRLProof tbox rules namedInds facts pf .clash = true) :
    ¬ SatisfiableWithRules dm bSem namedInds o rules := by
  rintro ⟨i, assign, hsatO, hsatR⟩
  exact checkRLProof_sound bSem
    (fun ax hax' => hsatO ax (hTsub ax hax'))
    hsatR
    (fun tf htf => hsatO tf.2.toAxiom (hFsub tf htf))
    h

/-- Monotonicity under fact-set / named-individual expansion (for incremental `assert`). -/
theorem checkRLProof_mono {tbox : Ontology} {rules : List SWRLRule}
    {n1 n2 : List IRI} {f1 f2 : List TaggedRLFact} (pf : RLProof) (goal : RLGoal)
    (hn : ∀ a ∈ n1, a ∈ n2) (hf : ∀ tf ∈ f1, tf ∈ f2)
    (h : checkRLProof tbox rules n1 f1 pf goal = true) :
    checkRLProof tbox rules n2 f2 pf goal = true := by
  have ih := fun (p : RLProof) (g : RLGoal) (hp : sizeOf p < sizeOf pf)
      (hchk : checkRLProof tbox rules n1 f1 p g = true) =>
    checkRLProof_mono p g hn hf hchk
  match pf with
  | .given id f =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h ⊢
      exact ⟨h.1, hf _ h.2⟩
  | .topInst a =>
    cases goal with
    | clash => exact h
    | fact g => cases g <;> exact h
  | .sub1 a c1 c2 p | .equivCls a c1 c2 _ p | .domain _ a _ c1 p | .range _ a _ c1 p
  | .subRole _ _ a _ p | .invRole _ _ a _ p | .invRoleRev _ _ a _ p | .symRole _ a _ p
  | .sameSym a _ p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨h.1, ih p _ (by simp; omega) h.2⟩
  | .sub2 _ _ _ _ p1 p2 | .allValues _ _ _ _ _ p1 p2 | .existL _ _ _ _ _ p1 p2
  | .transRole _ _ _ _ p1 p2 | .roleChain _ _ _ _ _ _ p1 p2 | .funcMerge _ _ _ _ p1 p2
  | .invFuncMerge _ _ _ _ p1 p2 | .sameTrans _ _ _ p1 p2 | .sameCls _ _ _ p1 p2
  | .sameObjL _ _ _ _ p1 p2 | .sameObjR _ _ _ _ p1 p2 | .sameData _ _ _ _ p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2⟩, ih p2 _ (by simp; omega) h.2⟩
  | .botClash a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash => exact ih p _ (by simp; omega) h
  | .irreflClash r a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih p _ (by simp; omega) h.2⟩
  | .negObjClash _ _ _ p1 p2 | .sameDiffClash _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨ih p1 _ (by simp; omega) h.1, ih p2 _ (by simp; omega) h.2⟩
  | .disjClsClash _ _ _ _ p1 p2 | .asymClash _ _ _ p1 p2 | .disjRoleClash _ _ _ _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2⟩, ih p2 _ (by simp; omega) h.2⟩
  | .swrlStep rule envI envD premises headFact =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      unfold checkRLProof at h ⊢
      cases hAtomEq : headFact.toSWRLAtom? with
      | none => simp [hAtomEq] at h
      | some hAtom =>
        simp only [hAtomEq, Bool.and_eq_true, List.all_eq_true] at h ⊢
        refine ⟨⟨h.1.1, fun v hv => ?_⟩, ⟨h.2.1.1, ?_⟩, h.2.2⟩
        · have hv' := h.1.2 v hv
          cases hlk : envI.lookup v with
          | none => rw [hlk] at hv'; cases hv'
          | some a =>
            rw [hlk] at hv'
            dsimp only at hv' ⊢
            exact List.contains_iff_mem.mpr (hn a (List.contains_iff_mem.mp hv'))
        · have hsub : ∀ l : List (RLFact × RLProof),
              (∀ fp ∈ l, fp ∈ premises) →
              checkRLProof.checkPremises tbox rules n1 f1 l = true →
              checkRLProof.checkPremises tbox rules n2 f2 l = true := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons fp rest ihR =>
              intro hmem hok
              cases fp with
              | mk f p =>
                simp only [checkRLProof.checkPremises, Bool.and_eq_true] at hok ⊢
                exact ⟨ih p (.fact f) (sizeOf_lt_swrlStep (hmem (f, p) (List.mem_cons_self ..))) hok.1,
                  ihR (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hok.2⟩
          exact hsub premises (fun _ hm => hm) h.2.1.2
termination_by sizeOf pf

/-- **DRed Retraction Preservation**: any proof that does not use `targetId` remains valid
    after retracting `targetId` from `facts`. -/
theorem checkRLProof_retract_preserve {tbox : Ontology} {rules : List SWRLRule}
    {namedInds : List IRI} {facts : List TaggedRLFact} {targetId : Nat}
    (pf : RLProof) (goal : RLGoal)
    (h : checkRLProof tbox rules namedInds facts pf goal = true)
    (hno : pf.usesId targetId = false) :
    checkRLProof tbox rules namedInds (facts.filter fun tf => tf.1 != targetId) pf goal = true := by
  have ih := fun (p : RLProof) (g : RLGoal) (hp : sizeOf p < sizeOf pf)
      (hchk : checkRLProof tbox rules namedInds facts p g = true)
      (hnp : p.usesId targetId = false) =>
    checkRLProof_retract_preserve p g hchk hnp
  match pf with
  | .given id f =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [RLProof.usesId, beq_eq_false_iff_ne] at hno
      simp only [checkRLProof, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_filter, bne_iff_ne] at h ⊢
      exact ⟨h.1, h.2, hno⟩
  | .topInst a =>
    cases goal with
    | clash => exact h
    | fact g => cases g <;> exact h
  | .sub1 a c1 c2 p | .equivCls a c1 c2 _ p | .domain _ a _ c1 p | .range _ a _ c1 p
  | .subRole _ _ a _ p | .invRole _ _ a _ p | .invRoleRev _ _ a _ p | .symRole _ a _ p
  | .sameSym a _ p =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨h.1, ih p _ (by simp; omega) h.2 hno⟩
  | .sub2 _ _ _ _ p1 p2 | .allValues _ _ _ _ _ p1 p2 | .existL _ _ _ _ _ p1 p2
  | .transRole _ _ _ _ p1 p2 | .roleChain _ _ _ _ _ _ p1 p2 | .funcMerge _ _ _ _ p1 p2
  | .invFuncMerge _ _ _ _ p1 p2 | .sameTrans _ _ _ p1 p2 | .sameCls _ _ _ p1 p2
  | .sameObjL _ _ _ _ p1 p2 | .sameObjR _ _ _ _ p1 p2 | .sameData _ _ _ _ p1 p2 =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      simp only [RLProof.usesId, Bool.or_eq_false_iff] at hno
      cases g <;> simp only [checkRLProof, Bool.and_eq_true] at h ⊢ <;>
        first | exact h | exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2 hno.1⟩, ih p2 _ (by simp; omega) h.2 hno.2⟩
  | .botClash a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash => exact ih p _ (by simp; omega) h hno
  | .irreflClash r a p =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih p _ (by simp; omega) h.2 hno⟩
  | .negObjClash _ _ _ p1 p2 | .sameDiffClash _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [RLProof.usesId, Bool.or_eq_false_iff] at hno
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨ih p1 _ (by simp; omega) h.1 hno.1, ih p2 _ (by simp; omega) h.2 hno.2⟩
  | .disjClsClash _ _ _ _ p1 p2 | .asymClash _ _ _ p1 p2 | .disjRoleClash _ _ _ _ _ p1 p2 =>
    cases goal with
    | fact _ => simp [checkRLProof] at h
    | clash =>
      simp only [RLProof.usesId, Bool.or_eq_false_iff] at hno
      simp only [checkRLProof, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, ih p1 _ (by simp; omega) h.1.2 hno.1⟩, ih p2 _ (by simp; omega) h.2 hno.2⟩
  | .swrlStep rule envI envD premises headFact =>
    cases goal with
    | clash => simp [checkRLProof] at h
    | fact g =>
      unfold checkRLProof at h ⊢
      cases hAtomEq : headFact.toSWRLAtom? with
      | none => simp [hAtomEq] at h
      | some hAtom =>
        simp only [hAtomEq, Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ⟨h.2.1.1, ?_⟩, h.2.2⟩
        have hsub : ∀ l : List (RLFact × RLProof),
            (∀ fp ∈ l, fp ∈ premises) →
            checkRLProof.checkPremises tbox rules namedInds facts l = true →
            RLProof.usesId.usesIdList targetId l = false →
            checkRLProof.checkPremises tbox rules namedInds
              (facts.filter fun tf => tf.1 != targetId) l = true := by
          intro l
          induction l with
          | nil => intro _ _ _; rfl
          | cons fp rest ihR =>
            intro hmem hok hnl
            cases fp with
            | mk f p =>
              simp only [RLProof.usesId.usesIdList, Bool.or_eq_false_iff] at hnl
              simp only [checkRLProof.checkPremises, Bool.and_eq_true] at hok ⊢
              exact ⟨ih p (.fact f) (sizeOf_lt_swrlStep (hmem (f, p) (List.mem_cons_self ..))) hok.1 hnl.1,
                ihR (fun y hy => hmem y (List.mem_cons_of_mem _ hy)) hok.2 hnl.2⟩
        exact hsub premises (fun _ hm => hm) h.2.1.2 hno
termination_by sizeOf pf

/-! ## 4. Untrusted Incremental RL + SWRL DRed Engine -/

/-- Check if a SWRL atom is a positive ground-matchable atom (no built-ins or data ranges). -/
private def isRLSWRLAtom : SWRLAtom → Bool
  | .classAtom (.named _) _ => true
  | .objectPropertyAtom (.named _) _ _ => true
  | .dataPropertyAtom _ _ _ => true
  | .sameIndividualAtom _ _ => true
  | .differentIndividualsAtom _ _ => true
  | _ => false

/-- Check if a SWRL rule can be forward-chained by the RL DRed engine. -/
private def isRLSWRLRule (r : SWRLRule) : Bool :=
  !r.body.isEmpty && !r.head.isEmpty &&
  r.body.all isRLSWRLAtom && r.head.all isRLSWRLAtom &&
  r.headIVars.all (r.bodyIVars.contains ·) &&
  r.headDVars.all (r.bodyDVars.contains ·)

/-- Pre-indexed OWL 2 RL TBox + positive DL-safe SWRL rules for fast incremental propagation. -/
structure CompiledRL where
  tbox : Ontology
  rules : List SWRLRule
  rlRules : List SWRLRule
  sub1ByC : Std.HashMap IRI (List IRI) := {}
  equivByC : Std.HashMap IRI (List (IRI × List ClassExpr)) := {}
  sub2ByC1 : Std.HashMap IRI (List (IRI × IRI)) := {}
  sub2ByC2 : Std.HashMap IRI (List (IRI × IRI)) := {}
  allByC : Std.HashMap IRI (List (IRI × IRI)) := {}           -- c ↦ [(r, d)]
  allByR : Std.HashMap IRI (List (IRI × IRI)) := {}           -- r ↦ [(c, d)]
  existLByRC : Std.HashMap (IRI × IRI) (List IRI) := {}       -- (r, c) ↦ [d]
  domByR : Std.HashMap IRI (List IRI) := {}
  rngByR : Std.HashMap IRI (List IRI) := {}
  subRoleByR : Std.HashMap IRI (List IRI) := {}
  invRoleByR : Std.HashMap IRI (List IRI) := {}               -- r ↦ [s] for inverse(r, s)
  invRoleRevByS : Std.HashMap IRI (List IRI) := {}            -- s ↦ [r] for inverse(r, s)
  symRoles : Std.HashSet IRI := {}
  transRoles : Std.HashSet IRI := {}
  chainByR1 : Std.HashMap IRI (List (IRI × IRI)) := {}        -- r1 ↦ [(r2, s)]
  chainByR2 : Std.HashMap IRI (List (IRI × IRI)) := {}        -- r2 ↦ [(r1, s)]
  funcRoles : Std.HashSet IRI := {}
  invFuncRoles : Std.HashSet IRI := {}
  disjClsByC : Std.HashMap IRI (List (IRI × List ClassExpr)) := {}
  irreflRoles : Std.HashSet IRI := {}
  asymRoles : Std.HashSet IRI := {}
  disjRoleByR : Std.HashMap IRI (List (IRI × List ObjectProperty)) := {}

/-- Compile an ontology's TBox axioms and DL-safe SWRL rules into indexed RL lookup tables. -/
def compileRL (tbox : Ontology) (rules : List SWRLRule) : CompiledRL := Id.run do
  let mut sub1ByC : Std.HashMap IRI (List IRI) := {}
  let mut equivByC : Std.HashMap IRI (List (IRI × List ClassExpr)) := {}
  let mut sub2ByC1 : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut sub2ByC2 : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut allByC : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut allByR : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut existLByRC : Std.HashMap (IRI × IRI) (List IRI) := {}
  let mut domByR : Std.HashMap IRI (List IRI) := {}
  let mut rngByR : Std.HashMap IRI (List IRI) := {}
  let mut subRoleByR : Std.HashMap IRI (List IRI) := {}
  let mut invRoleByR : Std.HashMap IRI (List IRI) := {}
  let mut invRoleRevByS : Std.HashMap IRI (List IRI) := {}
  let mut symRoles : Std.HashSet IRI := {}
  let mut transRoles : Std.HashSet IRI := {}
  let mut chainByR1 : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut chainByR2 : Std.HashMap IRI (List (IRI × IRI)) := {}
  let mut funcRoles : Std.HashSet IRI := {}
  let mut invFuncRoles : Std.HashSet IRI := {}
  let mut disjClsByC : Std.HashMap IRI (List (IRI × List ClassExpr)) := {}
  let mut irreflRoles : Std.HashSet IRI := {}
  let mut asymRoles : Std.HashSet IRI := {}
  let mut disjRoleByR : Std.HashMap IRI (List (IRI × List ObjectProperty)) := {}

  for ax in tbox do
    match ax with
    | .subClassOf (.named c1) (.named c2) =>
      sub1ByC := sub1ByC.insert c1 (c2 :: sub1ByC.getD c1 [])
    | .equivalentClasses cs =>
      let named := cs.filterMap fun | .named c => some c | _ => none
      for c1 in named do
        for c2 in named do
          if c1 != c2 then
            equivByC := equivByC.insert c1 ((c2, cs) :: equivByC.getD c1 [])
    | .subClassOf (.intersection (.named c1) (.named c2)) (.named d) =>
      sub2ByC1 := sub2ByC1.insert c1 ((c2, d) :: sub2ByC1.getD c1 [])
      sub2ByC2 := sub2ByC2.insert c2 ((c1, d) :: sub2ByC2.getD c2 [])
    | .subClassOf (.named c) (.objectAll (.named r) (.named d)) =>
      allByC := allByC.insert c ((r, d) :: allByC.getD c [])
      allByR := allByR.insert r ((c, d) :: allByR.getD r [])
    | .subClassOf (.objectSome (.named r) (.named c)) (.named d) =>
      existLByRC := existLByRC.insert (r, c) (d :: existLByRC.getD (r, c) [])
    | .objectPropertyDomain (.named r) (.named c) =>
      domByR := domByR.insert r (c :: domByR.getD r [])
    | .objectPropertyRange (.named r) (.named c) =>
      rngByR := rngByR.insert r (c :: rngByR.getD r [])
    | .subObjectProperty (.named r) (.named s) =>
      subRoleByR := subRoleByR.insert r (s :: subRoleByR.getD r [])
    | .subObjectPropertyChain [.named r1, .named r2] (.named s) =>
      chainByR1 := chainByR1.insert r1 ((r2, s) :: chainByR1.getD r1 [])
      chainByR2 := chainByR2.insert r2 ((r1, s) :: chainByR2.getD r2 [])
    | .inverseObjectProperties (.named r) (.named s) =>
      invRoleByR := invRoleByR.insert r (s :: invRoleByR.getD r [])
      invRoleRevByS := invRoleRevByS.insert s (r :: invRoleRevByS.getD s [])
    | .symmetricObjectProperty (.named r) =>
      symRoles := symRoles.insert r
    | .transitiveObjectProperty (.named r) =>
      transRoles := transRoles.insert r
    | .functionalObjectProperty (.named r) =>
      funcRoles := funcRoles.insert r
    | .inverseFunctionalObjectProperty (.named r) =>
      invFuncRoles := invFuncRoles.insert r
    | .disjointClasses cs =>
      let named := cs.filterMap fun | .named c => some c | _ => none
      for c1 in named do
        for c2 in named do
          if c1 != c2 then
            disjClsByC := disjClsByC.insert c1 ((c2, cs) :: disjClsByC.getD c1 [])
    | .irreflexiveObjectProperty (.named r) =>
      irreflRoles := irreflRoles.insert r
    | .asymmetricObjectProperty (.named r) =>
      asymRoles := asymRoles.insert r
    | .disjointObjectProperties ps =>
      let named := ps.filterMap fun | .named r => some r | _ => none
      for r1 in named do
        for r2 in named do
          if r1 != r2 then
            disjRoleByR := disjRoleByR.insert r1 ((r2, ps) :: disjRoleByR.getD r1 [])
    | _ => pure ()

  let rlRules := rules.filter isRLSWRLRule
  return {
    tbox, rules, rlRules, sub1ByC, equivByC, sub2ByC1, sub2ByC2, allByC, allByR,
    existLByRC, domByR, rngByR, subRoleByR, invRoleByR, invRoleRevByS, symRoles,
    transRoles, chainByR1, chainByR2, funcRoles, invFuncRoles, disjClsByC,
    irreflRoles, asymRoles, disjRoleByR
  }

/-- Live incremental OWL 2 RL + SWRL DRed state with persistent adjacency indices. -/
structure RLDRedState where
  compiled : CompiledRL
  activeFacts : List TaggedRLFact := []
  individuals : Std.HashSet IRI := {}
  derived : Std.HashMap RLFact RLProof := {}
  clashProof : Option RLProof := none
  -- Persistent adjacency indices
  clsByInd : Std.HashMap IRI (List IRI) := {}                 -- a ↦ [c]
  indByCls : Std.HashMap IRI (List IRI) := {}                 -- c ↦ [a]
  outByInd : Std.HashMap IRI (List (IRI × IRI)) := {}         -- a ↦ [(r, b)]
  inByInd : Std.HashMap IRI (List (IRI × IRI)) := {}          -- b ↦ [(r, a)]
  outByR : Std.HashMap (IRI × IRI) (List IRI) := {}           -- (r, a) ↦ [b]
  inByR : Std.HashMap (IRI × IRI) (List IRI) := {}            -- (r, b) ↦ [a]
  objByR : Std.HashMap IRI (List (IRI × IRI)) := {}           -- r ↦ [(a, b)]
  sameByInd : Std.HashMap IRI (List IRI) := {}                -- a ↦ [b] for sameAs a b
  dataByInd : Std.HashMap IRI (List (IRI × Literal)) := {}    -- a ↦ [(dp, lit)]
  dataByProp : Std.HashMap IRI (List (IRI × Literal)) := {}   -- dp ↦ [(a, lit)]

def RLDRedState.init (compiled : CompiledRL) : RLDRedState :=
  { compiled }

/-- Insert a newly derived fact into the state's persistent maps and indices. -/
private def indexFact (st : RLDRedState) (f : RLFact) (pf : RLProof) : RLDRedState :=
  let derived := st.derived.insert f pf
  match f with
  | .cls c a =>
    { st with
      derived
      clsByInd := st.clsByInd.insert a (c :: st.clsByInd.getD a [])
      indByCls := st.indByCls.insert c (a :: st.indByCls.getD c []) }
  | .obj r a b =>
    { st with
      derived
      outByInd := st.outByInd.insert a ((r, b) :: st.outByInd.getD a [])
      inByInd := st.inByInd.insert b ((r, a) :: st.inByInd.getD b [])
      outByR := st.outByR.insert (r, a) (b :: st.outByR.getD (r, a) [])
      inByR := st.inByR.insert (r, b) (a :: st.inByR.getD (r, b) [])
      objByR := st.objByR.insert r ((a, b) :: st.objByR.getD r []) }
  | .sameAs a b =>
    { st with
      derived
      sameByInd := st.sameByInd.insert a (b :: st.sameByInd.getD a []) }
  | .data dp a lit =>
    { st with
      derived
      dataByInd := st.dataByInd.insert a ((dp, lit) :: st.dataByInd.getD a [])
      dataByProp := st.dataByProp.insert dp ((a, lit) :: st.dataByProp.getD dp []) }
  | .negObj .. | .diffFrom .. =>
    { st with derived }

/-- Match a single `IArg` against a concrete individual `val` extending `envI`. -/
private def matchIArg (envI : List (IRI × IRI)) (arg : IArg) (val : IRI) : Option (List (IRI × IRI)) :=
  match arg with
  | .ind (.named a) => if a == val then some envI else none
  | .ind _ => none
  | .var v =>
    match envI.lookup v with
    | some prev => if prev == val then some envI else none
    | none => some ((v, val) :: envI)

/-- Match a single `DArg` against a concrete literal `val` extending `envD`. -/
private def matchDArg (envD : List (IRI × Literal)) (arg : DArg) (val : Literal) :
    Option (List (IRI × Literal)) :=
  match arg with
  | .lit l => if l == val then some envD else none
  | .var v =>
    match envD.lookup v with
    | some prev => if prev == val then some envD else none
    | none => some ((v, val) :: envD)

/-- Enumerate all groundings of a positive RL SWRL rule body against the current state,
    returning `(envI, envD, premises)` tuples (bounded to prevent combinatorial blowup). -/
private def matchSWRLBody (st : RLDRedState) (body : List SWRLAtom)
    (envI : List (IRI × IRI)) (envD : List (IRI × Literal))
    (prems : List (RLFact × RLProof)) (budget : Nat := 256) :
    List (List (IRI × IRI) × List (IRI × Literal) × List (RLFact × RLProof)) :=
  if budget == 0 then [] else
  match body with
  | [] => [(envI, envD, prems)]
  | atom :: rest =>
    let candidates : List (RLFact × List (IRI × IRI) × List (IRI × Literal)) :=
      match atom with
      | .classAtom (.named c) aArg =>
        let inds := match aArg with
          | .ind (.named a) => if st.derived.contains (.cls c a) then [a] else []
          | .var v =>
            match envI.lookup v with
            | some a => if st.derived.contains (.cls c a) then [a] else []
            | none => st.indByCls.getD c []
          | _ => []
        inds.filterMap fun a =>
          (matchIArg envI aArg a).map fun eI => (.cls c a, eI, envD)
      | .objectPropertyAtom (.named r) a1 a2 =>
        let pairs : List (IRI × IRI) :=
          match a1, a2 with
          | .ind (.named x), _ => (st.outByR.getD (r, x) []).map (x, ·)
          | .var v, _ =>
            match envI.lookup v with
            | some x => (st.outByR.getD (r, x) []).map (x, ·)
            | none =>
              match a2 with
              | .ind (.named y) => (st.inByR.getD (r, y) []).map (·, y)
              | .var v2 =>
                match envI.lookup v2 with
                | some y => (st.inByR.getD (r, y) []).map (·, y)
                | none => st.objByR.getD r []
              | _ => []
          | _, _ => []
        pairs.filterMap fun (x, y) =>
          (matchIArg envI a1 x).bind fun e1 =>
            (matchIArg e1 a2 y).map fun e2 => (.obj r x y, e2, envD)
      | .dataPropertyAtom dp aArg dArg =>
        let pairs : List (IRI × Literal) :=
          match aArg with
          | .ind (.named x) => (st.dataByInd.getD x []).filterMap fun (p, l) => if p == dp then some (x, l) else none
          | .var v =>
            match envI.lookup v with
            | some x => (st.dataByInd.getD x []).filterMap fun (p, l) => if p == dp then some (x, l) else none
            | none => st.dataByProp.getD dp []
          | _ => []
        pairs.filterMap fun (x, l) =>
          (matchIArg envI aArg x).bind fun eI =>
            (matchDArg envD dArg l).map fun eD => (.data dp x l, eI, eD)
      | .sameIndividualAtom a1 a2 =>
        let pairs : List (IRI × IRI) :=
          match a1 with
          | .ind (.named x) => (st.sameByInd.getD x []).map (x, ·)
          | .var v =>
            match envI.lookup v with
            | some x => (st.sameByInd.getD x []).map (x, ·)
            | none => []
          | _ => []
        pairs.filterMap fun (x, y) =>
          (matchIArg envI a1 x).bind fun e1 =>
            (matchIArg e1 a2 y).map fun e2 => (.sameAs x y, e2, envD)
      | _ => []
    (candidates.take budget).flatMap fun (f, eI, eD) =>
      match st.derived.get? f with
      | some pf => matchSWRLBody st rest eI eD ((f, pf) :: prems) (budget / 2 + 1)
      | none => []

/-- Ground a head atom into an `RLFact` given `(envI, envD)`. -/
private def groundHeadAtom? (envI : List (IRI × IRI)) (envD : List (IRI × Literal))
    (atom : SWRLAtom) : Option RLFact :=
  let evalI : IArg → Option IRI
    | .ind (.named a) => some a
    | .var v => envI.lookup v
    | _ => none
  let evalD : DArg → Option Literal
    | .lit l => some l
    | .var v => envD.lookup v
  match atom with
  | .classAtom (.named c) a => (evalI a).map (.cls c ·)
  | .objectPropertyAtom (.named r) a b =>
    (evalI a).bind fun x => (evalI b).map fun y => .obj r x y
  | .dataPropertyAtom dp a d =>
    (evalI a).bind fun x => (evalD d).map fun l => .data dp x l
  | .sameIndividualAtom a b =>
    (evalI a).bind fun x => (evalI b).map fun y => .sameAs x y
  | .differentIndividualsAtom a b =>
    (evalI a).bind fun x => (evalI b).map fun y => .diffFrom x y
  | _ => none

/-- Forward-propagate a queue of newly inserted RL facts against `st.compiled` (OWL 2 RL + SWRL). -/
private def propagateRL (st0 : RLDRedState) (initQueue : Array RLFact)
    (maxSteps : Nat := 100000) : RLDRedState × Nat := Id.run do
  let c := st0.compiled
  let mut st := st0
  let mut queue := initQueue
  let mut qi : Nat := 0
  let mut newCount : Nat := 0

  let addDerived := fun (s : RLDRedState) (q : Array RLFact) (nc : Nat) (f : RLFact) (pf : RLProof) =>
    if s.derived.contains f then (s, q, nc)
    else (indexFact s f pf, q.push f, nc + 1)

  while qi < queue.size && newCount < maxSteps do
    let f := queue[qi]!
    qi := qi + 1
    let some pf := st.derived.get? f | continue
    match f with
    | .cls cl a =>
      if cl == nothing && st.clashProof.isNone then
        st := { st with clashProof := some (.botClash a pf) }
      for (c2, cs) in c.disjClsByC.getD cl [] do
        if st.clashProof.isNone then
          if let some p2 := st.derived.get? (.cls c2 a) then
            st := { st with clashProof := some (.disjClsClash a cl c2 cs pf p2) }
      for sup in c.sub1ByC.getD cl [] do
        let (s1, q1, n1) := addDerived st queue newCount (.cls sup a) (.sub1 a cl sup pf)
        st := s1; queue := q1; newCount := n1
      for (sup, cs) in c.equivByC.getD cl [] do
        let (s1, q1, n1) := addDerived st queue newCount (.cls sup a) (.equivCls a cl sup cs pf)
        st := s1; queue := q1; newCount := n1
      for (c2, d) in c.sub2ByC1.getD cl [] do
        if let some p2 := st.derived.get? (.cls c2 a) then
          let (s1, q1, n1) := addDerived st queue newCount (.cls d a) (.sub2 a cl c2 d pf p2)
          st := s1; queue := q1; newCount := n1
      for (c1, d) in c.sub2ByC2.getD cl [] do
        if let some p1 := st.derived.get? (.cls c1 a) then
          let (s1, q1, n1) := addDerived st queue newCount (.cls d a) (.sub2 a c1 cl d p1 pf)
          st := s1; queue := q1; newCount := n1
      -- ObjectAllValuesFrom triggered by new class fact on source `a`
      for (r, d) in c.allByC.getD cl [] do
        for b in st.outByR.getD (r, a) [] do
          if let some pE := st.derived.get? (.obj r a b) then
            let (s1, q1, n1) := addDerived st queue newCount (.cls d b) (.allValues r a b cl d pE pf)
            st := s1; queue := q1; newCount := n1
      -- ObjectSomeValuesFrom LHS triggered by new class fact on target `a`
      for (r, src) in st.inByInd.getD a [] do
        if let some pE := st.derived.get? (.obj r src a) then
          for d in c.existLByRC.getD (r, cl) [] do
            let (s1, q1, n1) := addDerived st queue newCount (.cls d src) (.existL r src a cl d pE pf)
            st := s1; queue := q1; newCount := n1
      -- SameAs congruence on class facts
      for b in st.sameByInd.getD a [] do
        if let some pEq := st.derived.get? (.sameAs a b) then
          let (s1, q1, n1) := addDerived st queue newCount (.cls cl b) (.sameCls a b cl pEq pf)
          st := s1; queue := q1; newCount := n1

    | .obj r a b =>
      -- Clashes
      if st.clashProof.isNone then
        if let some pNeg := st.derived.get? (.negObj r a b) then
          st := { st with clashProof := some (.negObjClash r a b pf pNeg) }
        else if a == b && c.irreflRoles.contains r then
          st := { st with clashProof := some (.irreflClash r a pf) }
        else if c.asymRoles.contains r then
          if let some pRev := st.derived.get? (.obj r b a) then
            st := { st with clashProof := some (.asymClash r a b pf pRev) }
        if st.clashProof.isNone then
          for (r2, ps) in c.disjRoleByR.getD r [] do
            if st.clashProof.isNone then
              if let some p2 := st.derived.get? (.obj r2 a b) then
                st := { st with clashProof := some (.disjRoleClash r r2 a b ps pf p2) }
      -- Domain / Range
      for domC in c.domByR.getD r [] do
        let (s1, q1, n1) := addDerived st queue newCount (.cls domC a) (.domain r a b domC pf)
        st := s1; queue := q1; newCount := n1
      for rngC in c.rngByR.getD r [] do
        let (s1, q1, n1) := addDerived st queue newCount (.cls rngC b) (.range r a b rngC pf)
        st := s1; queue := q1; newCount := n1
      -- ObjectAllValuesFrom triggered by new edge (r, a, b)
      for (cl, d) in c.allByR.getD r [] do
        if let some pC := st.derived.get? (.cls cl a) then
          let (s1, q1, n1) := addDerived st queue newCount (.cls d b) (.allValues r a b cl d pf pC)
          st := s1; queue := q1; newCount := n1
      -- ObjectSomeValuesFrom LHS triggered by new edge (r, a, b)
      for cl in st.clsByInd.getD b [] do
        if let some pC := st.derived.get? (.cls cl b) then
          for d in c.existLByRC.getD (r, cl) [] do
            let (s1, q1, n1) := addDerived st queue newCount (.cls d a) (.existL r a b cl d pf pC)
            st := s1; queue := q1; newCount := n1
      -- Subrole / Inverse / Symmetric
      for s in c.subRoleByR.getD r [] do
        let (s1, q1, n1) := addDerived st queue newCount (.obj s a b) (.subRole r s a b pf)
        st := s1; queue := q1; newCount := n1
      for s in c.invRoleByR.getD r [] do
        let (s1, q1, n1) := addDerived st queue newCount (.obj s b a) (.invRole r s a b pf)
        st := s1; queue := q1; newCount := n1
      for r0 in c.invRoleRevByS.getD r [] do
        let (s1, q1, n1) := addDerived st queue newCount (.obj r0 b a) (.invRoleRev r0 r a b pf)
        st := s1; queue := q1; newCount := n1
      if c.symRoles.contains r then
        let (s1, q1, n1) := addDerived st queue newCount (.obj r b a) (.symRole r a b pf)
        st := s1; queue := q1; newCount := n1
      -- Transitive
      if c.transRoles.contains r then
        for dst in st.outByR.getD (r, b) [] do
          if let some p2 := st.derived.get? (.obj r b dst) then
            let (s1, q1, n1) := addDerived st queue newCount (.obj r a dst) (.transRole r a b dst pf p2)
            st := s1; queue := q1; newCount := n1
        for src in st.inByR.getD (r, a) [] do
          if let some p1 := st.derived.get? (.obj r src a) then
            let (s1, q1, n1) := addDerived st queue newCount (.obj r src b) (.transRole r src a b p1 pf)
            st := s1; queue := q1; newCount := n1
      -- Role chains
      for (r2, s) in c.chainByR1.getD r [] do
        for dst in st.outByR.getD (r2, b) [] do
          if let some p2 := st.derived.get? (.obj r2 b dst) then
            let (s1, q1, n1) := addDerived st queue newCount (.obj s a dst) (.roleChain r r2 s a b dst pf p2)
            st := s1; queue := q1; newCount := n1
      for (r1, s) in c.chainByR2.getD r [] do
        for src in st.inByR.getD (r1, a) [] do
          if let some p1 := st.derived.get? (.obj r1 src a) then
            let (s1, q1, n1) := addDerived st queue newCount (.obj s src b) (.roleChain r1 r s src a b p1 pf)
            st := s1; queue := q1; newCount := n1
      -- Functional / InverseFunctional
      if c.funcRoles.contains r then
        for b2 in st.outByR.getD (r, a) [] do
          if b2 != b then
            if let some p2 := st.derived.get? (.obj r a b2) then
              let (s1, q1, n1) := addDerived st queue newCount (.sameAs b b2) (.funcMerge r a b b2 pf p2)
              st := s1; queue := q1; newCount := n1
      if c.invFuncRoles.contains r then
        for a2 in st.inByR.getD (r, b) [] do
          if a2 != a then
            if let some p2 := st.derived.get? (.obj r a2 b) then
              let (s1, q1, n1) := addDerived st queue newCount (.sameAs a a2) (.invFuncMerge r a a2 b pf p2)
              st := s1; queue := q1; newCount := n1
      -- SameAs congruence on edges
      for a2 in st.sameByInd.getD a [] do
        if let some pEq := st.derived.get? (.sameAs a a2) then
          let (s1, q1, n1) := addDerived st queue newCount (.obj r a2 b) (.sameObjL r a a2 b pEq pf)
          st := s1; queue := q1; newCount := n1
      for b2 in st.sameByInd.getD b [] do
        if let some pEq := st.derived.get? (.sameAs b b2) then
          let (s1, q1, n1) := addDerived st queue newCount (.obj r a b2) (.sameObjR r a b b2 pEq pf)
          st := s1; queue := q1; newCount := n1

    | .negObj r a b =>
      if st.clashProof.isNone then
        if let some pE := st.derived.get? (.obj r a b) then
          st := { st with clashProof := some (.negObjClash r a b pE pf) }

    | .sameAs a b =>
      if st.clashProof.isNone then
        if let some pDiff := st.derived.get? (.diffFrom a b) then
          st := { st with clashProof := some (.sameDiffClash a b pf pDiff) }
      if a != b then
        let (s1, q1, n1) := addDerived st queue newCount (.sameAs b a) (.sameSym a b pf)
        st := s1; queue := q1; newCount := n1
      for c0 in st.sameByInd.getD b [] do
        if c0 != a then
          if let some p2 := st.derived.get? (.sameAs b c0) then
            let (s1, q1, n1) := addDerived st queue newCount (.sameAs a c0) (.sameTrans a b c0 pf p2)
            st := s1; queue := q1; newCount := n1
      for cl in st.clsByInd.getD a [] do
        if let some pC := st.derived.get? (.cls cl a) then
          let (s1, q1, n1) := addDerived st queue newCount (.cls cl b) (.sameCls a b cl pf pC)
          st := s1; queue := q1; newCount := n1
      for (r, dst) in st.outByInd.getD a [] do
        if let some pE := st.derived.get? (.obj r a dst) then
          let (s1, q1, n1) := addDerived st queue newCount (.obj r b dst) (.sameObjL r a b dst pf pE)
          st := s1; queue := q1; newCount := n1
      for (r, src) in st.inByInd.getD a [] do
        if let some pE := st.derived.get? (.obj r src a) then
          let (s1, q1, n1) := addDerived st queue newCount (.obj r src b) (.sameObjR r src a b pf pE)
          st := s1; queue := q1; newCount := n1
      for (dp, lit) in st.dataByInd.getD a [] do
        if let some pD := st.derived.get? (.data dp a lit) then
          let (s1, q1, n1) := addDerived st queue newCount (.data dp b lit) (.sameData dp a b lit pf pD)
          st := s1; queue := q1; newCount := n1

    | .diffFrom a b =>
      if st.clashProof.isNone then
        if let some pSame := st.derived.get? (.sameAs a b) then
          st := { st with clashProof := some (.sameDiffClash a b pSame pf) }

    | .data dp a lit =>
      for b in st.sameByInd.getD a [] do
        if let some pEq := st.derived.get? (.sameAs a b) then
          let (s1, q1, n1) := addDerived st queue newCount (.data dp b lit) (.sameData dp a b lit pEq pf)
          st := s1; queue := q1; newCount := n1

    -- Positive DL-safe SWRL rules: when the queue empties, do a sweep over `rlRules`
    if qi == queue.size && !c.rlRules.isEmpty && newCount < maxSteps then
      for rule in c.rlRules do
        let swrlMatches := matchSWRLBody st rule.body [] [] []
        for (envI, envD, prems) in swrlMatches do
          for hAtom in rule.head do
            if let some hf := groundHeadAtom? envI envD hAtom then
              if !st.derived.contains hf then
                let pfRule := RLProof.swrlStep rule envI envD prems hf
                let (s1, q1, n1) := addDerived st queue newCount hf pfRule
                st := s1; queue := q1; newCount := n1

  return (st, newCount)

/-- Incrementally assert a tagged ground `RLFact`. -/
def RLDRedState.assertFact (st0 : RLDRedState) (id : Nat) (f : RLFact) : RLDRedState × Nat := Id.run do
  let mut st := { st0 with activeFacts := (id, f) :: st0.activeFacts }
  let mut q : Array RLFact := #[]
  for a in f.individuals do
    if !st.individuals.contains a then
      st := { st with individuals := st.individuals.insert a }
      if !st.derived.contains (.cls thing a) then
        st := indexFact st (.cls thing a) (.topInst a)
        q := q.push (.cls thing a)
  if !st.derived.contains f then
    st := indexFact st f (.given id f)
    q := q.push f
  return propagateRL st q

/-- Incrementally retract assertion `targetId` using Delete-and-Rederive (DRed). -/
def RLDRedState.retractId (st : RLDRedState) (targetId : Nat) : RLDRedState × Nat × Nat := Id.run do
  let remaining := st.activeFacts.filter fun tf => tf.1 != targetId
  let mut invalidated : Nat := 0
  let mut affectedInds : Std.HashSet IRI := {}
  let mut kept : List (RLFact × RLProof) := []
  for (f, pf) in st.derived.toList do
    if pf.usesId targetId then
      invalidated := invalidated + 1
      for a in f.individuals do
        affectedInds := affectedInds.insert a
    else
      kept := (f, pf) :: kept
  let keptClash := match st.clashProof with
    | some pf => if pf.usesId targetId then none else some pf
    | none => none
  if invalidated == 0 && keptClash.isSome == st.clashProof.isSome then
    return ({ st with activeFacts := remaining, clashProof := keptClash }, 0, 0)
  -- Rebuild indexed state from surviving proofs
  let mut stMid : RLDRedState := {
    compiled := st.compiled
    activeFacts := remaining
    individuals := st.individuals
    clashProof := keptClash
  }
  for (f, pf) in kept do
    stMid := indexFact stMid f pf
  -- Re-seed remaining base facts & surviving facts touching affected individuals
  let mut q : Array RLFact := #[]
  for (fid, f) in remaining do
    if !stMid.derived.contains f then
      stMid := indexFact stMid f (.given fid f)
      q := q.push f
  for (f, _) in kept do
    if f.individuals.any (affectedInds.contains ·) then
      q := q.push f
  let (stFinal, rederived) := propagateRL stMid q
  return (stFinal, invalidated, rederived)

/-- Kernel-checked inconsistency query on the live RL DRed state. -/
def RLDRedState.checkClash (st : RLDRedState) : Option RLProof :=
  match st.clashProof with
  | some pf =>
    if checkRLProof st.compiled.tbox st.compiled.rules st.individuals.toList st.activeFacts pf .clash
    then some pf else none
  | none => none

/-- Kernel-checked ground fact entailment query on the live RL DRed state. -/
def RLDRedState.queryFact (st : RLDRedState) (f : RLFact) : Option RLProof :=
  match f with
  | .cls c a =>
    if c == thing then
      let pf := RLProof.topInst a
      if checkRLProof st.compiled.tbox st.compiled.rules st.individuals.toList st.activeFacts pf (.fact f)
      then some pf else none
    else
      match st.derived.get? f with
      | some pf =>
        if checkRLProof st.compiled.tbox st.compiled.rules st.individuals.toList st.activeFacts pf (.fact f)
        then some pf else none
      | none => none
  | _ =>
    match st.derived.get? f with
    | some pf =>
      if checkRLProof st.compiled.tbox st.compiled.rules st.individuals.toList st.activeFacts pf (.fact f)
      then some pf else none
    | none => none

end Sabrina.OWL2.IncrementalRL
