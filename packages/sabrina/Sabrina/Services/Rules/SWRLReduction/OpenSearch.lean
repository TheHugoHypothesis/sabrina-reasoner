import Sabrina.Services.Rules.SWRLReduction.OpenLemmas

/-!
# Exact case search for DL-safe rules over data values nobody asserted

`decideWithSWRLDataCegar?` adds the encoding of a violated rule instance to the ontology. An
instance over unconnected individuals (two ages compared, say) has no encoding without
`owl:topObjectProperty`, on which the model finder gives up. `openSearch` splits on the instance
instead. In every model of the rules an instance `b₁ ∧ … ∧ bₖ → h` meets one of the cases

* `b₁, …, bₖ, h`, or
* `b₁, …, bᵢ₋₁, ¬bᵢ` for some `i`,

and each literal over named individuals is one assertion axiom (`atomFact`, `atomDenial`). So the
search only ever adds assertions. The first case is tried first: it pins the data values the model
chose and fires the rule, so it behaves as a chase.

An asserted literal gives no case. An instance whose whole body is asserted, by the ontology or the
case, is forced: it fires before any value that a model merely chose is pinned (`forcedFirst`).

A model that satisfies every rule instance answers `sat`; when every case is refuted, the answer is
`unsat`. `openSearch_sat` and `openSearch_unsat` prove both for the official semantics, without
`concreteGroundingExact`.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD

/-! ## 1. Ground literals as assertions -/

/-- The axiom that states a ground atom. -/
def atomFact : SWRLAtom → Option Axiom
  | .classAtom c (.ind x) => some (.classAssertion c x)
  | .objectPropertyAtom r (.ind x) (.ind y) => some (.objectAssertion r x y)
  | .dataPropertyAtom p (.ind x) (.lit l) => some (.dataAssertion p x l)
  | .sameIndividualAtom (.ind x) (.ind y) => some (.sameIndividuals [x, y])
  | .differentIndividualsAtom (.ind x) (.ind y) => some (.differentIndividuals [x, y])
  | _ => none

/-- The axiom that denies a ground atom. -/
def atomDenial : SWRLAtom → Option Axiom
  | .classAtom c (.ind x) => some (.classAssertion (.complement c) x)
  | .objectPropertyAtom r (.ind x) (.ind y) => some (.negativeObjectAssertion r x y)
  | .dataPropertyAtom p (.ind x) (.lit l) => some (.negativeDataAssertion p x l)
  | .sameIndividualAtom (.ind x) (.ind y) => some (.differentIndividuals [x, y])
  | .differentIndividualsAtom (.ind x) (.ind y) => some (.sameIndividuals [x, y])
  | _ => none

/-! ## 2. The cases of a list of ground instances -/

/-- The axiom is asserted: `known` to the ontology, or in the case `acc`. -/
def isAsserted (known : Axiom → Bool) (acc : List Axiom) (f : Axiom) : Bool :=
  known f || acc.contains f

/-- The instances whose body is asserted before the others; only them, if there are any and
    `alone`. -/
def forcedFirst (known : Axiom → Bool) (acc : List Axiom) (alone : Bool) (grs : List SWRLRule) :
    List SWRLRule :=
  let (forced, others) := grs.partition fun gr =>
    gr.body.all fun b => (atomFact b).any (isAsserted known acc)
  if alone && !forced.isEmpty then forced else forced ++ others

/-- Split on the body `bs`: the cases that deny a literal, and `acc` with every literal added.
    Asserted literals are skipped. -/
def splitBody (known : Axiom → Bool) (acc : List Axiom) : List SWRLAtom → Option (List (List Axiom) × List Axiom)
  | [] => some ([], acc)
  | b :: bs =>
    match atomFact b, atomDenial b with
    | some f, some d =>
      if isAsserted known acc f then splitBody known acc bs
      else (splitBody known (f :: acc) bs).map fun (cs, full) => ((d :: acc) :: cs, full)
    | _, _ => none

/-- The cases of the ground instances `grs`, the one in which all fire first. -/
def splitInstances (known : Axiom → Bool) (acc : List Axiom) :
    List SWRLRule → Option (List Axiom × List (List Axiom))
  | [] => some (acc, [])
  | gr :: grs =>
    match splitBody known acc gr.body, gr.head.mapM atomFact with
    | some (cs, full), some hs =>
      (splitInstances known (hs.filter (fun h => !full.contains h) ++ full) grs).map fun (all, cs') =>
        (all, cs ++ cs')
    | _, _ => none

/-! ## 3. One step: a verified model, a refutation, or violated instances -/

/-- What the model finder shows about an ontology. -/
inductive ModelProbe where
  | model (m : SROIQDModel)
  | refuted
  | unknown

/-- Look for a finite model of `cur`, or refute it. -/
def modelProbe (cur : Ontology) : ModelProbe :=
  if !cur.realFree then .unknown else
  let slow := fun (_ : Unit) =>
    if Classification.fastConsistencyCheck cur == some false then ModelProbe.refuted else .unknown
  match Normalize.normalizeWithDefs cur with
  | none => .unknown
  | some (_, p) =>
    if problemHasRealOrBuiltIn p then slow () else
    let limits := SROIQD.Limits.forProblem p
    match SROIQD.propose p limits with
    | none => slow ()
    | some ev =>
      if !(p.checkSimple && SROIQD.checkEvidence p limits.worlds ev) then slow () else
      match ev with
      | .refutation _ _ => .refuted
      | .model m => .model m

inductive OpenProbe where
  | model (m : SROIQDModel)
  | refuted
  | violated (grs : List SWRLRule)
  | unknown

/-- Above this many violated instances only the instances are returned, without range lemmas. -/
def lemmaCap : Nat := 64

/-- Look for a finite model of `cur` and check every instance of `rules` in it. Violated instances
    come after their range lemmas over `rs`, so that a case is refuted for a whole range first. -/
def openProbe (rs : List DataRange) (cur : Ontology) (N : List IRI) (rules : List SWRLRule)
    (maxBatch : Nat) : OpenProbe :=
  match modelProbe cur with
  | .unknown => .unknown
  | .refuted => .refuted
  | .model m =>
    match findViolatedGroundRules m N rules maxBatch with
    | some [] => .model m
    | some grs =>
      .violated ((if grs.length ≤ lemmaCap then openLemmas m rs N rules else []) ++ grs)
    | none => .unknown

/-- What a verified model shows: `cur` and the rules hold in it, for some reading of the defined
    datatypes. -/
def ModelWitness (cur : Ontology) (N : List IRI) (rules : List SWRLRule) (m : SROIQDModel) : Prop :=
  ∃ (defs : Normalize.DatatypeDefs) (hlit : defs.lookup literalDatatype = none)
    (hbi : ∀ t, datatypeMap.builtin t → defs.lookup t = none),
    satisfies (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) cur ∧
    ∀ r ∈ rules, satisfiesDLSafeRule stdBuiltinSem N
      (Normalize.withExpandedDefs m.toInterpretation defs hlit hbi) r

/-! ## 4. The search -/

inductive OpenResult where
  /-- A model of the ontology, the case it was found in, and the rules. -/
  | sat (case : List Axiom) (m : SROIQDModel)
  | unsat
  | unknown

/-- Search the open cases depth first, for at most `n` steps. `closed`: every case left behind was
    refuted; `known`: axioms of `o`; `alone`: forced instances fire without the others. -/
def openSearch (known : Axiom → Bool) (alone : Bool) (rs : List DataRange) (o : Ontology)
    (N : List IRI) (rules : List SWRLRule) (maxBatch : Nat) :
    Nat → Bool → List (List Axiom) → OpenResult
  | _, closed, [] => if closed then .unsat else .unknown
  | 0, _, _ :: _ => .unknown
  | n + 1, closed, c :: cs =>
    match openProbe rs (c ++ o) N rules maxBatch with
    | .model m => .sat c m
    | .refuted => openSearch known alone rs o N rules maxBatch n closed cs
    | .violated grs =>
      match splitInstances known c (forcedFirst known c alone grs) with
      | some (all, cs') => openSearch known alone rs o N rules maxBatch n closed (all :: cs' ++ cs)
      | none => openSearch known alone rs o N rules maxBatch n false cs
    | .unknown => openSearch known alone rs o N rules maxBatch n false cs

end Sabrina.OWL2.SWRL
