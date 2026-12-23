import Sabrina.Services.Rules.SWRLReduction.GroundAndRollup
import Proofs.Calculi.Tableau.SROIQD.Termination.ForestUnraveling

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-! ### 4. Unified Exact Encoding for Data-Variable-Free DL-Safe Rules -/

/-- Check whether a single SWRL atom is trivially unsatisfiable under every assignment
    (e.g., `DifferentIndividuals(a, a)` or `owl:Nothing(x)`). -/
def isVacuousAtom : SWRLAtom → Bool
  | .differentIndividualsAtom (.ind x) (.ind y) => x == y
  | .classAtom (.named c) _ => c == nothing
  | _ => false

/-- Check whether a SWRL rule body is trivially unsatisfiable under every assignment. -/
def isVacuousBody (body : List SWRLAtom) : Bool :=
  body.any isVacuousAtom

private def isVarIArg (v : IRI) : IArg → Bool
  | .var u => u == v
  | .ind _ => false

/-- Binary inter-variable degree of `v` in a single SWRL atom.
    Variables participating in many binary/inequality atoms with other variables are grounded
    first to break cycles and joins in the rule body graph. -/
def varBinaryDegree (v : IRI) : SWRLAtom → Nat
  | .objectPropertyAtom _ (.var u1) (.var u2) =>
    if u1 == u2 then 0
    else (if u1 == v then 2 else 0) + (if u2 == v then 2 else 0)
  | .sameIndividualAtom (.var u1) (.var u2)
  | .differentIndividualsAtom (.var u1) (.var u2) =>
    if u1 == u2 then 0
    else (if u1 == v then 4 else 0) + (if u2 == v then 4 else 0)
  | _ => 0

/-- Count of unary/local atoms (`classAtom`, `dataPropertyAtom`, self-loop) attached to `v`.
    Variables carrying local atoms are kept ungrounded longer so their constraints fold
    directly into nominal-anchored unary class expressions without `owl:topObjectProperty`. -/
def varLocalAtomCount (v : IRI) : SWRLAtom → Nat
  | .classAtom _ x => if isVarIArg v x then 1 else 0
  | .dataPropertyAtom _ x _ => if isVarIArg v x then 1 else 0
  | .objectPropertyAtom _ (.var u1) (.var u2) => if u1 == u2 && u1 == v then 1 else 0
  | _ => 0

def varGroundScore (r : SWRLRule) (v : IRI) : Nat :=
  let binDeg :=
    r.body.foldl (fun acc a => acc + varBinaryDegree v a) 0 +
    r.head.foldl (fun acc a => acc + varBinaryDegree v a) 0
  let locCnt :=
    r.body.foldl (fun acc a => acc + varLocalAtomCount v a) 0 +
    r.head.foldl (fun acc a => acc + varLocalAtomCount v a) 0
  1000 + binDeg - min 1000 locCnt

/-- Pick the highest-scoring variable from `vs` (guaranteed to be a member of `vs`
    when `some v` is returned). -/
def pickGroundVar (r : SWRLRule) : List IRI → Option IRI
  | [] => none
  | v :: vs =>
    some (vs.foldl (fun best u =>
      if varGroundScore r u > varGroundScore r best then u else best) v)

/-- Budget-bounded `mapM` + flatten: fails fast with `none` if the total emitted axioms
    exceed `budget`. Vacuous branches returning `some []` consume zero budget. -/
def mapMBudget {α β : Type} (f : Nat → α → Option (List β)) :
    Nat → List α → Option (List β)
  | _, [] => some []
  | budget, a :: as =>
    match f budget a with
    | none => none
    | some xs =>
      if xs.length > budget then none
      else
        match mapMBudget f (budget - xs.length) as with
        | none => none
        | some ys => some (xs ++ ys)

/-- Recursive tree-rolling + partial-grounding encoder for any data-variable-free DL-safe rule:
    - Prunes trivially vacuous bodies (`DifferentIndividuals(a, a)`, `owl:Nothing(x)`) to `[]`.
    - Iteratively rolls up body-only individual variables into nominal-guarded `∃r.(oneOf(N) ⊓ …)`.
    - Encodes 0-variable rules via `encodeSingleIndGroundRule` (no `topObjectProperty`) or `encodeGroundRule`.
    - Encodes 1-variable rules via `encodeUnaryRule` (1 axiom per head atom, $O(1)$ in $|N_I|$).
    - For $\ge 2$ variables, instantiates the highest-degree cycle-breaking variable over `namedInds`
      and recurses so tree/chain/diamond rules collapse to linear $O(|N_I|)$ ordinary OWL 2 axioms. -/
def encodeRuleSmartAux (namedInds : List IRI) : Nat → SWRLRule → Option (List Axiom)
  | 0, r => if isVacuousBody r.body then some [] else groundRuleAll namedInds r
  | fuel + 1, r =>
    if isVacuousBody r.body then some []
    else
      let r' := rollupLocalIndVars namedInds r
      if isVacuousBody r'.body then some []
      else
        match r'.iVars with
        | [] =>
          match encodeSingleIndGroundRule r' with
          | some axs => some axs
          | none => encodeGroundRule r'
        | [_] =>
          match encodeUnaryRule namedInds r' with
          | some axs => some axs
          | none => groundRuleAll namedInds r'
        | vs =>
          match pickGroundVar r' vs with
          | none => groundRuleAll namedInds r'
          | some v =>
            (namedInds.mapM fun a =>
              encodeRuleSmartAux namedInds fuel (r'.subst [(v, .named a)] [])).map List.flatten

/-- Encode a data-variable-free DL-safe rule using tree-shaped individual roll-up,
    nominal-guarded unary encoding, direct single-individual grounding, and recursive
    partial grounding (with exact `topObjectProperty` fallback for disconnected ground rules). -/
def encodeDLSafeRule (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) :=
  encodeRuleSmartAux namedInds (r.iVars.length + 1) r

/-- Encode a list of data-variable-free DL-safe rules into OWL 2 DL axioms. -/
def groundAllRules (namedInds : List IRI) (rules : List SWRLRule) : Option (List Axiom) :=
  (rules.mapM (encodeDLSafeRule namedInds)).map List.flatten

def encodeGroundNominal (r : SWRLRule) : Option (List Axiom) :=
  match encodeSingleIndGroundRule r with
  | some axs => some axs
  | none => encodeGroundRule r

def requiresNominalSelf (r : SWRLRule) : Bool :=
  (r.body ++ r.head).any fun
    | .objectPropertyAtom _ a b => decide (a = b)
    | _ => false

/-- Encode self edges using explicit nominals. This avoids OWL's simplicity
    restriction on ObjectHasSelf when a rule reads a non-simple property. -/
def groundAllRulesNominalSelf (names : List IRI) (rules : List SWRLRule) : Option (List Axiom) :=
  (rules.mapM (fun r => if requiresNominalSelf r then groundRuleAllUsing encodeGroundNominal names r
    else encodeDLSafeRule names r)).map List.flatten

/-! ### 4b. Nominal-Anchored & Auxiliary-Guard DL-Safe Encoding (Motik–Sattler–Studer) -/

/-- `guard` holds on every named individual in `namedInds` (sufficient for rule soundness). -/
def GuardCovers {dm : DatatypeMap} (namedInds : List IRI) (i : Interpretation dm)
    (guard : ClassExpr) : Prop :=
  ∀ a ∈ namedInds, classHolds i (i.individuals (.named a)) guard

/-- `guard` holds on an object iff it interprets some named individual in `namedInds`. -/
def GuardExact {dm : DatatypeMap} (namedInds : List IRI) (i : Interpretation dm)
    (guard : ClassExpr) : Prop :=
  ∀ x, classHolds i x guard ↔ ∃ a ∈ namedInds, x = i.individuals (.named a)

/-- Encode a single-variable DL-safe rule `r` (`r.iVars = [v]`) using an explicit domain guard `guard`. -/
def encodeUnaryRuleWithGuard (guard : ClassExpr) (r : SWRLRule) : Option (List Axiom) :=
  match r.iVars with
  | [v] => do
    let bodyCEs ← r.body.mapM (encodeUnaryAtom v)
    let headCEs ← r.head.mapM (encodeUnaryAtom v)
    let lhs := ClassExpr.intersect (guard :: bodyCEs)
    return headCEs.map fun hce => .subClassOf lhs hce
  | _ => none

/-- Nominal-anchored encoding for a single-variable rule `r` (`r.iVars = [v]`) whose body
    links `v` to a concrete individual `a` via an object property `rel`. Ground body atoms
    touching `a` are folded directly into the nominal anchor `{a} ⊓ anchorBody`, emitting
    `SubClassOf({a} ⊓ anchorBody, ObjectAllValuesFrom(rel, ¬(guard ⊓ varBody) ⊔ hce))`
    without `owl:topObjectProperty`. -/
def encodeAnchoredUnaryRuleWithGuard (guard : ClassExpr) (r : SWRLRule) : Option (List Axiom) :=
  match r.iVars with
  | [v] =>
    match extractFirstIndLink v r.body with
    | some (rel, .ind a, rest) => do
      let isAnchor := fun b : SWRLAtom => b.iVars.isEmpty && (encodeAtomAt a b).isSome
      let anchorBody := rest.filter isAnchor
      let varBody := rest.filter (fun b => !isAnchor b)
      let anchorCEs ← anchorBody.mapM (encodeAtomAt a)
      let varCEs ← varBody.mapM (encodeUnaryAtom v)
      let headCEs ← r.head.mapM (encodeUnaryAtom v)
      let lhs := ClassExpr.intersect (.oneOf [a] :: anchorCEs)
      let varCond := ClassExpr.intersect (guard :: varCEs)
      return headCEs.map fun hce =>
        .subClassOf lhs (.objectAll rel (.union (.complement varCond) hce))
    | _ => none
  | _ => none

/-- Roll up a body-only individual variable `iv` using an explicit domain guard `guard`. -/
def rollupOneIndVarWithGuard (guard : ClassExpr) (r : SWRLRule) (iv : IRI) : Option SWRLRule :=
  if r.headIVars.contains iv then none
  else
    let mentioning := r.body.filter fun a => a.iVars.contains iv
    let others := r.body.filter fun a => !a.iVars.contains iv
    match extractFirstIndLink iv mentioning with
    | none => none
    | some (rel, anchor, restMent) =>
      match restMent.mapM (encodeUnaryAtom iv) with
      | none => none
      | some ces =>
        let filler := ClassExpr.intersect (guard :: ces)
        some { r with body := .classAtom (.objectSome rel filler) anchor :: others }

def rollupLocalIndVarsWithGuard (guard : ClassExpr) (r : SWRLRule) : SWRLRule :=
  r.bodyIVars.foldl (fun cur iv => (rollupOneIndVarWithGuard guard cur iv).getD cur) r

/-- Guard-parameterized smart encoder preferring nominal-anchored unary axioms
    (`encodeAnchoredUnaryRuleWithGuard`, zero `owl:topObjectProperty`) before general
    unary and recursive partial grounding, with vacuous-body pruning, cycle-breaking
    variable selection, and an axiom-count grounding budget (`budget`). -/
def encodeRuleSmartAuxWithGuard (namedInds : List IRI) (guard : ClassExpr) :
    Nat → Nat → SWRLRule → Option (List Axiom)
  | 0, _, r => if isVacuousBody r.body then some [] else groundRuleAll namedInds r
  | fuel + 1, budget, r =>
    if isVacuousBody r.body then some []
    else
      let r' := rollupLocalIndVarsWithGuard guard r
      if isVacuousBody r'.body then some []
      else
        match r'.iVars with
        | [] =>
          match encodeSingleIndGroundRule r' with
          | some axs => some axs
          | none => encodeGroundRule r'
        | [_] =>
          match encodeAnchoredUnaryRuleWithGuard guard r' with
          | some axs => some axs
          | none =>
            match encodeUnaryRuleWithGuard guard r' with
            | some axs => some axs
            | none => groundRuleAll namedInds r'
        | vs =>
          if budget == 0 && !namedInds.isEmpty then none
          else
            match pickGroundVar r' vs with
            | none => groundRuleAll namedInds r'
            | some v =>
              mapMBudget (fun b a =>
                encodeRuleSmartAuxWithGuard namedInds guard fuel b (r'.subst [(v, .named a)] []))
                budget namedInds

def defaultSWRLGroundingBudget : Nat := 20000

def encodeDLSafeRuleWithGuard (namedInds : List IRI) (guard : ClassExpr) (r : SWRLRule)
    (maxAxioms : Nat := defaultSWRLGroundingBudget) :
    Option (List Axiom) :=
  encodeRuleSmartAuxWithGuard namedInds guard (r.iVars.length + 1) maxAxioms r

def groundAllRulesWithGuard (namedInds : List IRI) (guard : ClassExpr) (rules : List SWRLRule)
    (maxAxioms : Nat := defaultSWRLGroundingBudget) :
    Option (List Axiom) :=
  (rules.mapM (fun r => encodeDLSafeRuleWithGuard namedInds guard r maxAxioms)).map List.flatten

/-- ABox guard assertions `ClassAssertion(guardCls, a)` for each named individual `a ∈ namedInds`. -/
def dlSafeGuardAssertions (guardCls : IRI) (namedInds : List IRI) : List Axiom :=
  namedInds.map fun a => .classAssertion (.named guardCls) (.named a)

/-- Check whether class IRI `g` occurs anywhere inside a `ClassExpr`. -/
def classExprHasClass (g : IRI) : ClassExpr → Bool
  | .named c => c == g
  | .complement c => classExprHasClass g c
  | .intersection a b | .union a b => classExprHasClass g a || classExprHasClass g b
  | .oneOf _ => false
  | .objectSome _ c | .objectAll _ c
  | .objectMin _ _ c | .objectMax _ _ c | .objectExact _ _ c => classExprHasClass g c
  | .objectValue _ _ | .objectSelf _ => false
  | .dataSome _ _ | .dataAll _ _ | .dataValue _ _
  | .dataMin _ _ _ | .dataMax _ _ _ | .dataExact _ _ _ => false

def axiomHasClass (g : IRI) : Axiom → Bool
  | .subClassOf a b => classExprHasClass g a || classExprHasClass g b
  | .equivalentClasses cs | .disjointClasses cs => cs.any (classExprHasClass g)
  | .disjointUnion c cs => (c == g) || cs.any (classExprHasClass g)
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c =>
    classExprHasClass g c
  | .hasKey c _ _ | .classAssertion c _ => classExprHasClass g c
  | _ => false

def ontologyHasClass (g : IRI) (o : Ontology) : Bool :=
  o.any (axiomHasClass g)

def atomHasClass (g : IRI) : SWRLAtom → Bool
  | .classAtom c _ => classExprHasClass g c
  | _ => false

def ruleHasClass (g : IRI) (r : SWRLRule) : Bool :=
  r.body.any (atomHasClass g) || r.head.any (atomHasClass g)

def rulesHaveClass (g : IRI) (rules : List SWRLRule) : Bool :=
  rules.any (ruleHasClass g)

/-- Pick a fresh auxiliary class IRI not occurring in `o`, `rules`, or `extra`. -/
def freshGuardClass (o : Ontology) (rules : List SWRLRule) (extra : List IRI := []) : IRI :=
  let base := "urn:sabrina:swrl:O"
  let rec go : Nat → Nat → IRI
    | 0, k => s!"{base}_{k}"
    | fuel + 1, k =>
      let cand := if k == 0 then base else s!"{base}_{k}"
      if cand != thing && cand != nothing &&
          !ontologyHasClass cand o && !rulesHaveClass cand rules && !extra.contains cand then
        cand
      else go fuel (k + 1)
  go (o.length + rules.length + extra.length + 4) 0

def withClassExt {dm : DatatypeMap} (i : Interpretation dm) (g : IRI)
    (hNeThing : g ≠ thing) (hNeNothing : g ≠ nothing) (ext : i.Object → Prop) : Interpretation dm :=
  { i with
    classes := fun c x => if c == g then ext x else i.classes c x
    thingExt := fun x => by simp [beq_false_of_ne hNeThing.symm, i.thingExt x]
    nothingExt := fun x => by simp [beq_false_of_ne hNeNothing.symm, i.nothingExt x] }

end Sabrina.OWL2.SWRL
