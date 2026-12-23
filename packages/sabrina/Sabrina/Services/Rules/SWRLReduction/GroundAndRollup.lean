import Sabrina.Semantics.Rules.SWRL
import Sabrina.Semantics.Rules.SWRLBuiltins
import Sabrina.Calculi.Tableau.SROIQD.Search
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealDecision
import Sabrina.Procedures.Classification.Hierarchy

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination.WiderData

/-! ### 1. Exact Ground-Atom and Ground-Rule Encoding into OWL 2 DL -/

/-- Encode a ground non-builtin SWRL atom as a global OWL 2 `ClassExpr` via
    `owl:topObjectProperty` (`U`) and nominals `{a}`:
    for any interpretation `i` and any `w : i.Object`, `classHolds i w ce ↔ atomHolds ... a`. -/
def encodeGroundAtom : SWRLAtom → Option ClassExpr
  | .classAtom c (.ind x) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) c))
  | .objectPropertyAtom r (.ind x) (.ind y) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.objectValue r y)))
  | .dataPropertyAtom p (.ind x) (.lit l) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.dataValue p l)))
  | .sameIndividualAtom (.ind x) (.ind y) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.oneOf [y])))
  | .differentIndividualsAtom (.ind x) (.ind y) =>
    some (.objectSome (.named topObjectProperty) (.intersection (.oneOf [x]) (.complement (.oneOf [y]))))
  | _ => none

/-- Encode a ground SWRL rule `B₁ ∧ … ∧ Bₘ → H₁ ∧ … ∧ Hₖ` as `k` OWL 2 `SubClassOf` axioms
    `owl:Thing ⊑ (¬enc(B₁) ⊔ … ⊔ ¬enc(Bₘ) ⊔ enc(Hⱼ))`. -/
def encodeGroundRule (gr : SWRLRule) : Option (List Axiom) := do
  let bodyCEs ← gr.body.mapM encodeGroundAtom
  let headCEs ← gr.head.mapM encodeGroundAtom
  let negBody := bodyCEs.map ClassExpr.complement
  return headCEs.map fun hce =>
    .subClassOf (.named thing) (ClassExpr.unite (negBody ++ [hce]))

/-! ### 2. Exhaustive Named-Individual Grounding (Exact Completeness) -/

/-- Enumerate all total assignments from `vars` to `namedInds`. -/
def allVarAssignments (namedInds : List IRI) : List IRI → List (List (IRI × IRI))
  | [] => [[]]
  | v :: rest =>
    let tail := allVarAssignments namedInds rest
    namedInds.flatMap fun a => tail.map fun env => (v, a) :: env

theorem lookup_map_named' (envI : List (IRI × IRI)) (v x : IRI)
    (h : envI.lookup v = some x) :
    (envI.map fun (w, a) => (w, Individual.named a)).lookup v = some (.named x) := by
  induction envI with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hvk : (v == k) with
    | true => simp only [hvk] at h ⊢; cases h; rfl
    | false => simp only [hvk] at h ⊢; exact ih h

/-- Ground a single data-variable-free DL-safe rule over all assignments to `namedInds`
    and encode each ground instance into OWL 2 DL axioms. -/
def groundRuleAllUsing (encode : SWRLRule → Option (List Axiom)) (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) := do
  let envs := allVarAssignments namedInds r.iVars
  let axLists ← envs.mapM fun env =>
    encode (r.subst (env.map fun (v, a) => (v, .named a)) [])
  return axLists.flatten

/-- Ground all individual assignments through the universal-role encoder. -/
def groundRuleAll (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) :=
  groundRuleAllUsing encodeGroundRule namedInds r

/-! ### 3. Nominal-Guarded Single-Variable Fast Encoding (Zero Grounding Blowup) -/

/-- Encode a unary SWRL atom whose only individual variable is `v` directly as a `ClassExpr`. -/
def encodeUnaryAtom (v : IRI) : SWRLAtom → Option ClassExpr
  | .classAtom c (.var w) => if w == v then some c else none
  | .classAtom c (.ind x) => encodeGroundAtom (.classAtom c (.ind x))
  | .objectPropertyAtom r (.var w) (.ind y) =>
    if w == v then some (.objectValue r y) else none
  | .objectPropertyAtom r (.ind x) (.var w) =>
    if w == v then some (.objectValue r.converse x) else none
  | .objectPropertyAtom r (.var w1) (.var w2) =>
    if w1 == v && w2 == v then some (.objectSelf r) else none
  | .objectPropertyAtom r (.ind x) (.ind y) =>
    encodeGroundAtom (.objectPropertyAtom r (.ind x) (.ind y))
  | .dataPropertyAtom p (.var w) (.lit l) =>
    if w == v then some (.dataValue p l) else none
  | .dataPropertyAtom p (.ind x) (.lit l) =>
    encodeGroundAtom (.dataPropertyAtom p (.ind x) (.lit l))
  | .sameIndividualAtom (.var w) (.ind y) =>
    if w == v then some (.oneOf [y]) else none
  | .sameIndividualAtom (.ind x) (.var w) =>
    if w == v then some (.oneOf [x]) else none
  | .sameIndividualAtom (.var w1) (.var w2) =>
    if w1 == v && w2 == v then some (.named thing) else none
  | .sameIndividualAtom (.ind x) (.ind y) =>
    encodeGroundAtom (.sameIndividualAtom (.ind x) (.ind y))
  | .differentIndividualsAtom (.var w) (.ind y) =>
    if w == v then some (.complement (.oneOf [y])) else none
  | .differentIndividualsAtom (.ind x) (.var w) =>
    if w == v then some (.complement (.oneOf [x])) else none
  | .differentIndividualsAtom (.var w1) (.var w2) =>
    if w1 == v && w2 == v then some (.named nothing) else none
  | .differentIndividualsAtom (.ind x) (.ind y) =>
    encodeGroundAtom (.differentIndividualsAtom (.ind x) (.ind y))
  | _ => none

/-- Encode a single-variable DL-safe rule `r` (with `r.iVars = [v]`) as ONE nominal-guarded
    `SubClassOf` axiom per head atom: `(oneOf(namedInds) ⊓ B₁ ⊓ … ⊓ Bₘ) ⊑ Hⱼ`. -/
def encodeUnaryRule (namedInds : List IRI) (r : SWRLRule) : Option (List Axiom) :=
  match r.iVars with
  | [v] => do
    let bodyCEs ← r.body.mapM (encodeUnaryAtom v)
    let headCEs ← r.head.mapM (encodeUnaryAtom v)
    let guard := ClassExpr.oneOf (namedInds.map Individual.named)
    let lhs := ClassExpr.intersect (guard :: bodyCEs)
    return headCEs.map fun hce => .subClassOf lhs hce
  | _ => none

/-! ### 3.5 Direct Single-Individual Ground Encoding & Tree-Shaped Individual Roll-Up -/

/-- Encode a ground SWRL atom directly relative to a single anchor individual `x`
    without introducing `owl:topObjectProperty`. -/
def encodeAtomAt (x : Individual) : SWRLAtom → Option ClassExpr
  | .classAtom c (.ind y) => if y == x then some c else none
  | .objectPropertyAtom r (.ind y) (.ind z) =>
    if y == x then some (.objectValue r z)
    else if z == x then some (.objectValue r.converse y)
    else none
  | .dataPropertyAtom p (.ind y) (.lit l) =>
    if y == x then some (.dataValue p l) else none
  | .sameIndividualAtom (.ind y) (.ind z) =>
    if y == x && z == x then some (.named thing)
    else if y == x then some (.oneOf [z])
    else if z == x then some (.oneOf [y])
    else none
  | .differentIndividualsAtom (.ind y) (.ind z) =>
    if y == x && z == x then some (.named nothing)
    else if y == x then some (.complement (.oneOf [z]))
    else if z == x then some (.complement (.oneOf [y]))
    else none
  | _ => none

def firstGroundInd? : List SWRLAtom → Option Individual
  | [] => none
  | .classAtom _ (.ind x) :: _ => some x
  | .objectPropertyAtom _ (.ind x) _ :: _ => some x
  | .dataPropertyAtom _ (.ind x) _ :: _ => some x
  | .sameIndividualAtom (.ind x) _ :: _ => some x
  | .differentIndividualsAtom (.ind x) _ :: _ => some x
  | _ :: rest => firstGroundInd? rest

/-- Encode a ground SWRL rule whose atoms all touch a single anchor individual `x`
    directly as `SubClassOf({x} ⊓ B₁ ⊓ … ⊓ Bₘ, Hⱼ)` without `owl:topObjectProperty`. -/
def encodeSingleIndGroundRule (gr : SWRLRule) : Option (List Axiom) := do
  let x ← firstGroundInd? (gr.body ++ gr.head)
  let bodyCEs ← gr.body.mapM (encodeAtomAt x)
  let headCEs ← gr.head.mapM (encodeAtomAt x)
  let lhs := ClassExpr.intersect (.oneOf [x] :: bodyCEs)
  return headCEs.map fun hce => .subClassOf lhs hce

/-- Extract the first linking `objectPropertyAtom` connecting `iv` to a distinct `IArg`,
    returning `(rel, anchor, remainingAtoms)`. -/
def extractFirstIndLink (iv : IRI) :
    List SWRLAtom → Option (ObjectProperty × IArg × List SWRLAtom)
  | [] => none
  | a :: rest =>
    match a with
    | .objectPropertyAtom rel anchor (.var w) =>
      if w == iv && anchor != .var iv then some (rel, anchor, rest)
      else (extractFirstIndLink iv rest).map fun (r', anc, tl) => (r', anc, a :: tl)
    | .objectPropertyAtom rel (.var w) anchor =>
      if w == iv && anchor != .var iv then some (rel.converse, anchor, rest)
      else (extractFirstIndLink iv rest).map fun (r', anc, tl) => (r', anc, a :: tl)
    | _ => (extractFirstIndLink iv rest).map fun (r', anc, tl) => (r', anc, a :: tl)

/-- Roll up a body-only individual variable `iv` linked via an `objectPropertyAtom` into a
    nominal-guarded existential restriction `∃rel.(oneOf(namedInds) ⊓ C₁ ⊓ … ⊓ Cₖ)` on the
    anchor argument, eliminating `iv` without grounding blowup. -/
def rollupOneIndVar (namedInds : List IRI) (r : SWRLRule) (iv : IRI) : Option SWRLRule :=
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
        let guard := ClassExpr.oneOf (namedInds.map Individual.named)
        let filler := ClassExpr.intersect (guard :: ces)
        some { r with body := .classAtom (.objectSome rel filler) anchor :: others }

/-- Iteratively roll up all eliminable body-only individual variables in `r`. -/
def rollupLocalIndVars (namedInds : List IRI) (r : SWRLRule) : SWRLRule :=
  r.bodyIVars.foldl (fun cur iv => (rollupOneIndVar namedInds cur iv).getD cur) r

end Sabrina.OWL2.SWRL
