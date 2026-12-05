import Sabrina.Engines.Saturation.Horn.Canonical
import Sabrina.Procedures.Classification.Hierarchy

/-!
Refute candidate subsumptions `a ⊑ b` with checked models of a Horn encoding of `a ⊓ ¬b`.

For each candidate `(a, b)`, a fresh class `Z` gets `Z ⊑ a`, `Z ⊓ b ⊑ ⊥`, and Horn axioms
that push `¬b` one step through `b`'s definition. Many candidates share one saturation of
`module ∪ Z-axioms`, where the module covers all of their classes. A repaired canonical model
is accepted only by `harvestVerifiedCBModel`, which checks it against that extended
ontology. If a checked summary shows a `Z`-world without `b`, that world is also an
`a`-world, because `Z ⊑ a` holds in the model. Locality then transfers the refutation to the
full ontology, as it does for module models. The encoding may strengthen `¬b` (a fixed
disjunct, one negated conjunct), so an unsatisfiable `Z` proves nothing and is ignored.
Only checked refutations are used.
-/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction

private partial def conjParts : ClassExpr → List ClassExpr
  | .intersection a b => conjParts a ++ conjParts b
  | .named c => if c == thing then [] else [.named c]
  | e => [e]

private partial def unionParts : ClassExpr → List ClassExpr
  | .union a b => unionParts a ++ unionParts b
  | .named c => if c == nothing then [] else [.named c]
  | e => [e]

/-- Horn axioms describing a fresh `z` below `a` and outside `b`. `supsOf` returns
    verified named superclasses. Undecided covering unions above `a` are fixed to a
    disjunct that avoids `b`. -/
private def negAxioms (defs : Std.HashMap IRI ClassExpr) (supsOf : IRI → Std.HashSet IRI)
    (z a b : IRI) : List Axiom :=
  let bot := ClassExpr.named nothing
  let supsA := supsOf a
  let choices := supsA.toList.filterMap fun x =>
    match defs[x]? with
    | some rhs =>
      let ds := (unionParts rhs).filterMap fun | .named d => some d | _ => none
      if ds.length < 2 || ds.any supsA.contains then none
      else ds.find? fun d => d != b && !(supsOf d).contains b
    | none => none
  let base := [Axiom.subClassOf (.named z) (.named a),
               Axiom.subClassOf (.intersection (.named z) (.named b)) bot] ++
    choices.map fun d => Axiom.subClassOf (.named z) (.named d)
  match defs[b]? with
  | none => base
  | some rhs =>
    let us := unionParts rhs
    if us.length ≥ 2 then
      base ++ us.map fun c => Axiom.subClassOf (.intersection (.named z) c) bot
    else
      let parts := conjParts rhs
      let namedNew := parts.find? fun | .named d => !supsA.contains d | _ => false
      let exist? := parts.find? fun | .objectSome _ _ => true | _ => false
      match namedNew.orElse fun _ => exist? with
      | some (.named d) => base ++ [Axiom.subClassOf (.intersection (.named z) (.named d)) bot]
      | some (.objectSome r e) =>
        let tilde := z ++ "~"
        base ++ [Axiom.subClassOf (.named z) (.objectAll r (.named tilde)),
                 Axiom.subClassOf (.intersection (.named tilde) e) bot]
      | _ => base

def negRefuteFreshPrefix : String := "urn:sabrina:neg-refute:"

/-- One saturation for `pairs`, each with its own fresh class. Returns checked summary
    entries rewritten for the left-hand class, the refuted pairs, and whether every axiom
    of the extended ontology held in the repaired model. -/
private def negAttempt (o : Ontology) (idx : LocalityIndex) (supsOf : IRI → Std.HashSet IRI)
    (tag : Nat) (pairs : List (IRI × IRI)) :
    List (IRI × List IRI) × List (IRI × IRI) × Bool :=
  if pairs.isEmpty then ([], [], true) else
  let sig := pairs.foldl (fun (s : Sig) (a, b) => (s.addCls a).addCls b) Sig.empty
  let (mod, _) := extractBotModuleWithIndex idx o sig
  let defs : Std.HashMap IRI ClassExpr := mod.foldl (init := {}) fun defs ax =>
    match ax with
    | .equivalentClasses [.named x, rhs] | .equivalentClasses [rhs, .named x] =>
      if defs.contains x then defs else defs.insert x rhs
    | _ => defs
  let zs := pairs.zipIdx.map fun ((a, b), i) => (s!"{negRefuteFreshPrefix}{tag}:{i}", a, b)
  let ext := mod ++ zs.flatMap fun (z, a, b) => negAxioms defs supsOf z a b
  let norm := extractHornSHIQ ext
  let nC := norm.table.classes.size
  let cert := saturateHornSHI norm (max 4096 (nC * 2)) 10 (max 32768 (nC * 16))
  if !checkCBSound norm cert 1 then ([], [], false) else
  let (m0, w0) := buildCBCanonicalModel ext norm cert
  let (m, w, valid) :=
    if ext.all (checkCBAxiom m0) then (m0, w0, true)
    else
      let (m1, w1) := repairCBCanonicalModel ext (extractNamedSubs norm cert) m0 w0
      (m1, w1, ext.all (checkCBAxiom m1))
  let names := Classification.collectNamedClasses ext
  let nset : Std.HashSet IRI := names.foldl (·.insert ·) {}
  let emptyIdx : LocalityIndex :=
    { axioms := #[], clsIdx := {}, objIdx := {}, dataIdx := {}, alwaysNonLocal := #[] }
  let extIdx := if valid then emptyIdx else LocalityIndex.build ext
  let summary := harvestVerifiedCBModel ext extIdx names nset m w 1
  let byZ : Std.HashMap IRI (List IRI) := summary.foldl (fun mp (c, cand) => mp.insert c cand) {}
  let isFresh := fun (c : IRI) => c.startsWith negRefuteFreshPrefix
  let (entries, refuted) := zs.foldl (init := ([], [])) fun (entries, refuted) (z, a, b) =>
    match byZ[z]? with
    | some cand => if cand.contains b then (entries, refuted)
      else ((a, cand.filter (!isFresh ·)) :: entries, (a, b) :: refuted)
    | none => (entries, refuted)
  (entries, refuted, valid)

/-- Checked refutation entries for a batch of candidate pairs sharing one saturation.
    `harvestVerifiedCBModel` already handles partial models when some axioms fail, so
    each batch runs one saturation without serial per-LHS retries. -/
def negRefuteBatch (o : Ontology) (idx : LocalityIndex) (supsOf : IRI → Std.HashSet IRI)
    (tag : Nat) (pairs : List (IRI × IRI)) : List (IRI × List IRI) × List (IRI × IRI) :=
  let (entries, refuted, _) := negAttempt o idx supsOf tag pairs
  (entries, refuted)

end Sabrina.OWL2.HornCB
