import Sabrina.Calculi.Tableau.SROIQD.ExactSubsumption
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Procedures.Classification.HierarchyBuild

/-! # Per-class exact classification

`classifyExact` classifies with the exact SROIQ(D) tableau alone, one class at a time and in
parallel. For a class `a` it works on the ⊥-module of `a`:

1. one query `a ⊑ ⊥` decides satisfiability, and its countermodel is kept;
2. a class outside the module's signature is not a subsumer (`not_entails_sub_of_absent`);
3. a candidate separated from `a` in a kept countermodel is not a subsumer (`exactSub_harvest`);
4. every remaining candidate is one `exactSub?` query, whose countermodel is kept as well.

Every step is proved, so `classifyExact_sound_complete` needs no certificate check. It is the
complete step behind the coupled classifier. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Classification
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Datatypes (datatypeMap)

/-! ### Signature inclusion, decided -/

def sigSubsetB (a b : Sig) : Bool :=
  a.cls.all b.hasCls && a.obj.all b.hasObj && a.data.all b.hasData

def subAx (a b : IRI) : Axiom := .subClassOf (.named a) (.named b)

/-! ### One class -/

/-- Countermodels kept for class `a`: each was returned by `exactSub?` on `a`'s module. -/
def ModelsFrom (mod : Ontology) (ms : Array SROIQDModel) : Prop :=
  ∀ m ∈ ms, ∃ x y t, exactSub? mod x y = some (t, some m)

def notSpecial (c : IRI) : Bool := c != thing && c != nothing

/-- The named subsumers of the satisfiable class `a` among `bs`. `mod`, `σ` is `a`'s module. -/
def subsumersOf (idx : LocalityIndex) (o mod : Ontology) (σ : Sig) (a : IRI) :
    List IRI → Array SROIQDModel → Option (List IRI)
  | [], _ => some []
  | b :: bs, ms =>
    if b == a then (subsumersOf idx o mod σ a bs ms).map (b :: ·)
    else if b == nothing then subsumersOf idx o mod σ a bs ms
    else if !σ.hasCls b && b != thing then subsumersOf idx o mod σ a bs ms
    else if sigSubsetB (axiomSig (subAx a b)) σ then
      if notSpecial a && notSpecial b && ms.any (separatedAt · a b) then
        subsumersOf idx o mod σ a bs ms
      else
        match exactSub? mod a b with
        | none => none
        | some (true, _) => (subsumersOf idx o mod σ a bs ms).map (b :: ·)
        | some (false, m?) => subsumersOf idx o mod σ a bs (ms ++ m?.toArray)
    else
      match exactSub? (extractBotModuleWithIndex idx o (axiomSig (subAx a b))).1 a b with
      | none => none
      | some (t, _) =>
        if t then (subsumersOf idx o mod σ a bs ms).map (b :: ·) else subsumersOf idx o mod σ a bs ms

/-- Is `a` unsatisfiable? Decided on `a`'s module when the query fits its signature (the
    countermodel is then kept), otherwise on the query's own module. -/
def unsatQuery (idx : LocalityIndex) (o : Ontology) (a : IRI) :
    Option (Bool × Option SROIQDModel) :=
  if sigSubsetB (axiomSig (subAx a nothing)) (extractBotModuleWithIndex idx o (exprSig (.named a))).2 then
    exactSub? (extractBotModuleWithIndex idx o (exprSig (.named a))).1 a nothing
  else (exactSub? (extractBotModuleWithIndex idx o (axiomSig (subAx a nothing))).1 a nothing).map
    fun r => (r.1, none)

/-- Facts about one class: whether it is unsatisfiable, and otherwise its named subsumers. -/
def classFactsExact (idx : LocalityIndex) (o : Ontology) (named : List IRI) (a : IRI) :
    Option (Bool × List IRI) :=
  match unsatQuery idx o a with
  | none => none
  | some (true, _) => some (true, [])
  | some (false, m?) =>
    (subsumersOf idx o (extractBotModuleWithIndex idx o (exprSig (.named a))).1
      (extractBotModuleWithIndex idx o (exprSig (.named a))).2 a named m?.toArray).map (false, ·)

/-! ### The classifier -/

def factsTable (facts : List (IRI × Option (Bool × List IRI))) :
    Std.HashMap IRI (Bool × List IRI) :=
  facts.foldl (init := {}) fun m af =>
    match af.2 with
    | some v => m.insert af.1 v
    | none => m

/-- Classify `o` with the exact tableau alone, class by class in parallel. -/
def classifyExact (o : Ontology) (named : List IRI) (numWorkers : Nat := 8) : Option ClassHierarchy :=
  let idx := LocalityIndex.build o
  match exactSat? (extractBotModuleWithIndex idx o Sig.empty).1 with
  | none => none
  | some false =>
    some { consistent := false, classes := named, unsatisfiable := named,
           subsumptions := [], equivalences := [], directParents := [] }
  | some true =>
    let facts := mapParallel numWorkers (fun a => (a, classFactsExact idx o named a)) named
    if facts.all (·.2.isSome) then
      let tbl := factsTable facts
      let isUnsat := fun a => (tbl[a]?.map (·.1)).getD false
      let subsOf := fun a => ((tbl[a]?.map (·.2)).getD []).toArray
      some (buildHierarchy named isUnsat subsOf numWorkers)
    else none

end Sabrina.OWL2.Classifiers
