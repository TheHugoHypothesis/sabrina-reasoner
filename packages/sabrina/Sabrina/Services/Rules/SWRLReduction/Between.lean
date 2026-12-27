import Sabrina.Semantics.Rules.SideBySide
import Sabrina.Services.Rules.SWRLReduction.FastQuery
import Sabrina.Procedures.Classification.Taxonomy
import Sabrina.Strategy.Pipeline.Runtime

/-!
# Classification with rules between two classifications without

With DL-safe rules that are consistent with `o`, the named subsumptions lie between those of `o` and
those of `beside o`, the part no individual can reach. Both are classified without the rules. Where
they agree, only the consistency of `o` with the rules is left to decide; where they differ
(`openPairs`), one consistency check per class shows that the rules entail none of the pairs in
question. When they do entail one, this route gives no answer. Proofs: `BetweenSound`.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Classification (ClassHierarchy iriSet)

/-- Datatypes and literals with the same meaning in every interpretation. -/
def knownDatatype (t : IRI) : Bool := Datatypes.supportedDatatype t
def knownLiteral (l : Literal) : Bool := (Datatypes.decodeLiteral l).isSome

/-- `beside o` bounds what the rules can add. -/
def besideApplies (o : Ontology) (rules : List SWRLRule) : Bool :=
  o.all (axiomApart knownDatatype knownLiteral) && rules.all (ruleApart knownDatatype knownLiteral)

/-- The union of the classes `cs`, balanced. -/
def unionOfClasses : Nat → List IRI → ClassExpr
  | _, [] => .named nothing
  | _, [c] => .named c
  | 0, c :: cs => .union (.named c) (unionOfClasses 0 cs)
  | n + 1, cs =>
    .union (unionOfClasses n (cs.take (cs.length / 2))) (unionOfClasses n (cs.drop (cs.length / 2)))

/-- The classes satisfiable in `low`, each with the classes of `NC` above it in `up` only; a class
    unsatisfiable in `up` only is listed even with none. -/
def openPairs (NC : List IRI) (low up : ClassHierarchy) : List (IRI × List IRI) :=
  let lowBot := iriSet low.unsatisfiable
  let upBot := iriSet up.unsatisfiable
  let sat := fun c => !lowBot.contains c
  let lowSub : Std.HashSet (IRI × IRI) :=
    (low.subsumptionsFrom sat).foldl (fun s p => s.insert p) {}
  let pairs := (up.subsumptionsFrom sat).filter fun p => sat p.1 && !lowSub.contains p
  let subs := iriSet (pairs.map Prod.fst)
  (NC.filter fun a => sat a && (upBot.contains a || subs.contains a)).map fun a =>
    (a, (pairs.filter fun p => p.1 == a).map Prod.snd)

/-- The members of `bs` that `low` has below no other member, when they are above all of them:
    what is outside these is outside every class of `bs`. -/
def topmost (sups : Std.HashMap IRI (List IRI)) (bs : List IRI) : List IRI :=
  let place : Std.HashMap IRI Nat := bs.zipIdx.foldl (fun m (b, i) => m.insert b i) {}
  let keep := bs.zipIdx.filterMap fun (b, i) =>
    let hidden := (sups.getD b []).any fun c =>
      match place[c]? with
      | some j => j < i || (j != i && !(sups.getD c []).contains b)
      | none => false
    if hidden then none else some b
  let kept := iriSet keep
  if bs.all fun b => kept.contains b || (sups.getD b []).any kept.contains then keep else bs

/-- `gaps`, each with the topmost of its classes only. -/
def askedGaps (low : ClassHierarchy) (gaps : List (IRI × List IRI)) : List (IRI × List IRI) :=
  let ask := iriSet (gaps.flatMap (·.2))
  let sups : Std.HashMap IRI (List IRI) := (low.subsumptionsFrom ask.contains).foldl
    (fun m p => if ask.contains p.1 && ask.contains p.2 then
      m.alter p.1 fun l => some (p.2 :: l.getD []) else m) {}
  gaps.map fun g => (g.1, topmost sups g.2)

/-- Some object is in `a` and in none of `bs`, said of the individual `x` through a fresh property. -/
def besideWitness (x : IRI) (gap : IRI × List IRI) : Axiom :=
  witnessAssertion queryWitnessRole x
    (.intersection (.named gap.1) (.complement (unionOfClasses gap.2.length gap.2)))

/-- Whether `gap.1` is below none of `gap.2`: a model with an object in the class and in none of
    them, or one for each half of them. A class below `A ⊔ B` is below neither, but no object of
    it is outside both. -/
def refuteGap (sat : List Axiom → Option Bool) (x : IRI) : Nat → IRI × List IRI → Bool
  | 0, gap => sat [besideWitness x gap] == some true
  | n + 1, gap => sat [besideWitness x gap] == some true || (1 < gap.2.length &&
      refuteGap sat x n (gap.1, gap.2.take (gap.2.length / 2)) &&
      refuteGap sat x n (gap.1, gap.2.drop (gap.2.length / 2)))

/-- Whether each of `gaps` is refuted: by one model for all, or each by its own. -/
def refuteGaps (sat : List Axiom → Option Bool) (x : IRI) (gaps : List (IRI × List IRI)) : Bool :=
  sat (gaps.map (besideWitness x)) == some true ||
    gaps.all fun g => refuteGap sat x g.2.length g

/-- Whether `beside o` has only axioms of `o`: no class expression names an individual. Then what
    `beside o` entails, `o` entails, and its classification is the answer. -/
def besideWithin (o : Ontology) : Bool :=
  o.all fun ax => match besideAxiom ax with
    | some b => b == ax
    | none => true

/-- Classification over `NC` between the classifications of `o` and `beside o`. `consistent`
    decides whether `o` has a model with the rules, `sat extra` whether `extra ++ o` has one;
    `x?` is an individual the rules range over. -/
def classifyBetween (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat) (profilePairs : Bool) (strategy : Strategy)
    (consistent : Unit → Option Bool) (sat : List Axiom → Option Bool)
    (x? : Unit → Option IRI) (NC : List IRI) : Option ClassHierarchy :=
  if !besideApplies o rules then none else
  let run := fun (name : String) (o' : Ontology) => Observability.timed name fun _ =>
    Classifiers.classifyOntologyFastRuntime o' decls numWorkers none profilePairs strategy (some NC)
  -- First of all: with inconsistent rules the answer must not wait for a hard classification.
  match Observability.timed "rules.consistency" consistent with
  | none => none
  | some false => some { consistent := false, classes := NC, unsatisfiable := NC, pairs := [] }
  | some true =>
  let without := fun (_ : Unit) => run "rules.without_individuals" (beside o)
  if besideWithin o then without () else
  match Classifiers.par2 without fun _ => run "rules.with_individuals" o with
  | (some up, some low) =>
    if !up.consistent || !low.consistent then none else
    let gaps := askedGaps low (openPairs NC low up)
    match Observability.timed "rules.open_pairs"
        (fun _ => gaps.isEmpty || (x? ()).any fun x => refuteGaps sat x gaps)
        (fun ok => [("classes", .nat gaps.length),
          ("pairs", .nat ((openPairs NC low up).map (·.2.length)).sum),
          ("asked", .nat (gaps.map (·.2.length)).sum), ("ok", .bool ok)]) with
    | true => some low
    | false => none
  | _ => none

end Sabrina.OWL2.SWRL
