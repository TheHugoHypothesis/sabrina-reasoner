import Sabrina.Semantics.Rules.SideBySide
import Sabrina.Semantics.OWL2.RealTransferFull
import Sabrina.Services.Rules.SWRLReduction.FastQuery
import Sabrina.Services.Rules.SWRLReduction.RuledForm
import Sabrina.Procedures.Classification.Taxonomy
import Sabrina.Strategy.Pipeline.Runtime

/-!
# Classification with rules between two classifications without

With DL-safe rules that are consistent with `o`, the named subsumptions lie between those of `o` and
those of `beside o`, the part no individual can reach. Both are classified without the rules. Where
they agree, only the consistency of `o` with the rules is left to decide; where they differ
(`openPairs`), one consistency check shows that the rules entail none of the pairs in question. When
it fails, this route gives no answer. Proofs: `BetweenSound`.

A datatype that nobody knows, such as `xsd:date`, may mean something else in each model. One reading
of it is enough for a model and for what the rules do not entail (`knownForm`).
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Classification (ClassHierarchy iriSet)

/-- Datatypes and literals with the same meaning in every interpretation. -/
def knownDatatype (t : IRI) : Bool := Datatypes.supportedDatatype t || t == literalDatatype
def knownLiteral (l : Literal) : Bool := (Datatypes.decodeLiteral l).isSome

/-- `beside o` bounds what the rules can add. -/
def besideApplies (o : Ontology) (rules : List SWRLRule) : Bool :=
  o.all (axiomApart knownDatatype knownLiteral) && rules.all (ruleApart knownDatatype knownLiteral)

/-- Reads each datatype of `o` that is neither known nor defined as `rdfs:Literal`. -/
def readings (o : Ontology) : List Axiom :=
  let defined := iriSet (o.filterMap fun
    | .datatypeDefinition t _ => some t
    | _ => none)
  let unknown := (o.flatMap RealTransferFull.axDatatypes).filter fun t =>
    !knownDatatype t && !defined.contains t
  (SROIQD.eraseDupsHash unknown).map fun t => .datatypeDefinition t (.datatype literalDatatype)

/-- `o` and its rules with one reading of the unknown datatypes and without definitions: it has no
    model that `o` has not, and entails every named subsumption that `o` does. `none` when there is
    nothing to read, or the definitions do not unfold. -/
def knownForm (o : Ontology) (rules : List SWRLRule) : Option (Ontology × List SWRLRule) :=
  let rs := readings o
  if rs.isEmpty && !o.any isDefinition then none else unfoldRuled (rs ++ o) rules

/-- Whether a model of `o` with its rules is found without a search. -/
def quickModel (N : List IRI) (o : Ontology) (rules : List SWRLRule) : Bool :=
  concreteGroundingExact o rules &&
  let rolled := rules.map fun r => (r, rollupLocalDataVars r)
  let (concrete, static) := rolled.partition fun (_, r) => needsConcreteGrounding r
  match groundConcreteRules o N concrete (static.flatMap fun (_, r) => headDataCandidates r) with
  | .error _ => false
  | .ok grounded =>
    match staticPass N (static.map Prod.snd) (grounded.map Prod.fst) [] with
    | .error _ => false
    | .ok (staticAxs, lazyRules) =>
      match cegarLoop true (o ++ staticAxs) N lazyRules (fun _ => rulesDataGround lazyRules) 32 [] with
      | some (some b, _) => b
      | _ => false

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

/-- Two halves of `gaps`, or of the classes of a single gap. -/
def halveGaps : List (IRI × List IRI) → Option (List (IRI × List IRI) × List (IRI × List IRI))
  | [] => none
  | [(a, bs)] =>
    if bs.length ≤ 1 then none
    else some ([(a, bs.take (bs.length / 2))], [(a, bs.drop (bs.length / 2))])
  | gaps => some (gaps.take (gaps.length / 2), gaps.drop (gaps.length / 2))

/-- Whether each of `gaps` is refuted: by one model for all, or, where `sat` refutes that they can
    hold together, by one for each half. (A class below `A ⊔ B` is below neither, but no object of it
    is outside both.) Where `sat` refutes a single pair or does not answer, classifying with the rules
    decides all of them faster than a search for each: `sat` may search for the first question only.
    `n`: at least the number of halvings. -/
def refuteGaps (sat : Bool → List Axiom → Option Bool) (x : IRI) :
    Nat → (search : Bool) → List (IRI × List IRI) → Bool
  | 0, _, _ => false
  | n + 1, search, gaps =>
    match sat search (gaps.map (besideWitness x)) with
    | none => false
    | some true => true
    | some false =>
      match halveGaps gaps with
      | none => false
      | some (l, r) => refuteGaps sat x n false l && refuteGaps sat x n false r

/-- The classes in `E ∩ NC` satisfiable in `low`, each with the classes of `NC` not already above it
    in `low`. Used when `besideClearable? o = some E` so `beside o` need not be classified. -/
def clearableGaps (NC : List IRI) (low : ClassHierarchy) (E : List IRI) : List (IRI × List IRI) :=
  let eSet := iriSet E
  let lowBot := iriSet low.unsatisfiable
  let sat := fun c => !lowBot.contains c
  let lowSub : Std.HashSet (IRI × IRI) :=
    (low.subsumptionsFrom fun c => eSet.contains c && sat c).foldl (fun s p => s.insert p) {}
  (NC.filter fun a => eSet.contains a && sat a).map fun a =>
    (a, NC.filter fun b => !lowSub.contains (a, b))

/-- Whether `beside o` has only axioms of `o`: no class expression names an individual. Then what
    `beside o` entails, `o` entails, and its classification is the answer. -/
def besideWithin (o : Ontology) : Bool :=
  o.all fun ax => match besideAxiom ax with
    | some b => b == ax
    | none => true

/-- Classification over `NC` between the classifications of `o` and `beside o`. `consistent`
    decides whether `o` has a model with the rules, `sat _ extra` whether `extra ++ o` has one;
    `x?` is an individual the rules range over. With `o₀?`, the answer is for that ontology, and `o`
    is its `knownForm`: a model of `o` is one of it, but `o` may be inconsistent alone. -/
def classifyBetween (o : Ontology) (decls : List FunctionalSyntax.EntityDecl)
    (rules : List SWRLRule) (numWorkers : Nat) (profilePairs : Bool) (strategy : Strategy)
    (consistent : Unit → Option Bool) (sat : (search : Bool) → List Axiom → Option Bool)
    (x? : Unit → Option IRI) (NC : List IRI) (o₀? : Option Ontology := none) :
    Option ClassHierarchy :=
  if !besideApplies o rules then none else
  let run := fun (name : String) (o' : Ontology) => Observability.timed name fun _ =>
    Classifiers.classifyOntologyFastRuntime o' decls numWorkers none profilePairs strategy (some NC)
  -- First of all: with inconsistent rules the answer must not wait for a hard classification.
  match Observability.timed "rules.consistency" consistent with
  | none => none
  | some false =>
    if o₀?.isSome then none
    else some { consistent := false, classes := NC, unsatisfiable := NC, pairs := [] }
  | some true =>
  let without := fun (_ : Unit) => run "rules.without_individuals" (beside o)
  if o₀?.isNone && besideWithin o then without () else
  match if o₀?.isNone then besideClearable? o else none with
  | some E =>
    match run "rules.with_individuals" o with
    | none => none
    | some low =>
      if !low.consistent then none else
      let rawGaps := clearableGaps NC low E
      let gaps := askedGaps low rawGaps
      match Observability.timed "rules.open_pairs"
          (fun _ => gaps.isEmpty || (x? ()).any fun x =>
            refuteGaps sat x (gaps.length + (gaps.map (·.2.length)).sum) true gaps)
          (fun ok => [("classes", .nat gaps.length),
            ("pairs", .nat (rawGaps.map (·.2.length)).sum),
            ("asked", .nat (gaps.map (·.2.length)).sum), ("ok", .bool ok)]) with
      | true => some low
      | false => none
  | none =>
  match Classifiers.par2 without fun _ => run "rules.with_individuals" (o₀?.getD o) with
  | (some up, some low) =>
    if !up.consistent || !low.consistent then none else
    let gaps := askedGaps low (openPairs NC low up)
    match Observability.timed "rules.open_pairs"
        (fun _ => gaps.isEmpty || (x? ()).any fun x =>
          refuteGaps sat x (gaps.length + (gaps.map (·.2.length)).sum) true gaps)
        (fun ok => [("classes", .nat gaps.length),
          ("pairs", .nat ((openPairs NC low up).map (·.2.length)).sum),
          ("asked", .nat (gaps.map (·.2.length)).sum), ("ok", .bool ok)]) with
    | true => some low
    | false => none
  | _ => none

end Sabrina.OWL2.SWRL
