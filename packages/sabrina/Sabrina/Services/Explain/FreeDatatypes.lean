import Sabrina.Services.Rules.SWRLReduction.RuledForm
import Sabrina.Services.Explain.FreeDataDecision

/-!
# Datatypes without a definition

A part of an ontology can use a datatype and leave out its `DatatypeDefinition`. The datatype then
stands for any set of data values. `freeSolve` extends an exact consistency check to such inputs by
adding definitions, which the check already handles:

* A model of the ontology with **some** definition added is a model of the ontology, so one
  consistent candidate settles "consistent" (`sat_of_addDef`).
* A datatype contains some of the finitely many literals `L` and not the others, and what it
  contains besides can be named by a fresh datatype. If every such case is inconsistent, so is the
  ontology (`exists_case`). In a case, what is left of the datatype can be forgotten
  (`weakForm`).

An input that no candidate satisfies and some case leaves open stays undecided.
-/

set_option autoImplicit false

namespace Sabrina.OWL2.Justification

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.SWRL
open Sabrina.OWL2.RealTransferFull (axDatatypes ceDatatypes drDatatypes axiomsLiterals axiomsEndpoints)

/-! ## 1. The cases -/

/-- The parts of a list. -/
def parts {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => parts l ++ (parts l).map (a :: ·)

/-- The literals `S` of `L`, and outside `L` the values of `rest`. -/
def caseRange (L S : List Literal) (rest : DataRange) : DataRange :=
  let rest := if L.isEmpty then rest else .intersection rest (.complement (.oneOf L))
  if S.isEmpty then rest else .union (.oneOf S) rest

def addDef (o : Ontology) (t : IRI) (d : DataRange) : Ontology := o ++ [.datatypeDefinition t d]

/-- Whether neither the axioms nor the rules mention `t'`: replacing it by `t` changes nothing. -/
def freshFor (t' t : IRI) (o : Ontology) (rules : List SWRLRule) : Bool :=
  let defs : DatatypeDefs := [(t', .datatype t)]
  t' != t && t' != literalDatatype && !supportedDatatype t' &&
    o.all (fun
      | .datatypeDefinition d b => d != t' && unfoldDataRange defs b == some b
      | ax => unfoldAxiom defs ax == some (some ax)) &&
    rules.all fun r => unfoldRule defs r == some r

section Spec

variable {N : List IRI} {rules : List SWRLRule}

abbrev SatR (N : List IRI) (rules : List SWRLRule) (o : Ontology) : Prop :=
  SatisfiableWithRules realDatatypeMap realBuiltinSem N o rules

end Spec

/-! ## 2. The search -/

def atomDatatypes : SWRLAtom → List IRI
  | .classAtom c _ => ceDatatypes c
  | .dataRangeAtom d _ => drDatatypes d
  | _ => []

/-- The datatypes that `o` and `rules` use and neither OWL nor `o` defines. -/
def undefinedDatatypes (o : Ontology) (rules : List SWRLRule) : List IRI :=
  let defined := o.filterMap fun | .datatypeDefinition d _ => some d | _ => none
  (o.flatMap axDatatypes ++ rules.flatMap fun r => (r.body ++ r.head).flatMap atomDatatypes)
    |>.eraseDups.filter fun t =>
      t != literalDatatype && !supportedDatatype t && !defined.contains t

/-- Every value, no value. -/
def allValues : DataRange := .datatype literalDatatype

/-- An empty enumeration: on `¬rdfs:Literal`, which says the same, the engines branch at every
    individual. -/
def noValues : DataRange := .oneOf []

/-! ### Forgetting undefined datatypes

`weakForm` puts every value for a positive use of an undefined datatype and no value for a negative
one. The result has no undefined datatype and follows from the ontology, so if it is inconsistent the
ontology is too. After a split on the literals nothing else about the datatype is lost that matters
for them. -/

def weakRange (us : List IRI) (pos : Bool) : DataRange → DataRange
  | .datatype t => if us.contains t then (if pos then allValues else noValues) else .datatype t
  | .restriction t fs =>
    if us.contains t then (if pos then allValues else noValues) else .restriction t fs
  | .complement d => .complement (weakRange us (!pos) d)
  | .intersection a b => .intersection (weakRange us pos a) (weakRange us pos b)
  | .union a b => .union (weakRange us pos a) (weakRange us pos b)
  | .oneOf ls => .oneOf ls

def weakClass (us : List IRI) (pos : Bool) : ClassExpr → ClassExpr
  | .complement c => .complement (weakClass us (!pos) c)
  | .intersection a b => .intersection (weakClass us pos a) (weakClass us pos b)
  | .union a b => .union (weakClass us pos a) (weakClass us pos b)
  | .objectSome r c => .objectSome r (weakClass us pos c)
  | .objectAll r c => .objectAll r (weakClass us pos c)
  | .objectMin n r c => .objectMin n r (weakClass us pos c)
  | .objectMax n r c => .objectMax n r (weakClass us (!pos) c)
  | .objectExact n r c =>
    .intersection (.objectMin n r (weakClass us pos c)) (.objectMax n r (weakClass us (!pos) c))
  | .dataSome p d => .dataSome p (weakRange us pos d)
  | .dataAll p d => .dataAll p (weakRange us pos d)
  | .dataMin n p d => .dataMin n p (weakRange us pos d)
  | .dataMax n p d => .dataMax n p (weakRange us (!pos) d)
  | .dataExact n p d =>
    .intersection (.dataMin n p (weakRange us pos d)) (.dataMax n p (weakRange us (!pos) d))
  | c => c

/-- Axioms that follow from `ax` and use none of the datatypes `us`. -/
def weakAxiom (us : List IRI) (ax : Axiom) : List Axiom :=
  if !(axDatatypes ax).any us.contains then [ax] else
  match ax with
  | .subClassOf a b => [.subClassOf (weakClass us false a) (weakClass us true b)]
  | .equivalentClasses cs => cs.flatMap fun a =>
      cs.map fun b => .subClassOf (weakClass us false a) (weakClass us true b)
  | .disjointClasses cs => [.disjointClasses (cs.map (weakClass us false))]
  | .disjointUnion h cs => .disjointClasses (cs.map (weakClass us false)) ::
      cs.map fun c => .subClassOf (weakClass us false c) (.named h)
  | .objectPropertyDomain r c => [.objectPropertyDomain r (weakClass us true c)]
  | .objectPropertyRange r c => [.objectPropertyRange r (weakClass us true c)]
  | .dataPropertyDomain p c => [.dataPropertyDomain p (weakClass us true c)]
  | .dataPropertyRange p d => [.dataPropertyRange p (weakRange us true d)]
  | .hasKey c rs ds => [.hasKey (weakClass us false c) rs ds]
  | .classAssertion c a => [.classAssertion (weakClass us true c) a]
  | _ => []

/-- A range that halves the intervals between the numbers `qs`, the numbers beyond them, and the
    strings longer than `n`. -/
def halving (qs : List Rat) (n : Nat) : DataRange :=
  let qs := qs.eraseDups.mergeSort (fun a b => decide (a ≤ b))
  let facet (name : String) (q : Rat) : List Facet :=
    ((valueToLiteral? (.number q)).map fun l => ⟨xsd name, l⟩).toList
  let gaps := (qs.zip (qs.drop 1)).map fun (a, b) =>
    DataRange.restriction owlRational (facet "minInclusive" ((a + b) / 2) ++ facet "maxExclusive" b)
  let top := .restriction owlRational (facet "minInclusive" (qs.getLastD 0 + 1000))
  let bottom := .restriction owlRational (facet "maxInclusive" (qs.headD 0 - 1000))
  let long := .restriction (xsd "string") [⟨xsd "minLength", ⟨toString (n + 8), xsd "integer"⟩⟩]
  gaps.foldl .union (.union (.union top bottom) long)

/-- Definitions to try for a datatype. -/
def candidateRanges (L : List Literal) (half : DataRange) : List DataRange :=
  [noValues, allValues, half] ++ (parts L).flatMap fun S =>
    [caseRange L S noValues, caseRange L S allValues, caseRange L S half]

def freshName (t : IRI) : IRI := s!"urn:sabrina:rest-of:{t}"

/-- A data property range as the class axiom that says the same. The tableau expands the class axiom,
    and so meets a datatype and its complement at one value. Only for ranges with a datatype of
    `us`. -/
def rangeAsClass (us : List IRI) : Axiom → Axiom
  | .dataPropertyRange p d =>
    if (drDatatypes d).any us.contains then .subClassOf (.named thing) (.dataAll p d)
    else .dataPropertyRange p d
  | ax => ax

/-- A functional property with a value in a datatype has all its values there: `∃p.t ⊑ ∀p.t` for the
    functional properties of `o` and the datatypes it leaves undefined. -/
def functionalAxioms (o : Ontology) : Ontology :=
  let ts := undefinedDatatypes o []
  o.flatMap fun
    | .functionalDataProperty p =>
      ts.map fun t => .subClassOf (.dataSome p (.datatype t)) (.dataAll p (.datatype t))
    | _ => []

/-- `o` in the form in which the tableau, and not the data solver, meets its undefined datatypes. -/
def tableauForm (o : Ontology) : Ontology :=
  let defined := o.filterMap fun
    | .datatypeDefinition t _ => some t
    | _ => none
  o.map (rangeAsClass (undefinedDatatypes o [] ++ defined)) ++ functionalAxioms o

/-- `o` with its definitions unfolded and its undefined datatypes forgotten; `none` when the rules
    use a defined or undefined datatype. -/
def weakForm (rules : List SWRLRule) (o : Ontology) : Option Ontology :=
  (unfoldRuled o rules).bind fun (o', rules') =>
    if rules' == rules then some (o'.flatMap (weakAxiom (undefinedDatatypes o' []))) else none

/-- Is the `weakForm` inconsistent? -/
def weakRefutes (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) : Bool :=
  match weakForm rules o with
  | some w => solve w == some false
  | none => false

/-- `solve`, and where it is undecided `solve` on the `weakForm`. -/
def solveWeak (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) :
    Option Bool :=
  match solve o with
  | some b => some b
  | none => if weakRefutes solve rules o then some false else none

/-- `solveWeak`, and where it is undecided `solve` on the `tableauForm`, which is slow on a large
    ontology. -/
def solveForms (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) :
    Option Bool :=
  match solveWeak solve rules o with
  | some b => some b
  | none => solve (tableauForm o)

/-- Decide `o` where the datatypes `ts` have no definition. -/
def solveFree (solve : Ontology → Option Bool) (rules : List SWRLRule) (L : List Literal)
    (half : DataRange) : List IRI → Ontology → Option Bool
  | [], o => solve o
  | t :: ts, o =>
    if (candidateRanges L half).any fun d =>
        solveFree solve rules L half ts (addDef o t d) == some true then some true
    else if freshFor (freshName t) t o rules && (parts L).all fun S =>
        solveFree solve rules L half ts
          (addDef o t (caseRange L S (.datatype (freshName t)))) == some false then some false
    else none

/-- The same definition for every datatype of `ts`. -/
def addDefs (o : Ontology) (ts : List IRI) (d : IRI → DataRange) : Ontology :=
  ts.foldl (fun o t => addDef o t (d t)) o

/-- Pairwise-disjoint infinite rational intervals above `base`, one per datatype in `ts`. -/
def disjointSlices (ts : List IRI) (base : Rat) (u : IRI) : DataRange :=
  let idx := ((ts.zipIdx.find? fun (t, _) => t == u).map Prod.snd).getD 0
  let lo : Rat := base + (2 * idx : Nat)
  let hi : Rat := lo + 1
  let facet (name : String) (q : Rat) : List Facet :=
    ((valueToLiteral? (.number q)).map fun l => ⟨xsd name, l⟩).toList
  .restriction owlRational (facet "minInclusive" lo ++ facet "maxExclusive" hi)

/-- Definitions for all of `ts` at once: the same for each, pairwise-disjoint infinite slices,
    then one datatype apart from the rest. Their number is linear in `ts`. -/
def simpleDefinitions (ts : List IRI) (half : DataRange) (base : Rat := 1000) :
    List (IRI → DataRange) :=
  [fun _ => noValues, fun _ => allValues, fun _ => half] ++
    (if ts.length ≤ 1 then [] else disjointSlices ts base :: ts.flatMap fun t =>
      [fun u => if u == t then allValues else noValues,
       fun u => if u == t then noValues else allValues])

/-- The literals of `o`, with both Boolean values where it uses `xsd:boolean`. -/
def literalsOf (o : Ontology) : List Literal :=
  let booleans : List Literal := if (o.flatMap axDatatypes).contains (xsd "boolean") then
    [⟨"true", xsd "boolean"⟩, ⟨"false", xsd "boolean"⟩] else []
  (axiomsLiterals o ++ booleans).eraseDups

/-- The literals to split on: `L` where that gives few cases for the datatypes `ts`, else none. -/
def splitOn (L : List Literal) (ts : List IRI) : List Literal :=
  if L.length ≤ 10 && (4 * 2 ^ L.length) ^ ts.length ≤ 4096 then L else []

/-- `solve`, also for datatypes without a definition. The steps go from cheap to expensive: the
    `weakForm`, the `simpleDefinitions`, `o` as it is, every combination of definitions with cases on
    the literals of `o` where there are few, and the same with the `tableauForm`. `solve` can work
    long on `o` as it is before it gives up. -/
def freeSolve (solve : Ontology → Option Bool) (rules : List SWRLRule) (o : Ontology) :
    Option Bool :=
  let ts := undefinedDatatypes o rules
  if ts.isEmpty then solve o
  else if weakRefutes solve rules o then some false
  else
    let L := literalsOf o
    let numbers := axiomsEndpoints o ++ L.filterMap fun l => match decodeLiteral l with
      | some (.number q) => some q
      | _ => none
    let qs := numbers.eraseDups.take 16
    let half := halving qs (L.foldl (fun n l => max n l.lexical.length) 0)
    let base : Rat := qs.foldl (fun m q => if m ≤ q then q else m) 0 + 1000
    if (simpleDefinitions ts half base).any fun d => solve (addDefs o ts d) == some true then
      some true
    else match solve o with
      | some b => some b
      | none =>
        if rules.isEmpty then
          match FreeDataDecision.decideWithFreeDatatypes? o with
          | some b => some b
          | none => freeCases solve rules (splitOn L ts) half ts o
        else freeCases solve rules (splitOn L ts) half ts o
where
  /-- The expensive steps of `freeSolve`. -/
  freeCases (solve : Ontology → Option Bool) (rules : List SWRLRule) (L : List Literal)
      (half : DataRange) (ts : List IRI) (o : Ontology) : Option Bool :=
    if ts.length ≤ 6 then
      match solveFree (solveWeak solve rules) rules L half ts o with
      | some b => some b
      | none => match solve (tableauForm o) with
        | some b => some b
        | none => solveFree (solveForms solve rules) rules L half ts o
    else solve (tableauForm o)

end Sabrina.OWL2.Justification
