import Sabrina.Services.Rules.SWRLReduction.DataTheory
import Sabrina.Semantics.Rules.DataRelabel

/-!
# Case search with names for data values

`openSearch` states a violated rule instance with the values its model happens to use, so it can
not finish when a rule computes with a value that is only bounded (`size = age + 1` for some
`age ≥ 18`), or compares two such values. Here a value that is only known to exist gets a name, a
data variable, and a case is a list of `Fact`s about literals and variables.

One step on a case (`symStep`):

1. simplify: replace a variable that is known, split a compound range, use up a closed list of
   property values;
2. refute the facts on data values (`theory`), or pick values for the variables;
3. state the facts about individuals with these values and look for a model:
   * no model: the values are to blame only through the data ranges they are in and the terms they
     equal, because two values that agree on these can be swapped (`exists_swapped`). So the cases
     are those that differ in one of them (`flipCases`);
   * a model that satisfies the rules answers `sat`;
   * a violated instance is stated over the variables and split (`runJobs`). A value of the model
     that has no name yet gets one, or the property has no values but the named ones.

`symSearch_unsat` and `symSearch_sat` prove both answers.
-/

namespace Sabrina.OWL2.SWRL

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.SROIQD.Termination

variable {i : Interpretation datatypeMap} {θ : IRI → i.Data}

/-! ## 1. Replacing terms -/

def mapArgs (f : DArg → DArg) : SWRLAtom → SWRLAtom
  | .dataRangeAtom a t => .dataRangeAtom a (f t)
  | .dataPropertyAtom p x t => .dataPropertyAtom p x (f t)
  | .builtinAtom b ts => .builtinAtom b (ts.map f)
  | a => a

def Fact.map (f : DArg → DArg) : Fact → Fact
  | .pos a => .pos (mapArgs f a)
  | .neg a => .neg (mapArgs f a)
  | .only p x rs ts => .only p x rs (ts.map f)
  | .undef b ts => .undef b (ts.map f)
  | .num t b => .num (f t) b

/-! ## 2. Simplification -/

def eqAtom (x y : DArg) : SWRLAtom := .builtinAtom (swrlb "equal") [x, y]

/-- A variable whose value a fact gives. -/
def solvedVar : Fact → Option (IRI × DArg)
  | .pos (.builtinAtom b args) =>
    if b = swrlb "equal" then
      match args with
      | [.var v, t] => if t = .var v then none else some (v, t)
      | [t, .var v] => some (v, t)
      | _ => none
    else match args with
      | .var v :: ins =>
        if isPredicateBuiltin b then none else
        ((ins.mapM litVal).bind fun vs => (evalBuiltinOutput? b vs).bind
          DataModelCheck.valueToLiteralChecked?).map fun l => (v, .lit l)
      | _ => none
  | .pos (.dataRangeAtom (.oneOf [l]) (.var v)) => some (v, .lit l)
  | _ => none

def substArg (v : IRI) (t : DArg) : DArg → DArg
  | .var w => if w = v then t else .var w
  | a => a

/-- The cases a fact on a compound data range, or on a listed property value, splits into. -/
def factCases (fs : List Fact) : Fact → Option (List (List Fact))
  | .pos (.dataRangeAtom (.complement r) t) => some [[.neg (.dataRangeAtom r t)]]
  | .pos (.dataRangeAtom (.intersection a b) t) =>
    some [[.pos (.dataRangeAtom a t), .pos (.dataRangeAtom b t)]]
  | .pos (.dataRangeAtom (.union a b) t) =>
    some [[.pos (.dataRangeAtom a t)], [.pos (.dataRangeAtom b t)]]
  | .neg (.dataRangeAtom (.complement r) t) => some [[.pos (.dataRangeAtom r t)]]
  | .neg (.dataRangeAtom (.intersection a b) t) =>
    some [[.neg (.dataRangeAtom a t)], [.neg (.dataRangeAtom b t)]]
  | .neg (.dataRangeAtom (.union a b) t) =>
    some [[.neg (.dataRangeAtom a t), .neg (.dataRangeAtom b t)]]
  | .pos (.dataPropertyAtom p (.ind x) t) =>
    fs.findSome? fun
      | .only q y rs ts => if q = p ∧ y = x ∧ t ∉ ts ∧
            rs.all (fun r => fs.contains (.pos (.dataRangeAtom r t))) ∧ ¬ ts.any (fun s =>
              fs.contains (.pos (eqAtom t s)) || (litVal t).isSome && litVal t == litVal s) then
          some (ts.map fun s => [.pos (.dataPropertyAtom p (.ind x) t), .pos (eqAtom t s)]) else none
      | _ => none
  | _ => none

/-! ## 3. Stating facts with chosen values -/

/-- Read the variables as literals. -/
def conc (μ : List (IRI × Literal)) : DArg → DArg
  | .var v => match μ.lookup v with
    | some l => .lit l
    | none => .var v
  | t => t

def litOf (μ : List (IRI × Literal)) (t : DArg) : Option Literal :=
  match conc μ t with
  | .lit l => some l
  | .var _ => none

/-- The values out of one of the ranges, or among the literals. -/
def exceptRange (ls : List Literal) : List DataRange → DataRange
  | [] => if ls.isEmpty then .complement (.datatype literalDatatype) else .oneOf ls
  | r :: rs => .union (.complement r) (exceptRange ls rs)

/-- `p` has no values on `x` in all the ranges `rs` but the literals `ls`. -/
def onlyAxiom (p : IRI) (x : Individual) (rs : List DataRange) (ls : List Literal) : Axiom :=
  .classAssertion (.dataAll p (exceptRange ls rs)) x

/-- A fact about individuals as an axiom, with the values `μ`. -/
def factAxiom (μ : List (IRI × Literal)) : Fact → Option Axiom
  | .pos a => atomFact (mapArgs (conc μ) a)
  | .neg a => atomDenial (mapArgs (conc μ) a)
  | .only p x rs ts => (ts.mapM (litOf μ)).map (onlyAxiom p x rs)
  | _ => none

/-- `θ` reads the variables of `μ` as their literals. -/
def Reads (i : Interpretation datatypeMap) (θ : IRI → i.Data) (μ : List (IRI × Literal)) : Prop :=
  ∀ v l, μ.lookup v = some l → θ v = i.literalValue l

/-! ## 4. Swapping values -/

/-- Facts about individuals: what the model finder sees. -/
def Fact.isOwl : Fact → Bool
  | .pos (.dataRangeAtom ..) | .neg (.dataRangeAtom ..) => false
  | .pos (.builtinAtom ..) | .neg (.builtinAtom ..) => false
  | .undef .. | .num .. => false
  | _ => true

/-- The data ranges a fact about individuals tests values against, its own terms aside. -/
def Fact.ranges : Fact → List DataRange
  | .pos (.classAtom c _) | .neg (.classAtom c _) => c.dataAtoms
  | .only _ _ rs _ => rs
  | _ => []

/-- For each variable of `V`, its value and its literal in `m` are in the same ranges of `A` and
    equal the same terms of `T`. -/
structure SameType (i : Interpretation datatypeMap) (θ : IRI → i.Data) (A : List DataRange)
    (T : List DArg) (V : List IRI) (m : IRI → Literal) : Prop where
  rng : ∀ v ∈ V, ∀ t ∈ A, dataHolds i (θ v) t ↔ dataHolds i (i.literalValue (m v)) t
  eqs : ∀ v ∈ V, ∀ s ∈ T,
    (θ v = evalDArg i θ s ↔ i.literalValue (m v) = evalDArg i (fun w => i.literalValue (m w)) s)

/-- `i` with `θ` satisfies `o` and `F`, has the types of `m`, and reads `done` as `m` does. -/
structure SwapState (o : Ontology) (F : List Fact) (A : List DataRange) (T : List DArg)
    (V : List IRI) (m : IRI → Literal) (done : List IRI) (i : Interpretation datatypeMap)
    (θ : IRI → i.Data) : Prop where
  ont : satisfies i o
  facts : ∀ f ∈ F, f.Holds i θ
  type : SameType i θ A T V m
  done : ∀ w ∈ done, θ w = i.literalValue (m w)

/-- What the lists of a swap have to cover. -/
structure Covers (o : Ontology) (F : List Fact) (A : List DataRange) (T : List DArg)
    (V : List IRI) : Prop where
  ont : ∀ t ∈ o.dataAtoms, t ∈ A
  owl : ∀ f ∈ F, f.isOwl = true
  ranges : ∀ f ∈ F, ∀ t ∈ f.ranges, t ∈ A
  args : ∀ f ∈ F, ∀ t ∈ f.args, t ∈ T
  vars : ∀ v ∈ V, .var v ∈ T
  back : ∀ v, .var v ∈ T → v ∈ V

/-! ## 5. The cases of a refutation -/

/-- The values of terms and literals under `μ`. -/
def valOfTerm (μ : List (IRI × Literal)) (t : DArg) : Option Value := (litOf μ t).bind decodeLiteral

/-- An equality, with its sides in a fixed order. -/
def eqSorted (v : IRI) (s : DArg) : SWRLAtom :=
  match s with
  | .var w => if w < v then eqAtom (.var w) (.var v) else eqAtom (.var v) (.var w)
  | s => eqAtom (.var v) s

/-- What makes up the type of the variables `V` under `μ`: their ranges and equalities, each with
    its truth value. -/
def typeFacts (μ : List (IRI × Literal)) (A : List DataRange) (T : List DArg) (V : List IRI) :
    List (SWRLAtom × Bool) :=
  let atoms := (A.flatMap atomsOfDataRange).eraseDups
  (V.flatMap fun v => atoms.map fun a =>
      (SWRLAtom.dataRangeAtom a (.var v),
        ((valOfTerm μ (.var v)).map (evalDataRange a)).getD false)) ++
    V.flatMap fun v => (T.filter (· != .var v)).map fun s =>
      (eqSorted v s, valOfTerm μ (.var v) == valOfTerm μ s)

/-- The lists `typeFacts` is exact on. -/
def typeOk (μ : List (IRI × Literal)) (A : List DataRange) (T : List DArg) (V : List IRI) : Bool :=
  A.all DataRange.isSROIQD && T.all (fun s => (valOfTerm μ s).isSome) &&
    V.all fun v => (valOfTerm μ (.var v)).isSome

/-- The literal of a variable under `μ`. -/
def litFor (μ : List (IRI × Literal)) (v : IRI) : Literal := (μ.lookup v).getD ⟨"", ""⟩

/-- The atom with truth value `b`. -/
def signed (b : Bool) (a : SWRLAtom) : Fact := if b then .pos a else .neg a

/-- The cases in which one of the type facts `ts` is different, and those before it are not. -/
def flipCases : List Fact → List (SWRLAtom × Bool) → List (List Fact)
  | _, [] => []
  | fs, (a, b) :: ts =>
    let same := signed b a
    let flip := signed (!b) a
    if fs.contains same || groundFalse flip then flipCases fs ts
    else (flip :: fs) :: flipCases (same :: fs) ts

/-- Whether the model finder refutes `o` with the facts `F` read by `μ`. -/
def refutes (o : Ontology) (μ : List (IRI × Literal)) (F : List Fact) : Bool :=
  match modelProbe (F.filterMap (factAxiom μ) ++ o) with
  | .refuted => true
  | _ => false

/-- Leave out the facts on each of the variables in turn when `o` is refuted without them. -/
def dropVars (o : Ontology) (μ : List (IRI × Literal)) : List IRI → List Fact → List Fact
  | [], F => F
  | v :: vs, F =>
    let F' := F.filter fun f => !f.vars.contains v
    dropVars o μ vs (if refutes o μ F' then F' else F)

/-- The cases of the facts `fs`, whose facts about individuals the model finder refuted with the
    values `μ`. `OA`: the data atoms of `o`. -/
def refuteCases (o : Ontology) (OA : List DataRange) (μ : List (IRI × Literal)) (fs : List Fact) :
    Option (List (List Fact)) :=
  let F := fs.filter Fact.isOwl
  let core := dropVars o μ (factVars F) F
  let V := factVars core
  let T := (core.flatMap Fact.args).eraseDups
  let A := (OA ++ core.flatMap Fact.ranges).eraseDups
  if V.isEmpty then some [] else
  if typeOk μ A T V then some (flipCases fs (typeFacts μ A T V).eraseDups) else none

/-! ## 6. Violated instances -/

/-- A case: its facts, a likely value for each variable, and a counter for variable names. -/
structure SymState where
  facts : List Fact := []
  hints : List (IRI × Value) := []
  next : Nat := 0

inductive Job where
  /-- An instance of a rule over the terms `envD`. -/
  | inst (r : SWRLRule) (envI : List (IRI × IRI)) (envD : List (IRI × DArg))
  /-- Another value of `p` on `x` in the ranges `rs`, or none but `ts`. -/
  | value (p : IRI) (x : Individual) (rs : List DataRange) (ts : List DArg) (hint : Value)
  /-- The output of a built-in, or none. -/
  | output (b : IRI) (args : List DArg) (hint : Value)
  deriving DecidableEq

/-- Read the data variables of a rule as terms. -/
def readArg (envD : List (IRI × DArg)) : DArg → DArg
  | .var v => (envD.lookup v).getD (.var v)
  | t => t

/-- Split on the body `bs`: the cases that deny an atom, and the facts with every atom added. -/
def symBody (fs : List Fact) : List SWRLAtom → List (List Fact) × List Fact
  | [] => ([], fs)
  | b :: bs =>
    if fs.contains (.pos b) || groundFalse (.neg b) then symBody fs bs
    else
      let (cs, full) := symBody (.pos b :: fs) bs
      ((.neg b :: fs) :: cs, full)

/-- Carry out one job: the cases to the side, and the main one. `none`: not a job for these rules
    and individuals, or the new name is taken. -/
def runJob (N : List IRI) (rules : List SWRLRule) (st : SymState) :
    Job → Option (List SymState × SymState)
  | .inst r envI envD =>
    if rules.contains r && r.iVars.all (fun v => ((envI.lookup v).map N.contains).getD false) then
      let gr := groundInstance r envI
      let read := mapArgs (readArg envD)
      let (cs, full) := symBody st.facts (gr.body.map read)
      let heads := (gr.head.map fun a => Fact.pos (read a)).filter fun f => !full.contains f
      some (cs.map fun c => { st with facts := c }, { st with facts := heads ++ full })
    else none
  | .value p x rs ts hint =>
    let v := s!"?{st.next}"
    let new := Fact.pos (.dataPropertyAtom p (.ind x) (.var v)) ::
      (rs.map (fun r => Fact.pos (.dataRangeAtom r (.var v))) ++
        ts.map fun t => Fact.neg (eqAtom (.var v) t))
    if (factVars st.facts).contains v || (ts.flatMap DArg.vars).contains v then none else
    some ([{ st with facts := .only p x rs ts :: st.facts }],
      { facts := new ++ st.facts, hints := (v, hint) :: st.hints, next := st.next + 1 })
  | .output b args hint =>
    let v := s!"?{st.next}"
    if (factVars st.facts).contains v || (args.flatMap DArg.vars).contains v then none else
    some ([{ st with facts := .undef b args :: st.facts }],
      { facts := .pos (.builtinAtom b (.var v :: args)) :: st.facts, hints := (v, hint) :: st.hints,
        next := st.next + 1 })

/-- Some values make the facts of `st` true in `i`. -/
def SymState.Sat (i : Interpretation datatypeMap) (st : SymState) : Prop :=
  ∃ θ : IRI → i.Data, ∀ f ∈ st.facts, f.Holds i θ

open Classical in
/-- `θ` with `v` read as `y`. -/
noncomputable def setVar (θ : IRI → i.Data) (v : IRI) (y : i.Data) : IRI → i.Data :=
  fun w => if w = v then y else θ w

/-- Carry out the jobs one after the other on the main case. -/
def runJobs (N : List IRI) (rules : List SWRLRule) :
    SymState → List Job → Option (List SymState × SymState)
  | st, [] => some ([], st)
  | st, job :: jobs =>
    match runJob N rules st job with
    | none => none
    | some (cs, main) => (runJobs N rules main jobs).map fun (cs', main') => (cs ++ cs', main')

/-! ### Finding the jobs (not trusted) -/

/-- Name the values `envV` of the data variables of a ground rule body: the terms, or the job that
    names one more value. `vals`: the values of the variables of the case; `lits`: the literals of
    the ontology's assertions; `atoms`: its data ranges; `entailed`: whether the ontology gives the
    individual this value of the property. -/
def nameValues (fs : List Fact) (vals : List (IRI × Value)) (lits : List (Value × Literal))
    (atoms : List DataRange) (entailed : IRI → Individual → DArg → Bool) (body : List SWRLAtom) (envV : List (IRI × Value)) : Except Job (List (IRI × DArg)) := do
  let valOf := DataModelCheck.resolveDArg vals
  let mut env : List (IRI × DArg) := []
  for _ in envV do
    for a in body do
      match a with
      | .dataPropertyAtom p (.ind x) (.var w) =>
        if (env.lookup w).isNone then
          if let some u := envV.lookup w then
            let known := fs.filterMap fun
              | .pos (.dataPropertyAtom q (.ind y) t) => if q = p ∧ y = x then some t else none
              | _ => none
            match known.find? fun t => valOf t == some u with
            | some t => env := (w, t) :: env
            | none =>
              let same := (vals.filter (·.2 == u)).map (DArg.var ·.1) ++
                (lits.filter (·.1 == u)).map (DArg.lit ·.2)
              match same.find? (entailed p x) with
              | some t => env := (w, t) :: env
              | none =>
                let rs := atoms.filter fun a => evalDataRange a u && match a with
                  | .oneOf ls => ls.length > 1
                  | .datatype t => t != literalDatatype
                  | _ => true
                throw (.value p x rs known.eraseDups u)
      | _ => pure ()
    for a in body do
      match a with
      | .builtinAtom b (.var w :: args) =>
        if (env.lookup w).isNone then
          let args' := args.map (readArg env)
          let closed := args.all fun | .var v => (env.lookup v).isSome | .lit _ => true
          if closed then
            if b == swrlb "equal" then
              if let [t] := args' then env := (w, t) :: env
            else if isFunctionalBuiltin b then
              if let some u := envV.lookup w then
                let known := fs.findSome? fun
                  | .pos (.builtinAtom c (t :: ts)) => if c = b ∧ ts = args' then some t else none
                  | _ => none
                let ground := (args'.mapM litVal).bind fun vs => (evalBuiltinOutput? b vs).bind
                  DataModelCheck.valueToLiteralChecked?
                match known, ground with
                | some t, _ => env := (w, t) :: env
                | none, some l => env := (w, .lit l) :: env
                | none, none => throw (.output b args' u)
      | _ => pure ()
  return env

/-- At most this many jobs in one step. -/
def jobCap : Nat := 64

/-- The jobs for the instances the model `m` violates: first those that name values. -/
def findJobs (m : SROIQDModel) (N : List IRI) (rules : List SWRLRule) (fs : List Fact)
    (vals : List (IRI × Value)) (lits : List (Value × Literal)) (atoms : List DataRange)
    (subs : List (IRI × IRI)) (entailed : IRI → Individual → DArg → Bool) : List Job := Id.run do
  let mut names : List Job := []
  let mut insts : List Job := []
  for r in rules do
    for envI in filteredVarAssignments m N r.body r.iVars do
      if names.length + insts.length < jobCap then
        let gr := groundInstance r envI
        for envV in (DataModelCheck.enumDataEnvs m gr.body gr.dVars).getD [] do
          if names.length + insts.length < jobCap then
            if DataModelCheck.checkDataRule m (evalGroundAtomInModel m) gr envV == .violated then
              match nameValues fs vals lits atoms entailed gr.body envV with
              | .ok envD =>
                let job := Job.inst r envI envD
                if !insts.contains job then insts := job :: insts
              | .error job =>
                let job := match job with
                  | .value p x rs _ u =>
                    -- the property that asks for the value is the lowest one the model gives it
                    let q := subs.foldl (fun q _ => ((subs.find? fun s =>
                      s.2 == q && s.1 != q && m.hasDataEdge s.1 (m.indVal x) u).map (·.1)).getD q) p
                    let known := fs.filterMap fun
                      | .pos (.dataPropertyAtom r (.ind y) t) => if r = q ∧ y = x then some t else none
                      | _ => none
                    .value q x rs known.eraseDups u
                  | j => j
                let same := fun j => match job, j with
                  | .value p x _ _ _, .value q y _ _ _ => p == q && x == y
                  | .output b ts _, .output c us _ => b == c && ts == us
                  | _, _ => false
                if !names.any same then names := job :: names
  return names.reverse ++ insts.reverse

/-! ## 7. The search -/

/-- What the search keeps about the ontology. -/
structure SymEnv where
  o : Ontology
  N : List IRI
  rules : List SWRLRule
  maxBatch : Nat
  atoms : List DataRange
  ranges : List DataRange
  lits : List (Value × Literal)
  subs : List (IRI × IRI)
  pool : List Value

/-- What the proofs need of it. -/
def SymEnv.Ok (E : SymEnv) : Prop := ∀ t ∈ E.o.dataAtoms, t ∈ E.atoms

def SymEnv.of (o : Ontology) (N : List IRI) (rules : List SWRLRule) (maxBatch : Nat) : SymEnv where
  o := o
  N := N
  rules := rules
  maxBatch := maxBatch
  atoms := o.dataAtoms.eraseDups
  ranges := ((o.dataAtoms.eraseDups.filter DataRange.isSROIQD).flatMap atomsOfDataRange).eraseDups
  lits := (o.filterMap fun
    | .dataAssertion _ _ l => (decodeLiteral l).map fun v => (v, l)
    | _ => none).eraseDups
  subs := (o.filterMap fun
    | .subDataProperty r s => some (r, s)
    | _ => none).eraseDups
  pool := (((collectKnownLiterals o rules).filterMap decodeLiteral).eraseDups).take 64

inductive SymResult where
  | sat (case : List Axiom) (m : SROIQDModel)
  | cases (cs : List SymState)
  | unknown

/-- A variable compared or computed with, of which it is open whether it is a number. -/
def openKind (fs : List Fact) : Option IRI :=
  let nums := numsOf fs
  let settled := fun v => nums.contains v || (posRanges fs v).any (fun | .datatype t => nonNumeric.contains t | _ => false) ||
    fs.contains (.num (.var v) false)
  fs.findSome? fun f => match f with
    | .pos (.builtinAtom b args) | .neg (.builtinAtom b args) | .undef b args =>
      if orderBuiltins.contains b || arithBuiltins.contains b then
        (args.flatMap DArg.vars).find? fun v => !settled v else none
    | _ => none

def Fact.denial : Fact → Fact
  | .pos a => .neg a
  | .neg a => .pos a
  | f => f

/-- Take one case one step further. -/
def symStep (E : SymEnv) (st : SymState) : SymResult :=
  let fs := st.facts
  match fs.findSome? solvedVar with
  | some (v, t) =>
    .cases [{ st with facts := ((fs.map (Fact.map (substArg v t))).filter
      fun f => !groundFalse f.denial).eraseDups }]
  | none =>
  match fs.findSome? fun f => (factCases (fs.filter fun g => !(g == f)) f).map fun css => (f, css) with
  | some (f, css) =>
    .cases (css.map fun c => { st with facts := (c ++ fs.filter fun g => !(g == f)).eraseDups })
  | none =>
  let vs := factVars fs
  match solveVals fs vs st.hints E.pool with
  | (.refuted, _) => .cases []
  | (res, sol) =>
  match (if sol.isNone then openKind fs else none) with
  | some v => .cases [{ st with facts := .num (.var v) true :: fs },
      { st with facts := .num (.var v) false :: fs }]
  | none =>
  -- without fitting values the model finder may still refute the facts for any; the values of the
  -- linear constraints alone lie in the ranges the facts ask for
  let linear := match res with | .solved a => a | _ => []
  let env := sol.getD (vs.map fun v =>
    (v, ((linear.lookup v).map Value.number <|> st.hints.lookup v).getD (.number 0)))
  let μ := env.filterMap fun (v, x) => (DataModelCheck.valueToLiteralChecked? x).map fun l => (v, l)
  let F := fs.filter Fact.isOwl
  let axs := F.filterMap (factAxiom μ)
  match modelProbe (axs ++ E.o) with
  | .unknown => .unknown
  | .refuted => match refuteCases E.o E.atoms μ fs with
    -- a case with nothing new comes from values that do not fit the facts
    | some css => if css.any (·.all fs.contains) then .unknown
        else .cases (css.map fun c => { st with facts := c })
    | none => .unknown
  | .model m =>
    match findViolatedGroundRules m E.N E.rules E.maxBatch with
    | none => .unknown
    | some [] => .sat axs m
    | some _ =>
      if sol.isNone then .unknown else
      let entailed := fun p x t =>
        refutes E.o μ (.neg (.dataPropertyAtom p (.ind x) t) :: F)
      match findJobs m E.N E.rules fs env E.lits E.ranges E.subs entailed with
      | [] => .unknown
      | jobs => match runJobs E.N E.rules { st with hints := env } jobs with
        | none => .unknown
        | some (cs, main) => .cases (main :: cs)

/-- Put a case before those with as many names or more. -/
def insertCase (c : SymState) : List SymState → List SymState
  | [] => [c]
  | d :: ds => if d.next < c.next then d :: insertCase c ds else c :: d :: ds

/-- Work through the open cases, those with few names first, for at most `n` steps. `closed`: no
    case was given up. -/
def symSearch (E : SymEnv) : Nat → Bool → List SymState → OpenResult
  | _, closed, [] => if closed then .unsat else .unknown
  | 0, _, _ :: _ => .unknown
  | n + 1, closed, st :: q =>
    match symStep E st with
    | .sat c m => .sat c m
    | .cases cs => symSearch E n closed (cs.foldr insertCase q)
    | .unknown => symSearch E n false q

/-- Decide `o` with DL-safe `rules` by the case search over named values. -/
def symDecide (o : Ontology) (N : List IRI) (rules : List SWRLRule) (steps maxBatch : Nat) :
    OpenResult :=
  if !(o.realFree && rulesRealSafeBuiltins rules) then .unknown
  else symSearch (SymEnv.of o N rules maxBatch) steps true [{}]

end Sabrina.OWL2.SWRL
