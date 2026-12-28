import Sabrina.Calculi.Tableau.SROIQD.Termination.DataRangeExact
import Sabrina.Calculi.Tableau.SROIQD.CoreCompleteness
import Std.Data.HashSet.Lemmas
import Proofs.Calculi.Tableau.SROIQD.Model

/-!
Exact concrete-datatype constraint satisfaction solver (`DataCSP`) for `SROIQ(D)`.

Supports local and multi-root systems with:
- `dataSome`, `dataAll`, `dataValue` (positive and negative), `dataMin`, `dataMax`
- `subData` (`SubDataPropertyOf`), `disjointData` (`DisjointDataProperties`)
- `funcData` (`FunctionalDataProperty`), `dataRanges` (`DataPropertyRange`)
- `dataAssertions`, `negDataAssertions`
- `keyDisjoint` (disjoint data-property constraints across named roots for mixed `HasKey`)

Both soundness (`solveDataCSP_sound`) and completeness (`solveDataCSP_complete`)
are kernel-verified without fuel approximations.
-/

namespace Sabrina.OWL2.SROIQD.Termination

open Sabrina.OWL2.Datatypes

/-! ### 1. Compound `DataRange` evaluation over `Value` -/

def evalDataRange : DataRange → Value → Bool
  | .complement r, v => !evalDataRange r v
  | .intersection a b, v => evalDataRange a v && evalDataRange b v
  | .union a b, v => evalDataRange a v || evalDataRange b v
  | a, v => evalAtom a v

/-- Pre-compiled compound `DataRange`: resolves all datatype lookups, facet bounds, and literal
    decodings once per `DataCSP` instead of on every `(range, Value)` evaluation. -/
inductive CompiledDataRange where
  | atom (a : CompiledAtom)
  | complement (r : CompiledDataRange)
  | intersection (a b : CompiledDataRange)
  | union (a b : CompiledDataRange)

def compileDataRange : DataRange → CompiledDataRange
  | .complement r => .complement (compileDataRange r)
  | .intersection a b => .intersection (compileDataRange a) (compileDataRange b)
  | .union a b => .union (compileDataRange a) (compileDataRange b)
  | a => .atom (compileAtom a)

def evalCompiledDataRange : CompiledDataRange → Value → Bool
  | .atom a, v => evalCompiledAtom a v
  | .complement r, v => !evalCompiledDataRange r v
  | .intersection a b, v => evalCompiledDataRange a v && evalCompiledDataRange b v
  | .union a b, v => evalCompiledDataRange a v || evalCompiledDataRange b v

theorem evalCompiledDataRange_eq (d : DataRange) (v : Value) :
    evalCompiledDataRange (compileDataRange d) v = evalDataRange d v := by
  induction d with
  | complement r ih => simp only [compileDataRange, evalCompiledDataRange, evalDataRange, ih]
  | intersection a b iha ihb => simp only [compileDataRange, evalCompiledDataRange, evalDataRange, iha, ihb]
  | union a b iha ihb => simp only [compileDataRange, evalCompiledDataRange, evalDataRange, iha, ihb]
  | datatype _ | restriction _ _ | oneOf _ =>
    exact evalCompiledAtom_eq _ v

/-! ### 2. Reflexive-transitive `subData` closure (`subDataStar`) -/

def subDataStep (subData : List (IRI × IRI)) (cur : List IRI) : List IRI :=
  (cur ++ subData.filterMap fun (r, t) => if cur.contains r then some t else none).eraseDups

theorem mem_subDataStep_of_mem {subData : List (IRI × IRI)} {cur : List IRI} {x : IRI}
    (hx : x ∈ cur) : x ∈ subDataStep subData cur :=
  List.mem_eraseDups.mpr (List.mem_append_left _ hx)

def subDataUniverse (subData : List (IRI × IRI)) (dp : IRI) : List IRI :=
  (dp :: subData.map Prod.snd).eraseDups

def subDataLoop (subData : List (IRI × IRI)) : Nat → List IRI → List IRI
  | 0, cur => cur
  | n + 1, cur =>
    let next := subDataStep subData cur
    if next.all (cur.contains ·) then cur
    else subDataLoop subData n next

def subDataStar (subData : List (IRI × IRI)) (dp : IRI) : List IRI :=
  subDataLoop subData (subDataUniverse subData dp).length [dp]

/-- `subDataStar`: a property without super-properties needs no loop, and the others count the
    universe through a hash set. -/
private def subDataStarFast (subData : List (IRI × IRI)) (dp : IRI) : List IRI :=
  if subData.any (·.1 == dp) then
    subDataLoop subData (eraseDupsHash (dp :: subData.map Prod.snd)).length [dp]
  else [dp]

@[csimp] private theorem subDataStar_eq_fast : @subDataStar = @subDataStarFast := by
  funext subData dp
  rw [subDataStar, subDataUniverse, subDataStarFast, eraseDupsHash_eq]
  split
  · rfl
  · rename_i h
    have hnone : (subData.filterMap fun (r, t) => if [dp].contains r then some t else none) = [] := by
      refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
      have : e.1 ≠ dp := fun hd => h (List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hd⟩)
      simp [this]
    have hstep : subDataStep subData [dp] = [dp] := by
      rw [subDataStep, hnone]; simp [List.eraseDups_cons]
    rw [List.eraseDups_cons, List.length_cons, subDataLoop, hstep]
    simp

theorem mem_subDataLoop_of_mem (subData : List (IRI × IRI)) (n : Nat) (cur : List IRI)
    {x : IRI} (hx : x ∈ cur) : x ∈ subDataLoop subData n cur := by
  induction n generalizing cur with
  | zero => exact hx
  | succ n ih =>
    simp only [subDataLoop]
    split
    · exact hx
    · exact ih (subDataStep subData cur) (mem_subDataStep_of_mem hx)

theorem self_mem_subDataStar (subData : List (IRI × IRI)) (dp : IRI) :
    dp ∈ subDataStar subData dp :=
  mem_subDataLoop_of_mem subData _ [dp] (List.mem_singleton_self _)

/-! ### 3. Concrete Data CSP representation and solver -/

structure DataLower where
  subj : Nat
  dp : IRI
  range : DataRange
  count : Nat
  deriving DecidableEq, Repr

structure DataUpper where
  subj : Nat
  dp : IRI
  range : DataRange
  bound : Nat
  deriving DecidableEq, Repr

structure DataCSP where
  subData : List (IRI × IRI) := []
  disjointData : List (IRI × IRI) := []
  keyDisjoint : List (Nat × Nat × IRI) := []
  lowers : List DataLower := []
  uppers : List DataUpper := []
  deriving DecidableEq, Repr

def DataCSP.isSROIQD (csp : DataCSP) : Bool :=
  csp.lowers.all (fun l => l.range.isSROIQD) &&
  csp.uppers.all (fun u => u.range.isSROIQD)

structure DataCSP.Realizes (csp : DataCSP) (i : Interpretation datatypeMap)
    (env : Nat → i.Object) : Prop where
  subData : ∀ rs ∈ csp.subData, ∀ s y,
    i.dataProperties rs.1 (env s) y → i.dataProperties rs.2 (env s) y
  disjointData : ∀ rs ∈ csp.disjointData, ∀ s y,
    ¬ (i.dataProperties rs.1 (env s) y ∧ i.dataProperties rs.2 (env s) y)
  keyDisjoint : ∀ kd ∈ csp.keyDisjoint, ∀ y,
    ¬ (i.dataProperties kd.2.2 (env kd.1) y ∧ i.dataProperties kd.2.2 (env kd.2.1) y)
  lowers : ∀ l ∈ csp.lowers,
    AtLeast l.count (fun y => i.dataProperties l.dp (env l.subj) y ∧ dataHolds i y l.range)
  uppers : ∀ u ∈ csp.uppers,
    ¬ AtLeast (u.bound + 1) (fun y => i.dataProperties u.dp (env u.subj) y ∧ dataHolds i y u.range)

def DataCSP.totalDemand (csp : DataCSP) : Nat :=
  (csp.lowers.map DataLower.count).sum

def DataCSP.atoms (csp : DataCSP) : List DataRange :=
  ((csp.lowers.map DataLower.range ++ csp.uppers.map DataUpper.range).eraseDups.flatMap
    atomsOfDataRange).eraseDups

def DataCSP.pool (csp : DataCSP) : List Value :=
  (partitionSamples (csp.totalDemand + 1) csp.atoms).eraseDups

theorem DataCSP.pool_nodup (csp : DataCSP) : csp.pool.Nodup :=
  nodup_eraseDups_list _

abbrev DataEdge := IRI × Nat × Value

def hasDataEdge (edges : List DataEdge) (dp : IRI) (s : Nat) (v : Value) : Bool :=
  edges.contains (dp, s, v)

def qualPoolValues (pool : List Value) (edges : List DataEdge)
    (s : Nat) (dp : IRI) (d : DataRange) : List Value :=
  pool.filter fun v => hasDataEdge edges dp s v && evalDataRange d v

def checkDataAdmissible (pool : List Value) (subData : List (IRI × IRI))
    (disjointData : List (IRI × IRI)) (keyDisjoint : List (Nat × Nat × IRI))
    (uppers : List DataUpper) (edges : List DataEdge) : Bool :=
  (edges.all fun (_, _, v) => pool.contains v) &&
  (subData.all fun (r, t) =>
    edges.all fun (dp, s, v) => !(dp == r) || hasDataEdge edges t s v) &&
  (disjointData.all fun (r, t) =>
    edges.all fun (dp, s, v) => !(dp == r && hasDataEdge edges t s v)) &&
  (keyDisjoint.all fun (s₁, s₂, dp) =>
    edges.all fun (dp', s, v) => !(dp' == dp && s == s₁ && hasDataEdge edges dp s₂ v)) &&
  (uppers.all fun u =>
    decide ((qualPoolValues pool edges u.subj u.dp u.range).length ≤ u.bound))

private def hashRatCSP (q : Rat) : UInt64 :=
  mixHash (hash q.num) (hash q.den)

private def hashFloatValCSP : FloatVal → UInt64
  | .negInf => 1
  | .posInf => 2
  | .nan => 3
  | .negZero => 4
  | .posZero => 5
  | .finite q => mixHash 6 (hashRatCSP q)

local instance : Hashable Value where
  hash
    | .boolean b => mixHash 10 (hash b)
    | .number q => mixHash 11 (hashRatCSP q)
    | .float f => mixHash 12 (hashFloatValCSP f)
    | .double f => mixHash 13 (hashFloatValCSP f)
    | .plainLiteral s l => mixHash 14 (mixHash (hash s) (hash l))
    | .anyURI s => mixHash 15 (hash s)
    | .hexBinary bs => mixHash 16 (hash bs)
    | .base64Binary bs => mixHash 17 (hash bs)
    | .dateTime dt => mixHash 18 (mixHash (hashRatCSP dt.epochSeconds) (hash dt.timezoneOffset))
    | .xmlLiteral s => mixHash 19 (hash s)
    | .irrational q => mixHash 20 (hashRatCSP q)

private theorem eraseDupsCSPFast_go_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α]
    (as : List α) (seen : Std.HashSet α) (bs : List α)
    (hseen : ∀ x, seen.contains x = bs.any (· == x)) :
    eraseDupsHash.go as seen bs = List.eraseDupsBy.loop (· == ·) as bs := by
  induction as generalizing seen bs with
  | nil => simp [eraseDupsHash.go, List.eraseDupsBy.loop]
  | cons a rest ih =>
    simp only [eraseDupsHash.go, List.eraseDupsBy.loop]
    have hany : (bs.any fun b => a == b) = bs.any (· == a) := by
      congr 1; funext b
      by_cases h : a = b
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    rw [hseen a, hany]
    cases hb : bs.any (· == a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      intro x
      rw [Std.HashSet.contains_insert, hseen x, List.any_cons]
    · simp only [↓reduceIte]
      exact ih seen bs hseen

private theorem eraseDupsCSPFast_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (as : List α) :
    eraseDupsHash as = as.eraseDups :=
  eraseDupsCSPFast_go_eq as {} [] (fun _ => by simp)

private theorem qualPoolValues_eq_active (pool : List Value) (edges : List DataEdge)
    (s : Nat) (dp : IRI) (d : DataRange) :
    let activeVals := Std.HashSet.ofList (edges.map fun (_, _, v) => v)
    let activePool := pool.filter activeVals.contains
    let edgeSet := Std.HashSet.ofList edges
    (activePool.filter fun v => edgeSet.contains (dp, s, v) && evalDataRange d v) =
    qualPoolValues pool edges s dp d := by
  dsimp only
  rw [List.filter_filter]
  unfold qualPoolValues hasDataEdge
  apply List.filter_congr
  intro v _
  simp only [Std.HashSet.contains_ofList]
  cases h : edges.contains (dp, s, v) with
  | false => simp
  | true =>
    have hmem : (dp, s, v) ∈ edges := List.contains_iff_mem.mp h
    have hv : (edges.map fun (_, _, v) => v).contains v = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(dp, s, v), hmem, rfl⟩)
    rw [hv, Bool.and_true]

private def checkDataAdmissibleIndexed (pool : List Value) (subData : List (IRI × IRI))
    (disjointData : List (IRI × IRI)) (keyDisjoint : List (Nat × Nat × IRI))
    (uppers : List DataUpper) (edges : List DataEdge) : Bool :=
  let poolSet := Std.HashSet.ofList pool
  let edgeSet := Std.HashSet.ofList edges
  let occupied := Std.HashSet.ofList (edges.map fun (dp, subj, _) => (dp, subj))
  let props := Std.HashSet.ofList (edges.map fun (dp, _, _) => dp)
  let activeVals := Std.HashSet.ofList (edges.map fun (_, _, v) => v)
  let activePool := pool.filter activeVals.contains
  (edges.all fun (_, _, v) => poolSet.contains v) &&
  (subData.all fun (r, t) =>
    !props.contains r ||
      edges.all fun (dp, s, v) => !(dp == r) || edgeSet.contains (t, s, v)) &&
  (disjointData.all fun (r, t) =>
    !props.contains r ||
      edges.all fun (dp, s, v) => !(dp == r && edgeSet.contains (t, s, v))) &&
  (keyDisjoint.all fun (s₁, s₂, dp) =>
    !occupied.contains (dp, s₁) ||
      edges.all fun (dp', s, v) => !(dp' == dp && s == s₁ && edgeSet.contains (dp, s₂, v))) &&
  (uppers.all fun u =>
    !occupied.contains (u.dp, u.subj) ||
      decide ((activePool.filter fun v => edgeSet.contains (u.dp, u.subj, v) && evalDataRange u.range v).length ≤ u.bound))

@[csimp] private theorem checkDataAdmissible_eq_indexed :
    checkDataAdmissible = checkDataAdmissibleIndexed := by
  funext pool subData disjointData keyDisjoint uppers edges
  unfold checkDataAdmissible checkDataAdmissibleIndexed
  dsimp only
  have h1 : (edges.all fun x => pool.contains x.2.2) =
      (edges.all fun x => (Std.HashSet.ofList pool).contains x.2.2) := by
    apply List.all_congr rfl; intro x; simp [Std.HashSet.contains_ofList]
  have h2 : (subData.all fun p => edges.all fun e => !(e.1 == p.1) || hasDataEdge edges p.2 e.2.1 e.2.2) =
      (subData.all fun p => !(Std.HashSet.ofList (edges.map fun e => e.1)).contains p.1 ||
        edges.all fun e => !(e.1 == p.1) || (Std.HashSet.ofList edges).contains (p.2, e.2.1, e.2.2)) := by
    apply List.all_congr rfl; intro ⟨r, t⟩
    simp only [Std.HashSet.contains_ofList, hasDataEdge]
    cases hr : (edges.map fun e => e.1).contains r with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_or]
      apply List.all_eq_true.mpr
      intro ⟨dp, s, v⟩ he
      by_cases heq : dp = r
      · subst heq
        have hm : dp ∈ edges.map (fun e => e.1) := List.mem_map.mpr ⟨(dp, s, v), he, rfl⟩
        exact absurd (List.contains_iff_mem.mpr hm) (Bool.eq_false_iff.mp hr)
      · simp [beq_false_of_ne heq]
  have h3 : (disjointData.all fun p => edges.all fun e => !(e.1 == p.1 && hasDataEdge edges p.2 e.2.1 e.2.2)) =
      (disjointData.all fun p => !(Std.HashSet.ofList (edges.map fun e => e.1)).contains p.1 ||
        edges.all fun e => !(e.1 == p.1 && (Std.HashSet.ofList edges).contains (p.2, e.2.1, e.2.2))) := by
    apply List.all_congr rfl; intro ⟨r, t⟩
    simp only [Std.HashSet.contains_ofList, hasDataEdge]
    cases hr : (edges.map fun e => e.1).contains r with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_or]
      apply List.all_eq_true.mpr
      intro ⟨dp, s, v⟩ he
      by_cases heq : dp = r
      · subst heq
        have hm : dp ∈ edges.map (fun e => e.1) := List.mem_map.mpr ⟨(dp, s, v), he, rfl⟩
        exact absurd (List.contains_iff_mem.mpr hm) (Bool.eq_false_iff.mp hr)
      · simp [beq_false_of_ne heq]
  have h4 : (keyDisjoint.all fun p => edges.all fun e => !(e.1 == p.2.2 && e.2.1 == p.1 && hasDataEdge edges p.2.2 p.2.1 e.2.2)) =
      (keyDisjoint.all fun p => !(Std.HashSet.ofList (edges.map fun e => (e.1, e.2.1))).contains (p.2.2, p.1) ||
        edges.all fun e => !(e.1 == p.2.2 && e.2.1 == p.1 && (Std.HashSet.ofList edges).contains (p.2.2, p.2.1, e.2.2))) := by
    apply List.all_congr rfl; intro ⟨s₁, s₂, dp⟩
    simp only [Std.HashSet.contains_ofList, hasDataEdge]
    cases ho : (edges.map fun e => (e.1, e.2.1)).contains (dp, s₁) with
    | true => simp
    | false =>
      simp only [Bool.not_false, Bool.true_or]
      apply List.all_eq_true.mpr
      intro ⟨dp', s, v⟩ he
      by_cases hdp : dp' = dp ∧ s = s₁
      · obtain ⟨rfl, rfl⟩ := hdp
        have hm : (dp', s) ∈ edges.map (fun e => (e.1, e.2.1)) := List.mem_map.mpr ⟨(dp', s, v), he, rfl⟩
        exact absurd (List.contains_iff_mem.mpr hm) (Bool.eq_false_iff.mp ho)
      · cases h1' : (dp' == dp) <;> cases h2' : (s == s₁) <;> simp_all
  have h5 : (uppers.all fun u => decide ((qualPoolValues pool edges u.subj u.dp u.range).length ≤ u.bound)) =
      (uppers.all fun u =>
        !(Std.HashSet.ofList (edges.map fun e => (e.1, e.2.1))).contains (u.dp, u.subj) ||
          decide (((pool.filter (Std.HashSet.ofList (edges.map fun e => e.2.2)).contains).filter fun v =>
            (Std.HashSet.ofList edges).contains (u.dp, u.subj, v) && evalDataRange u.range v).length ≤ u.bound)) := by
    apply List.all_congr rfl; intro u
    rw [qualPoolValues_eq_active pool edges u.subj u.dp u.range]
    simp only [Std.HashSet.contains_ofList]
    cases ho : (edges.map fun e => (e.1, e.2.1)).contains (u.dp, u.subj) with
    | true => simp
    | false =>
      have hempty : qualPoolValues pool edges u.subj u.dp u.range = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v _ hval
        have hv : (u.dp, u.subj, v) ∈ edges :=
          List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hval).1
        have hseen : (u.dp, u.subj) ∈ edges.map (fun e => (e.1, e.2.1)) := List.mem_map.mpr ⟨_, hv, rfl⟩
        exact Bool.eq_false_iff.mp ho (List.contains_iff_mem.mpr hseen)
      simp [hempty]
  rw [h1, h2, h3, h4, h5]

def addSubDataStar (subData : List (IRI × IRI)) (dp : IRI) (s : Nat) (v : Value)
    (edges : List DataEdge) : List DataEdge :=
  ((subDataStar subData dp).map (fun dp' => (dp', s, v)) ++ edges).eraseDups

private def addSubDataStarFast (subData : List (IRI × IRI)) (dp : IRI) (s : Nat) (v : Value)
    (edges : List DataEdge) : List DataEdge :=
  eraseDupsHash ((subDataStar subData dp).map (fun dp' => (dp', s, v)) ++ edges)

@[csimp] private theorem addSubDataStar_eq_fast :
    addSubDataStar = addSubDataStarFast := by
  funext subData dp s v edges
  exact (eraseDupsCSPFast_eq _).symm

def pickForLower (subData : List (IRI × IRI)) (subj : Nat) (dp : IRI) :
    Nat → List Value → List DataEdge →
    (List DataEdge → Option (List DataEdge)) → Option (List DataEdge)
  | 0, _, edges, cont => cont edges
  | _ + 1, [], _, _ => none
  | k + 1, v :: vs, edges, cont =>
    match pickForLower subData subj dp k vs (addSubDataStar subData dp subj v edges) cont with
    | some sol => some sol
    | none => pickForLower subData subj dp (k + 1) vs edges cont

def solveLowers (pool : List Value) (subData : List (IRI × IRI))
    (disjointData : List (IRI × IRI)) (keyDisjoint : List (Nat × Nat × IRI))
    (uppers : List DataUpper) :
    List DataLower → List DataEdge → Option (List DataEdge)
  | [], edges =>
    if checkDataAdmissible pool subData disjointData keyDisjoint uppers edges then
      some edges
    else none
  | L :: rest, edges =>
    if !checkDataAdmissible pool subData disjointData keyDisjoint uppers edges then none
    else
      let haveCnt := (qualPoolValues pool edges L.subj L.dp L.range).length
      let need := L.count - haveCnt
      let cands := pool.filter fun v => !hasDataEdge edges L.dp L.subj v && evalDataRange L.range v
      pickForLower subData L.subj L.dp need cands edges
        (solveLowers pool subData disjointData keyDisjoint uppers rest)

private def solveLowersFast (pool : List Value) (subData : List (IRI × IRI))
    (disjointData : List (IRI × IRI)) (keyDisjoint : List (Nat × Nat × IRI))
    (uppers : List DataUpper) :
    List DataLower → List DataEdge → Option (List DataEdge)
  | [], edges =>
    if checkDataAdmissible pool subData disjointData keyDisjoint uppers edges then
      some edges
    else none
  | L :: rest, edges =>
    if !checkDataAdmissible pool subData disjointData keyDisjoint uppers edges then none
    else
      let edgeSet := Std.HashSet.ofList edges
      let activeVals := Std.HashSet.ofList (edges.map fun (_, _, v) => v)
      let activePool := pool.filter activeVals.contains
      let haveCnt := (activePool.filter fun v => edgeSet.contains (L.dp, L.subj, v) && evalDataRange L.range v).length
      let need := L.count - haveCnt
      let cands := pool.filter fun v => !edgeSet.contains (L.dp, L.subj, v) && evalDataRange L.range v
      pickForLower subData L.subj L.dp need cands edges
        (solveLowersFast pool subData disjointData keyDisjoint uppers rest)

@[csimp] private theorem solveLowers_eq_fast :
    solveLowers = solveLowersFast := by
  funext pool subData disjointData keyDisjoint uppers lowers
  induction lowers with
  | nil => funext edges; rfl
  | cons L rest ih =>
    funext edges
    unfold solveLowers solveLowersFast
    dsimp only
    rw [qualPoolValues_eq_active pool edges L.subj L.dp L.range, ih]
    have hc : (pool.filter fun v => !hasDataEdge edges L.dp L.subj v && evalDataRange L.range v) =
        (pool.filter fun v => !(Std.HashSet.ofList edges).contains (L.dp, L.subj, v) && evalDataRange L.range v) := by
      apply List.filter_congr; intro v _; simp [hasDataEdge, Std.HashSet.contains_ofList]
    rw [hc]

def literalWitness (csp : DataCSP) : List DataEdge :=
  (csp.lowers.flatMap fun lower =>
    match lower.count, lower.range with
    | 1, .oneOf [literal] =>
      match decodeLiteral literal with
      | some value =>
        (subDataStar csp.subData lower.dp).map fun dp => (dp, lower.subj, value)
      | none => []
    | _, _ => []).eraseDups

private def literalWitnessFast (csp : DataCSP) : List DataEdge :=
  eraseDupsHash (csp.lowers.flatMap fun lower =>
    match lower.count, lower.range with
    | 1, .oneOf [literal] =>
      match decodeLiteral literal with
      | some value =>
        (subDataStar csp.subData lower.dp).map fun dp => (dp, lower.subj, value)
      | none => []
    | _, _ => [])

@[csimp] private theorem literalWitness_eq_fast :
    literalWitness = literalWitnessFast := by
  funext csp
  exact (eraseDupsCSPFast_eq _).symm

private def isSingletonRange : DataRange → Bool
  | .oneOf [_] => true
  | _ => false

private def isNarrowRange : DataRange → Bool
  | .oneOf _ | .restriction _ _ | .intersection _ _ => true
  | _ => false

/-- Group lowers with the same `(subj, dp)` consecutively so multiple restrictions on one
    functional property fail immediately instead of backtracking across unrelated properties. -/
private def groupLowersByPropFuel : Nat → List DataLower → List DataLower
  | 0, l => l
  | _ + 1, [] => []
  | fuel + 1, L :: rest =>
    let same := rest.filter fun x => x.subj == L.subj && x.dp == L.dp
    let other := rest.filter fun x => !(x.subj == L.subj && x.dp == L.dp)
    L :: (same ++ groupLowersByPropFuel fuel other)

private theorem mem_groupLowersByPropFuel (fuel : Nat) :
    ∀ (lowers : List DataLower) (L : DataLower),
      L ∈ groupLowersByPropFuel fuel lowers ↔ L ∈ lowers := by
  induction fuel with
  | zero => intro lowers L; rfl
  | succ fuel ih =>
    intro lowers L
    cases lowers with
    | nil => simp [groupLowersByPropFuel]
    | cons x rest =>
      simp only [groupLowersByPropFuel, List.mem_cons, List.mem_append, List.mem_filter, ih]
      constructor
      · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
        · exact .inl rfl
        · exact .inr h
        · exact .inr h
      · rintro (rfl | h)
        · exact .inl rfl
        · cases (L.subj == x.subj && L.dp == x.dp) <;> simp [h]

/-- Order lower bounds most-constrained first: singleton literals, then other narrow ranges
    (`.oneOf`, facet restrictions, intersections), then broad datatype ranges, grouped by
    `(subj, dp)`. Prevents combinatorial backtracking when a broad lower precedes a functional
    literal assertion or when multiple bounds on one property are separated by other properties. -/
def orderLowersNarrowFirst (lowers : List DataLower) : List DataLower :=
  let singletons := lowers.filter fun l => isSingletonRange l.range
  let narrow := lowers.filter fun l => !isSingletonRange l.range && isNarrowRange l.range
  let broad := lowers.filter fun l => !isSingletonRange l.range && !isNarrowRange l.range
  let base := singletons ++ narrow ++ broad
  groupLowersByPropFuel base.length base

theorem mem_orderLowersNarrowFirst {lowers : List DataLower} {L : DataLower} :
    L ∈ orderLowersNarrowFirst lowers ↔ L ∈ lowers := by
  unfold orderLowersNarrowFirst
  dsimp only
  rw [mem_groupLowersByPropFuel]
  simp only [List.mem_append, List.mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro h
    cases isSingletonRange L.range <;> cases isNarrowRange L.range <;> simp [h]

def solveDataCSP (csp : DataCSP) : Option (List DataEdge) :=
  if csp.lowers.isEmpty then some []
  else
    let pool := csp.pool
    let edges := literalWitness csp
    if checkDataAdmissible pool csp.subData csp.disjointData csp.keyDisjoint csp.uppers edges &&
        csp.lowers.all (fun lower =>
          decide (lower.count ≤ (qualPoolValues pool edges lower.subj lower.dp lower.range).length)) then
      some edges
    else
      let ordered := orderLowersNarrowFirst csp.lowers
      match solveLowers pool csp.subData csp.disjointData csp.keyDisjoint csp.uppers ordered edges with
      | some sol => some sol
      | none => solveLowers pool csp.subData csp.disjointData csp.keyDisjoint csp.uppers ordered []

private def checkDataAdmissibleCompiled (pool : List Value) (poolSet : Std.HashSet Value)
    (subData : List (IRI × IRI)) (disjointData : List (IRI × IRI))
    (keyDisjoint : List (Nat × Nat × IRI)) (cUppers : List (DataUpper × CompiledDataRange))
    (edges : List DataEdge) : Bool :=
  let edgeSet := Std.HashSet.ofList edges
  let props := Std.HashSet.ofList (edges.map fun e => e.1)
  let occupied := Std.HashSet.ofList (edges.map fun e => (e.1, e.2.1))
  let activeVals := Std.HashSet.ofList (edges.map fun e => e.2.2)
  let activePool := pool.filter activeVals.contains
  (edges.all fun (_, _, v) => poolSet.contains v) &&
  (subData.all fun (r, t) =>
    !props.contains r || edges.all fun (dp, s, v) => !(dp == r) || edgeSet.contains (t, s, v)) &&
  (disjointData.all fun (r, t) =>
    !props.contains r || edges.all fun (dp, s, v) => !(dp == r && edgeSet.contains (t, s, v))) &&
  (keyDisjoint.all fun (s₁, s₂, dp) =>
    !occupied.contains (dp, s₁) ||
      edges.all fun (dp', s, v) => !(dp' == dp && s == s₁ && edgeSet.contains (dp, s₂, v))) &&
  (cUppers.all fun (u, cR) =>
    !occupied.contains (u.dp, u.subj) ||
      decide ((activePool.filter fun v => edgeSet.contains (u.dp, u.subj, v) && evalCompiledDataRange cR v).length ≤ u.bound))

private theorem checkDataAdmissibleCompiled_eq (pool : List Value) (subData disjointData : List (IRI × IRI))
    (keyDisjoint : List (Nat × Nat × IRI)) (uppers : List DataUpper) (edges : List DataEdge) :
    checkDataAdmissibleCompiled pool (Std.HashSet.ofList pool) subData disjointData keyDisjoint
      (uppers.map fun u => (u, compileDataRange u.range)) edges =
      checkDataAdmissible pool subData disjointData keyDisjoint uppers edges := by
  rw [checkDataAdmissible_eq_indexed]
  unfold checkDataAdmissibleCompiled checkDataAdmissibleIndexed
  simp only [List.all_map]
  congr 1
  apply List.all_congr rfl; intro u
  simp only [Function.comp_def, evalCompiledDataRange_eq]

/-- A property whose values on `s` are at most one: functional, or `≤ 1` over all literals. -/
def isSingleValued (uppers : List DataUpper) (s : Nat) (dp : IRI) : Bool :=
  uppers.any fun u => u.subj == s && u.dp == dp && u.bound == 1 && u.range == .datatype literalDatatype

/-- The ranges a value of `L` must miss: those of the `≤ 0` bounds on `L.dp` and its super-properties. -/
def forbiddenRanges (subData : List (IRI × IRI)) (uppers : List DataUpper) (L : DataLower) :
    List DataRange :=
  let sups := subDataStar subData L.dp
  uppers.filterMap fun u =>
    if u.subj == L.subj && u.bound == 0 && sups.contains u.dp then some u.range else none

/-- The ranges a value of `L` must hit: those of the later lower bounds that share a single-valued
super-property with `L`, because one value has to serve them all. -/
def sharedRanges (subData : List (IRI × IRI)) (uppers : List DataUpper) (L : DataLower)
    (rest : List DataLower) : List DataRange :=
  let sups := (subDataStar subData L.dp).filter (isSingleValued uppers L.subj)
  if sups.isEmpty then []
  else rest.filterMap fun L' =>
    if L'.subj == L.subj && decide (1 ≤ L'.count) && (subDataStar subData L'.dp).any sups.contains then
      some L'.range
    else none

/-- A lower bound with its ranges compiled, and what the other bounds demand of its values. -/
private structure CompiledLower where
  lower : DataLower
  range : CompiledDataRange
  forbidden : List CompiledDataRange
  shared : List CompiledDataRange

private def compileLowers (subData : List (IRI × IRI)) (uppers : List DataUpper) :
    List DataLower → List CompiledLower
  | [] => []
  | L :: rest =>
    { lower := L, range := compileDataRange L.range
      forbidden := (forbiddenRanges subData uppers L).map compileDataRange
      shared := (sharedRanges subData uppers L rest).map compileDataRange } ::
    compileLowers subData uppers rest

private def solveLowersCompiled (pool : List Value) (poolSet : Std.HashSet Value)
    (subData : List (IRI × IRI)) (disjointData : List (IRI × IRI))
    (keyDisjoint : List (Nat × Nat × IRI)) (cUppers : List (DataUpper × CompiledDataRange)) :
    List CompiledLower → List DataEdge → Option (List DataEdge)
  | [], edges =>
    if checkDataAdmissibleCompiled pool poolSet subData disjointData keyDisjoint cUppers edges then
      some edges
    else none
  | c :: rest, edges =>
    if !checkDataAdmissibleCompiled pool poolSet subData disjointData keyDisjoint cUppers edges then none
    else
      let L := c.lower
      let edgeSet := Std.HashSet.ofList edges
      let activeVals := Std.HashSet.ofList (edges.map fun (_, _, v) => v)
      let activePool := pool.filter activeVals.contains
      let haveCnt := (activePool.filter fun v => edgeSet.contains (L.dp, L.subj, v) && evalCompiledDataRange c.range v).length
      let need := L.count - haveCnt
      let cands := pool.filter fun v =>
        !edgeSet.contains (L.dp, L.subj, v) && evalCompiledDataRange c.range v &&
        (c.forbidden.all (!evalCompiledDataRange · v) && c.shared.all (evalCompiledDataRange · v))
      pickForLower subData L.subj L.dp need cands edges
        (solveLowersCompiled pool poolSet subData disjointData keyDisjoint cUppers rest)

/-- Pool values that satisfy `L.range` and are not forbidden by any `≤ 0` upper bound on
    `(L.subj, L.dp)`. Uses pre-compiled ranges and the already-computed `pool`. -/
private def lowerRoomCompiled (pool : List Value) (cUppers : List (DataUpper × CompiledDataRange))
    (L : DataLower) (cR : CompiledDataRange) : List Value :=
  let zeroUppers := cUppers.filter fun (u, _) => u.subj == L.subj && u.dp == L.dp && u.bound == 0
  pool.filter fun v =>
    evalCompiledDataRange cR v &&
      zeroUppers.all fun (_, cU) => !evalCompiledDataRange cU v

/-- Whether an upper bound on `L.dp` or a property above it allows fewer values than `L` demands, and covers
    every value in the range of `L`. -/
private def exceedsUpper (pool : List Value) (subData : List (IRI × IRI))
    (cUppers : List (DataUpper × CompiledDataRange)) (L : DataLower) (cR : CompiledDataRange) : Bool :=
  let smaller := cUppers.filter fun (u, _) => u.subj == L.subj && decide (u.bound < L.count)
  !smaller.isEmpty &&
    let sups := subDataStar subData L.dp
    smaller.any fun (u, cU) => sups.contains u.dp &&
      pool.all fun v => !evalCompiledDataRange cR v || evalCompiledDataRange cU v

private theorem count_le_lowerRoomCompiled {pool : List Value} {subData disjointData : List (IRI × IRI)}
    {keyDisjoint : List (Nat × Nat × IRI)} {uppers : List DataUpper} {sol : List DataEdge}
    {L : DataLower} (hpnd : pool.Nodup)
    (hadm : checkDataAdmissible pool subData disjointData keyDisjoint uppers sol = true)
    (hL : L.count ≤ (qualPoolValues pool sol L.subj L.dp L.range).length) :
    L.count ≤ (lowerRoomCompiled pool (uppers.map fun u => (u, compileDataRange u.range)) L
      (compileDataRange L.range)).length := by
  unfold checkDataAdmissible at hadm
  simp only [Bool.and_eq_true] at hadm
  have hup := hadm.2
  have hsub : ∀ v ∈ qualPoolValues pool sol L.subj L.dp L.range,
      v ∈ lowerRoomCompiled pool (uppers.map fun u => (u, compileDataRange u.range)) L
        (compileDataRange L.range) := by
    intro v hv
    obtain ⟨hvp, hc⟩ := List.mem_filter.mp hv
    obtain ⟨hedge, hd⟩ := Bool.and_eq_true_iff.mp hc
    refine List.mem_filter.mpr ⟨hvp, Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩⟩
    · rw [evalCompiledDataRange_eq]; exact hd
    · intro uc huc
      obtain ⟨hucMap, hucCond⟩ := List.mem_filter.mp huc
      obtain ⟨u, huMem, rfl⟩ := List.mem_map.mp hucMap
      simp only [Bool.and_eq_true, beq_iff_eq] at hucCond
      obtain ⟨⟨hs, hdp⟩, hb⟩ := hucCond
      cases hval : evalCompiledDataRange (compileDataRange u.range) v
      · simp [hval]
      · exfalso
        rw [evalCompiledDataRange_eq] at hval
        have hle := of_decide_eq_true (List.all_eq_true.mp hup u huMem)
        have hmem : v ∈ qualPoolValues pool sol u.subj u.dp u.range := by
          refine List.mem_filter.mpr ⟨hvp, Bool.and_eq_true_iff.mpr ⟨?_, hval⟩⟩
          rw [hs, hdp]; exact hedge
        rw [hb] at hle
        have hpos := List.length_pos_of_mem hmem
        omega
  exact Nat.le_trans hL ((List.filter_sublist.nodup hpnd).length_le_of_subset hsub)

private def solveDataCSPFast (csp : DataCSP) : Option (List DataEdge) :=
  if csp.lowers.isEmpty then some []
  else
    let pool := csp.pool
    let poolSet := Std.HashSet.ofList pool
    let cUppers := csp.uppers.map fun u => (u, compileDataRange u.range)
    let cLowers := csp.lowers.map fun L => (L, compileDataRange L.range)
    let edges := literalWitness csp
    let edgeSet := Std.HashSet.ofList edges
    let activeVals := Std.HashSet.ofList (edges.map fun (_, _, v) => v)
    let activePool := pool.filter activeVals.contains
    if checkDataAdmissibleCompiled pool poolSet csp.subData csp.disjointData csp.keyDisjoint cUppers edges &&
        cLowers.all (fun (L, cR) =>
          decide (L.count ≤ (activePool.filter fun v =>
            edgeSet.contains (L.dp, L.subj, v) && evalCompiledDataRange cR v).length)) then
      some edges
    else if !cLowers.all (fun (L, cR) => decide (L.count ≤ (lowerRoomCompiled pool cUppers L cR).length)) ||
        cLowers.any (fun (L, cR) => exceedsUpper pool csp.subData cUppers L cR) then
      none
    else
      let ordered := orderLowersNarrowFirst csp.lowers
      let cOrdered := compileLowers csp.subData csp.uppers ordered
      match solveLowersCompiled pool poolSet csp.subData csp.disjointData csp.keyDisjoint cUppers cOrdered edges with
      | some sol => some sol
      | none => solveLowersCompiled pool poolSet csp.subData csp.disjointData csp.keyDisjoint cUppers cOrdered []

/-! ### 4. Soundness of `solveDataCSP` -/

theorem mem_addSubDataStar {subData : List (IRI × IRI)} {dp : IRI} {s : Nat} {v : Value}
    {edges : List DataEdge} {e : DataEdge} :
    e ∈ addSubDataStar subData dp s v edges ↔
      (∃ dp' ∈ subDataStar subData dp, e = (dp', s, v)) ∨ e ∈ edges := by
  simp only [addSubDataStar, List.mem_eraseDups, List.mem_append, List.mem_map]
  exact or_congr ⟨fun ⟨dp', h, he⟩ => ⟨dp', h, he.symm⟩,
                  fun ⟨dp', h, he⟩ => ⟨dp', h, he.symm⟩⟩ Iff.rfl

theorem subset_addSubDataStar (subData : List (IRI × IRI)) (dp : IRI) (s : Nat) (v : Value)
    (edges : List DataEdge) :
    ∀ e ∈ edges, e ∈ addSubDataStar subData dp s v edges :=
  fun _ he => mem_addSubDataStar.mpr (.inr he)

theorem self_mem_addSubDataStar (subData : List (IRI × IRI)) (dp : IRI) (s : Nat) (v : Value)
    (edges : List DataEdge) :
    (dp, s, v) ∈ addSubDataStar subData dp s v edges :=
  mem_addSubDataStar.mpr (.inl ⟨dp, self_mem_subDataStar subData dp, rfl⟩)

theorem qualPoolValues_subset_of_subset (pool : List Value)
    {edges₁ edges₂ : List DataEdge} (hsub : ∀ e ∈ edges₁, e ∈ edges₂)
    (s : Nat) (dp : IRI) (d : DataRange) :
    ∀ v ∈ qualPoolValues pool edges₁ s dp d, v ∈ qualPoolValues pool edges₂ s dp d := by
  intro v hv
  obtain ⟨hp, hcond⟩ := List.mem_filter.mp hv
  obtain ⟨he, hd⟩ := Bool.and_eq_true_iff.mp hcond
  have he' : hasDataEdge edges₂ dp s v = true :=
    List.contains_iff_mem.mpr (hsub _ (List.contains_iff_mem.mp he))
  exact List.mem_filter.mpr ⟨hp, Bool.and_eq_true_iff.mpr ⟨he', hd⟩⟩

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a tail ih =>
    obtain ⟨hna, hndTail⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨?_, ih hndTail (fun x hx' => hd x (List.mem_cons_of_mem _ hx'))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hna h1
    · exact hd a (List.mem_cons_self ..) h2

theorem pickForLower_spec {subData : List (IRI × IRI)} {subj : Nat} {dp : IRI}
    {P : List DataEdge → Prop} :
    ∀ (k : Nat) (cands : List Value) (edges : List DataEdge)
      (cont : List DataEdge → Option (List DataEdge))
      (sol : List DataEdge),
      (∀ e' s', cont e' = some s' → (∀ e ∈ e', e ∈ s') ∧ P s') →
      pickForLower subData subj dp k cands edges cont = some sol →
      (∀ e ∈ edges, e ∈ sol) ∧ P sol ∧
      ∃ chosen : List Value, chosen.Sublist cands ∧ chosen.length = k ∧
        ∀ v ∈ chosen, (dp, subj, v) ∈ sol
  | 0, cands, edges, cont, sol, hcont, hpick => by
    simp only [pickForLower] at hpick
    obtain ⟨hsub, hp⟩ := hcont edges sol hpick
    exact ⟨hsub, hp, [], List.nil_sublist cands, rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | _ + 1, [], _, _, _, _, hpick => by cases hpick
  | k + 1, v :: vs, edges, cont, sol, hcont, hpick => by
    simp only [pickForLower] at hpick
    split at hpick
    · rename_i sol' h1
      cases hpick
      obtain ⟨hsub1, hp1, chosen, hchSub, hchLen, hchMem⟩ :=
        pickForLower_spec k vs (addSubDataStar subData dp subj v edges) cont sol hcont h1
      refine ⟨fun e he => hsub1 e (subset_addSubDataStar _ _ _ _ _ e he), hp1,
        v :: chosen, List.Sublist.cons_cons v hchSub, by simp [hchLen], ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hsub1 _ (self_mem_addSubDataStar _ _ _ _ _)
      · exact hchMem w hw'
    · obtain ⟨hsub2, hp2, chosen, hchSub, hchLen, hchMem⟩ :=
        pickForLower_spec (k + 1) vs edges cont sol hcont hpick
      exact ⟨hsub2, hp2, chosen, List.Sublist.cons v hchSub, hchLen, hchMem⟩

theorem solveLowers_spec (pool : List Value) (subData : List (IRI × IRI))
    (disjointData : List (IRI × IRI)) (keyDisjoint : List (Nat × Nat × IRI))
    (uppers : List DataUpper) (hpnd : pool.Nodup) :
    ∀ (lowers : List DataLower) (edges sol : List DataEdge),
      solveLowers pool subData disjointData keyDisjoint uppers lowers edges = some sol →
      (∀ e ∈ edges, e ∈ sol) ∧
      checkDataAdmissible pool subData disjointData keyDisjoint uppers sol = true ∧
      (∀ L ∈ lowers, L.count ≤ (qualPoolValues pool sol L.subj L.dp L.range).length)
  | [], edges, sol, hsol => by
    simp only [solveLowers] at hsol
    split at hsol
    · rename_i hadm
      cases hsol
      exact ⟨fun _ h => h, hadm, fun _ h => (List.not_mem_nil h).elim⟩
    · cases hsol
  | L :: rest, edges, sol, hsol => by
    simp only [solveLowers] at hsol
    split at hsol
    · cases hsol
    · let P (s : List DataEdge) : Prop :=
        checkDataAdmissible pool subData disjointData keyDisjoint uppers s = true ∧
        ∀ L' ∈ rest, L'.count ≤ (qualPoolValues pool s L'.subj L'.dp L'.range).length
      have hcont : ∀ e' s',
          solveLowers pool subData disjointData keyDisjoint uppers rest e' = some s' →
          (∀ e ∈ e', e ∈ s') ∧ P s' := by
        intro e' s' hs'
        obtain ⟨h1, h2, h3⟩ := solveLowers_spec pool subData disjointData keyDisjoint uppers hpnd rest e' s' hs'
        exact ⟨h1, h2, h3⟩
      obtain ⟨hsub, ⟨hadm, hrest⟩, chosen, hchSub, hchLen, hchMem⟩ :=
        pickForLower_spec
          (L.count - (qualPoolValues pool edges L.subj L.dp L.range).length)
          (pool.filter fun v => !hasDataEdge edges L.dp L.subj v && evalDataRange L.range v)
          edges
          (solveLowers pool subData disjointData keyDisjoint uppers rest)
          sol hcont hsol
      refine ⟨hsub, hadm, ?_⟩
      intro L' hL'
      rcases List.mem_cons.mp hL' with rfl | hL'
      · have holdNodup : (qualPoolValues pool edges L'.subj L'.dp L'.range).Nodup :=
          List.filter_sublist.nodup hpnd
        have hchNodup : chosen.Nodup :=
          hchSub.nodup (List.filter_sublist.nodup hpnd)
        have hdisj : ∀ v ∈ chosen, v ∉ qualPoolValues pool edges L'.subj L'.dp L'.range := by
          intro v hv hold
          have hcand := hchSub.subset hv
          obtain ⟨_, hc⟩ := List.mem_filter.mp hcand
          obtain ⟨hnotEdge, _⟩ := Bool.and_eq_true_iff.mp hc
          obtain ⟨_, ho⟩ := List.mem_filter.mp hold
          obtain ⟨hhasEdge, _⟩ := Bool.and_eq_true_iff.mp ho
          rw [hhasEdge] at hnotEdge; cases hnotEdge
        have hcombNodup : (chosen ++ qualPoolValues pool edges L'.subj L'.dp L'.range).Nodup :=
          nodup_append_of_disjoint hchNodup holdNodup hdisj
        have hcombSub : ∀ v ∈ chosen ++ qualPoolValues pool edges L'.subj L'.dp L'.range,
            v ∈ qualPoolValues pool sol L'.subj L'.dp L'.range := by
          intro v hv
          rcases List.mem_append.mp hv with h1 | h2
          · have hcand := hchSub.subset h1
            obtain ⟨hvp, hc⟩ := List.mem_filter.mp hcand
            obtain ⟨_, hd⟩ := Bool.and_eq_true_iff.mp hc
            have hedgeSol := hchMem v h1
            exact List.mem_filter.mpr ⟨hvp, Bool.and_eq_true_iff.mpr
              ⟨List.contains_iff_mem.mpr hedgeSol, hd⟩⟩
          · exact qualPoolValues_subset_of_subset pool hsub L'.subj L'.dp L'.range v h2
        have hle := hcombNodup.length_le_of_subset hcombSub
        rw [List.length_append, hchLen] at hle
        omega
      · exact hrest L' hL'

/-- Whether `v` misses the forbidden ranges of `L` and hits the shared ones. -/
private def admitsValue (subData : List (IRI × IRI)) (uppers : List DataUpper) (L : DataLower)
    (rest : List DataLower) (v : Value) : Bool :=
  (forbiddenRanges subData uppers L).all (!evalDataRange · v) &&
  (sharedRanges subData uppers L rest).all (evalDataRange · v)

/-- An admissible set of edges is closed under super-properties. -/
private theorem superEdge_mem {pool : List Value} {subData disjointData : List (IRI × IRI)}
    {keyDisjoint : List (Nat × Nat × IRI)} {uppers : List DataUpper} {sol : List DataEdge}
    (hadm : checkDataAdmissible pool subData disjointData keyDisjoint uppers sol = true)
    {dp q : IRI} {s : Nat} {v : Value} (hv : (dp, s, v) ∈ sol) (hq : q ∈ subDataStar subData dp) :
    (q, s, v) ∈ sol := by
  have hsub := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hadm).1).1).1).2
  have hloop : ∀ n cur, (∀ r ∈ cur, (r, s, v) ∈ sol) → ∀ r ∈ subDataLoop subData n cur, (r, s, v) ∈ sol := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro cur hcur
      simp only [subDataLoop]
      split
      · exact hcur
      · refine ih _ fun r hr => ?_
        rcases List.mem_append.mp (List.mem_eraseDups.mp hr) with h | h
        · exact hcur r h
        · obtain ⟨⟨r₀, t₀⟩, hrt, hif⟩ := List.mem_filterMap.mp h
          simp only [List.contains_iff_mem, Option.ite_none_right_eq_some, Option.some.injEq] at hif
          obtain ⟨hr₀, rfl⟩ := hif
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hsub (r₀, t₀) hrt) (r₀, s, v) (hcur r₀ hr₀)
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at h1
          exact List.contains_iff_mem.mp h1
  exact hloop _ [dp] (fun r hr => List.mem_singleton.mp hr ▸ hv) q hq

/-- A solution leaves no upper bound with fewer values than a lower bound puts below it. -/
private theorem exceedsUpper_eq_false {pool : List Value} {subData disjointData : List (IRI × IRI)}
    {keyDisjoint : List (Nat × Nat × IRI)} {uppers : List DataUpper} {sol : List DataEdge}
    {L : DataLower} (hpnd : pool.Nodup)
    (hadm : checkDataAdmissible pool subData disjointData keyDisjoint uppers sol = true)
    (hL : L.count ≤ (qualPoolValues pool sol L.subj L.dp L.range).length) :
    exceedsUpper pool subData (uppers.map fun u => (u, compileDataRange u.range)) L
      (compileDataRange L.range) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨uc, huc, hcond⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨huc, hsmaller⟩ := List.mem_filter.mp huc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp huc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
    evalCompiledDataRange_eq] at hcond hsmaller
  obtain ⟨hs, hb⟩ := hsmaller
  obtain ⟨hsup, hall⟩ := hcond
  have hup : (qualPoolValues pool sol u.subj u.dp u.range).length ≤ u.bound :=
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hadm).2 u hu)
  have hsub : ∀ v ∈ qualPoolValues pool sol L.subj L.dp L.range,
      v ∈ qualPoolValues pool sol u.subj u.dp u.range := by
    intro v hv
    obtain ⟨hvp, hc⟩ := List.mem_filter.mp hv
    obtain ⟨he, hd⟩ := Bool.and_eq_true_iff.mp hc
    have hr := List.all_eq_true.mp hall v hvp
    simp only [hd, Bool.not_true, Bool.false_or] at hr
    refine List.mem_filter.mpr ⟨hvp, Bool.and_eq_true_iff.mpr ⟨?_, hr⟩⟩
    rw [hs]
    exact List.contains_iff_mem.mpr (superEdge_mem hadm (List.contains_iff_mem.mp he) hsup)
  have hlen := (List.filter_sublist.nodup hpnd).length_le_of_subset hsub
  exact absurd (Nat.le_trans hL (Nat.le_trans hlen hup)) (Nat.not_le.mpr hb)

/-- The values that a solution gives to `L` are admitted: early filtering loses none of them. -/
private theorem admitsValue_of_solution {pool : List Value} {subData disjointData : List (IRI × IRI)}
    {keyDisjoint : List (Nat × Nat × IRI)} {uppers : List DataUpper} {sol : List DataEdge}
    {L : DataLower} {rest : List DataLower} {v : Value}
    (hadm : checkDataAdmissible pool subData disjointData keyDisjoint uppers sol = true)
    (hrest : ∀ L' ∈ rest, L'.count ≤ (qualPoolValues pool sol L'.subj L'.dp L'.range).length)
    (hv : (L.dp, L.subj, v) ∈ sol) : admitsValue subData uppers L rest v = true := by
  have hup : ∀ u ∈ uppers, (qualPoolValues pool sol u.subj u.dp u.range).length ≤ u.bound := fun u hu =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hadm).2 u hu)
  have hpool : ∀ e ∈ sol, e.2.2 ∈ pool := fun e he =>
    List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hadm).1).1).1).1 e he)
  have hqual : ∀ {s dp w d}, (dp, s, w) ∈ sol → evalDataRange d w = true → w ∈ qualPoolValues pool sol s dp d :=
    fun h hd => List.mem_filter.mpr ⟨hpool _ h, Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h, hd⟩⟩
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
  · obtain ⟨u, hu, hif⟩ := List.mem_filterMap.mp hd
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hif
    obtain ⟨⟨⟨hs, hb⟩, hsup⟩, rfl⟩ := hif
    cases he : evalDataRange u.range v with
    | false => rfl
    | true =>
      have hmem := hqual (superEdge_mem hadm hv hsup) he
      have hlen := hup u hu
      rw [hs, hb] at hlen
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)] at hmem
      cases hmem
  · unfold sharedRanges at hd
    dsimp only at hd
    split at hd
    · cases hd
    · obtain ⟨L', hL', hif⟩ := List.mem_filterMap.mp hd
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hif
      obtain ⟨⟨⟨hs, hc⟩, hany⟩, rfl⟩ := hif
      obtain ⟨q, hq', hq⟩ := List.any_eq_true.mp hany
      obtain ⟨hq, hsingle⟩ := List.mem_filter.mp (List.contains_iff_mem.mp hq)
      obtain ⟨u, hu, hu'⟩ := List.any_eq_true.mp hsingle
      simp only [Bool.and_eq_true, beq_iff_eq] at hu'
      obtain ⟨⟨⟨hus, hud⟩, hub⟩, hur⟩ := hu'
      obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le hc (hrest L' hL'))
      obtain ⟨_, hw⟩ := List.mem_filter.mp hw
      obtain ⟨hwEdge, hwRange⟩ := Bool.and_eq_true_iff.mp hw
      have hwq := superEdge_mem hadm (List.contains_iff_mem.mp hwEdge) hq'
      have hvq := superEdge_mem hadm hv hq
      have hlit : ∀ x, evalDataRange (.datatype literalDatatype) x = true := fun x => by
        simp [evalDataRange, evalAtom]
      by_cases hvw : v = w
      · exact hvw ▸ hwRange
      · have hlen := hup u hu
        rw [hus, hud, hub, hur] at hlen
        have htwo : [v, w].length ≤ (qualPoolValues pool sol L.subj q (.datatype literalDatatype)).length :=
          List.Nodup.length_le_of_subset (by simp [hvw]) fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hqual hvq (hlit _)
            · rw [List.mem_singleton.mp hx]; exact hqual (hs ▸ hwq) (hlit _)
        simp only [List.length_cons, List.length_nil] at htwo
        omega

/-- Candidates that `cont` refuses whenever their edge is present may be left out. -/
private theorem pickForLower_filter {subData : List (IRI × IRI)} {subj : Nat} {dp : IRI}
    {cont : List DataEdge → Option (List DataEdge)} {good : Value → Bool}
    (hbad : ∀ v es, good v = false → (dp, subj, v) ∈ es → cont es = none) (k : Nat) (cands : List Value)
    (edges : List DataEdge) :
    pickForLower subData subj dp k (cands.filter good) edges cont =
      pickForLower subData subj dp k cands edges cont := by
  have hnone : ∀ v, good v = false → ∀ vs k es, (dp, subj, v) ∈ es →
      pickForLower subData subj dp k vs es cont = none := by
    intro v hv vs
    induction vs with
    | nil => intro k es hes; cases k with
      | zero => exact hbad v es hv hes
      | succ k => rfl
    | cons w vs ih => intro k es hes; cases k with
      | zero => exact hbad v es hv hes
      | succ k =>
        simp only [pickForLower]
        rw [ih k _ (subset_addSubDataStar _ _ _ _ _ _ hes), ih (k + 1) es hes]
  induction cands generalizing k edges with
  | nil => rfl
  | cons v vs ih =>
    cases k with
    | zero => simp only [pickForLower]
    | succ k =>
      cases hv : good v with
      | true =>
        rw [List.filter_cons_of_pos hv]
        simp only [pickForLower]
        rw [ih, ih]
      | false =>
        rw [List.filter_cons_of_neg (by simp [hv]), ih]
        simp only [pickForLower]
        rw [hnone v hv vs k _ (self_mem_addSubDataStar _ _ _ _ _)]

private theorem solveLowersCompiled_eq (pool : List Value) (hpnd : pool.Nodup)
    (subData disjointData : List (IRI × IRI)) (keyDisjoint : List (Nat × Nat × IRI))
    (uppers : List DataUpper) (lowers : List DataLower) :
    ∀ edges,
      solveLowersCompiled pool (Std.HashSet.ofList pool) subData disjointData keyDisjoint
        (uppers.map fun u => (u, compileDataRange u.range))
        (compileLowers subData uppers lowers) edges =
        solveLowers pool subData disjointData keyDisjoint uppers lowers edges := by
  induction lowers with
  | nil =>
    intro edges
    simp only [compileLowers, solveLowersCompiled, solveLowers, checkDataAdmissibleCompiled_eq]
  | cons L rest ih =>
    intro edges
    simp only [compileLowers, solveLowersCompiled, solveLowers, checkDataAdmissibleCompiled_eq]
    split
    · rfl
    · have hcands : (pool.filter fun v =>
          !(Std.HashSet.ofList edges).contains (L.dp, L.subj, v) && evalCompiledDataRange (compileDataRange L.range) v &&
          (((forbiddenRanges subData uppers L).map compileDataRange).all (!evalCompiledDataRange · v) &&
            ((sharedRanges subData uppers L rest).map compileDataRange).all (evalCompiledDataRange · v))) =
          (pool.filter fun v => !hasDataEdge edges L.dp L.subj v && evalDataRange L.range v).filter
            (admitsValue subData uppers L rest) := by
        rw [List.filter_filter]
        apply List.filter_congr; intro v _
        simp only [List.all_map, Function.comp_def, evalCompiledDataRange_eq, admitsValue, hasDataEdge,
          Std.HashSet.contains_ofList]
        rw [Bool.and_comm]
      have hcont : solveLowersCompiled pool (Std.HashSet.ofList pool) subData disjointData keyDisjoint
          (uppers.map fun u => (u, compileDataRange u.range)) (compileLowers subData uppers rest) =
          solveLowers pool subData disjointData keyDisjoint uppers rest := funext ih
      simp only [evalCompiledDataRange_eq] at hcands ⊢
      rw [hcands, hcont, qualPoolValues_eq_active pool edges L.subj L.dp L.range]
      refine pickForLower_filter (fun v es hgood hes => ?_) _ _ _
      cases hsol : solveLowers pool subData disjointData keyDisjoint uppers rest es with
      | none => rfl
      | some sol =>
        obtain ⟨hsub, hadm, hrest⟩ := solveLowers_spec pool subData disjointData keyDisjoint uppers hpnd rest es sol hsol
        rw [admitsValue_of_solution hadm hrest (hsub _ hes)] at hgood
        cases hgood

theorem solveDataCSP_sound {csp : DataCSP} {sol : List DataEdge}
    (hsol : solveDataCSP csp = some sol) :
    checkDataAdmissible csp.pool csp.subData csp.disjointData csp.keyDisjoint csp.uppers sol = true ∧
    (∀ L ∈ csp.lowers, L.count ≤ (qualPoolValues csp.pool sol L.subj L.dp L.range).length) := by
  simp only [solveDataCSP] at hsol
  split at hsol
  · rename_i hempty
    obtain rfl := Option.some.inj hsol
    have noValues : csp.pool.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [List.isEmpty_iff.mp hempty, checkDataAdmissible, qualPoolValues, hasDataEdge, noValues]
  · split at hsol
    · rename_i hvalid
      obtain rfl := (Option.some.inj hsol).symm
      have ⟨hadm, hlower⟩ := Bool.and_eq_true_iff.mp hvalid
      exact ⟨hadm, fun lower hmem => of_decide_eq_true (List.all_eq_true.mp hlower lower hmem)⟩
    · cases hfast : solveLowers csp.pool csp.subData csp.disjointData csp.keyDisjoint csp.uppers
          (orderLowersNarrowFirst csp.lowers) (literalWitness csp) with
      | some s =>
        rw [hfast] at hsol
        obtain rfl := Option.some.inj hsol
        obtain ⟨_, hadm, hlow⟩ := solveLowers_spec csp.pool csp.subData csp.disjointData
            csp.keyDisjoint csp.uppers csp.pool_nodup (orderLowersNarrowFirst csp.lowers)
            (literalWitness csp) s hfast
        exact ⟨hadm, fun L hL => hlow L (mem_orderLowersNarrowFirst.mpr hL)⟩
      | none =>
        rw [hfast] at hsol
        obtain ⟨_, hadm, hlow⟩ := solveLowers_spec csp.pool csp.subData csp.disjointData
            csp.keyDisjoint csp.uppers csp.pool_nodup (orderLowersNarrowFirst csp.lowers) [] sol hsol
        exact ⟨hadm, fun L hL => hlow L (mem_orderLowersNarrowFirst.mpr hL)⟩

@[csimp] private theorem solveDataCSP_eq_fast :
    solveDataCSP = solveDataCSPFast := by
  funext csp
  cases hsol : solveDataCSP csp with
  | none =>
    unfold solveDataCSPFast; dsimp only
    unfold solveDataCSP at hsol; dsimp only at hsol
    split at hsol
    · cases hsol
    · rename_i hne
      rw [ite_eq_right hne]
      have hCheck := checkDataAdmissibleCompiled_eq csp.pool csp.subData csp.disjointData
        csp.keyDisjoint csp.uppers (literalWitness csp)
      have hall :
          ((csp.lowers.map fun L => (L, compileDataRange L.range)).all fun (L, cR) =>
            decide (L.count ≤ ((csp.pool.filter (Std.HashSet.ofList ((literalWitness csp).map fun (_, _, v) => v)).contains).filter
              fun v => (Std.HashSet.ofList (literalWitness csp)).contains (L.dp, L.subj, v) && evalCompiledDataRange cR v).length)) =
          (csp.lowers.all fun lower =>
            decide (lower.count ≤ (qualPoolValues csp.pool (literalWitness csp) lower.subj lower.dp lower.range).length)) := by
        simp only [List.all_map]
        apply List.all_congr rfl; intro lower
        simp only [Function.comp_def, evalCompiledDataRange_eq, qualPoolValues_eq_active]
      rw [hCheck, hall]
      split at hsol
      · cases hsol
      · rename_i hlit
        rw [ite_eq_right hlit]
        split
        · rfl
        · rw [solveLowersCompiled_eq _ csp.pool_nodup, solveLowersCompiled_eq _ csp.pool_nodup]
          exact hsol.symm
  | some sol =>
    obtain ⟨hadm, hlow⟩ := solveDataCSP_sound hsol
    have hroom : ((csp.lowers.map fun L => (L, compileDataRange L.range)).all fun (L, cR) =>
        decide (L.count ≤ (lowerRoomCompiled csp.pool (csp.uppers.map fun u => (u, compileDataRange u.range)) L cR).length)) = true := by
      rw [List.all_map]
      refine List.all_eq_true.mpr fun L hL => decide_eq_true ?_
      exact count_le_lowerRoomCompiled csp.pool_nodup hadm (hlow L hL)
    have hbound : ((csp.lowers.map fun L => (L, compileDataRange L.range)).any fun (L, cR) =>
        exceedsUpper csp.pool csp.subData (csp.uppers.map fun u => (u, compileDataRange u.range)) L cR) = false := by
      rw [List.any_map]
      refine List.any_eq_false.mpr fun L hL => ?_
      exact Bool.eq_false_iff.mp (exceedsUpper_eq_false csp.pool_nodup hadm (hlow L hL))
    symm
    unfold solveDataCSPFast; dsimp only
    unfold solveDataCSP at hsol; dsimp only at hsol
    split at hsol
    · rename_i hempty; rw [ite_eq_left hempty]; exact hsol
    · rename_i hne
      rw [ite_eq_right hne]
      have hCheck := checkDataAdmissibleCompiled_eq csp.pool csp.subData csp.disjointData
        csp.keyDisjoint csp.uppers (literalWitness csp)
      have hall :
          ((csp.lowers.map fun L => (L, compileDataRange L.range)).all fun (L, cR) =>
            decide (L.count ≤ ((csp.pool.filter (Std.HashSet.ofList ((literalWitness csp).map fun (_, _, v) => v)).contains).filter
              fun v => (Std.HashSet.ofList (literalWitness csp)).contains (L.dp, L.subj, v) && evalCompiledDataRange cR v).length)) =
          (csp.lowers.all fun lower =>
            decide (lower.count ≤ (qualPoolValues csp.pool (literalWitness csp) lower.subj lower.dp lower.range).length)) := by
        simp only [List.all_map]
        apply List.all_congr rfl; intro lower
        simp only [Function.comp_def, evalCompiledDataRange_eq, qualPoolValues_eq_active]
      rw [hCheck, hall]
      split at hsol
      · rename_i hlit; rw [ite_eq_left hlit]; exact hsol
      · rename_i hlit
        rw [ite_eq_right hlit]
        simp only [hroom, hbound, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [solveLowersCompiled_eq _ csp.pool_nodup, solveLowersCompiled_eq _ csp.pool_nodup]
        exact hsol

/-! ### 5. Completeness of `solveDataCSP` -/

def targetDiff (pool : List Value) (target edges : List DataEdge)
    (s : Nat) (dp : IRI) (d : DataRange) : List Value :=
  pool.filter fun v => hasDataEdge target dp s v && !hasDataEdge edges dp s v && evalDataRange d v

def foldAddStar (subData : List (IRI × IRI)) (subj : Nat) (dp : IRI) :
    List Value → List DataEdge → List DataEdge
  | [], edges => edges
  | v :: vs, edges => foldAddStar subData subj dp vs (addSubDataStar subData dp subj v edges)

def EdgesSubClosed (subData : List (IRI × IRI)) (edges : List DataEdge) : Prop :=
  ∀ r t, (r, t) ∈ subData → ∀ s v, (r, s, v) ∈ edges → (t, s, v) ∈ edges

/-! ### 6. Witness projection into `csp.pool` and `solveDataCSP_complete` -/

def dedupClassical {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs =>
    let rest := dedupClassical xs
    if a ∈ rest then rest else a :: rest

def nthVal : List Value → Nat → Value
  | [], _ => .boolean false
  | v :: _, 0 => v
  | _ :: vs, n + 1 => nthVal vs n

def indexIn {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | a :: as, x => if x = a then 0 else indexIn as x + 1

end Sabrina.OWL2.SROIQD.Termination

namespace Sabrina.OWL2.SROIQD

open Sabrina.OWL2.Datatypes
open Sabrina.RoleChains (Rank checkRegular)

def Concept.isSROIQD : Concept → Bool
  | .top | .bottom => true
  | .lit a _ => isCoreClassIRI a
  | .nom _ _ => true
  | .self r _ => isCoreObjPropIRI r.1
  | .conj a b | .disj a b => a.isSROIQD && b.isSROIQD
  | .some r c | .all r c | .min _ r c | .max _ r c => isCoreObjPropIRI r.1 && c.isSROIQD
  | .dataSome dp d | .dataAll dp d | .dataMin _ dp d | .dataMax _ dp d =>
    isCoreDataPropIRI dp && d.isSROIQD
  | .dataValue dp l _ =>
    isCoreDataPropIRI dp && (decodeLiteral l).isSome

namespace Termination

def conceptToLower (s : Nat) : Concept → Option DataLower
  | .dataSome dp d => some ⟨s, dp, d, 1⟩
  | .dataMin n dp d => some ⟨s, dp, d, n⟩
  | .dataValue dp l true => some ⟨s, dp, .oneOf [l], 1⟩
  | _ => none

def conceptToUpper (s : Nat) : Concept → Option DataUpper
  | .dataAll dp d => some ⟨s, dp, .complement d, 0⟩
  | .dataMax n dp d => some ⟨s, dp, d, n⟩
  | .dataValue dp l false => some ⟨s, dp, .oneOf [l], 0⟩
  | _ => none

def mkSubjectsDataCSP (p : Problem) (subjLabels : List (Nat × List Concept))
    (keyDisjoint : List (Nat × Nat × IRI)) : DataCSP where
  subData := p.subData
  disjointData := p.disjointData
  keyDisjoint := keyDisjoint
  lowers := subjLabels.flatMap fun (s, ls) => ls.filterMap (conceptToLower s)
  uppers := subjLabels.flatMap fun (s, ls) =>
    ls.filterMap (conceptToUpper s) ++
    p.dataRanges.map (fun (dp, d) => ⟨s, dp, .complement d, 0⟩) ++
    p.funcData.map (fun dp => ⟨s, dp, .datatype literalDatatype, 1⟩)

/-- Semantic data-edge relation induced by a solved `List DataEdge`. -/
def solEdge (sol : List DataEdge) (i : Interpretation datatypeMap)
    (dp : IRI) (s : Nat) (y : i.Data) : Prop :=
  ∃ v : Value, y = i.embedValue v ∧ (dp, s, v) ∈ sol

end Termination
end Sabrina.OWL2.SROIQD
