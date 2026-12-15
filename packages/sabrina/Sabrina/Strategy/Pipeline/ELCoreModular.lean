import Sabrina.Strategy.Pipeline.EL
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Calculi.Saturation.ParallelEL
import Sabrina.Frontend.Preprocess.Locality
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Observability.Trace

/-!
# Certified EL-Core ⊥-Locality Modular Classification

When a large ontology `o` is mostly $\mathcal{EL}^{++}$ (`oEL`, e.g. 80k–200k classes) with a
relatively small set of non-EL axioms (`oNonEL`, e.g. 26 `ObjectUnionOf` axioms in `ore_ont_4208`),
global saturation on `o` blows up memory and time across all 80k classes even though >99% of
classes never interact with `oNonEL`.

This module implements the **EL-Core ⊥-Locality Sandwich**:
1. Partition `o` into `oEL` (axioms accepted by `EL.normAxiom`) and `oNonEL`.
2. Classify `oEL` in parallel with `ParallelEL.classifyParallelELCore` (~1–2 s).
   - If `oEL` is inconsistent, `o` is immediately inconsistent (`oEL ⊆ o`).
3. Heuristically compute `safeCls ⊆ namedClasses` that do not reach `oNonEL`, extract the
   certified ⊥-module `(mSafe, σSafe) := extractBotModuleWithIndex idxEL oEL safeCls`, and
   **certify** `oNonEL.all (isBotLocalAxiomFast (ModuleSig.ofSig σSafe)) = true`.
   - When certified, `mSafe` is a `ValidBotModule` of the **entire** ontology `o` with
     `mSafe ⊆ oEL`, so every `a ∈ σSafe.classes` has the **exact same** unsatisfiability and
     superclasses in `o` as in `oEL`!
4. For the remaining classes `resCls := namedClasses \ σSafe.classes`, extract the certified
   ⊥-module `(mRes, σRes) := extractBotModuleFast o resCls` (typically <1–5% of `o`), classify
   `mRes` with the exact full classifier (`classifyRes`), and merge the two exact hierarchies
   into a `CompactELHierarchy` without materializing flat `List (IRI × IRI)` pairs for the EL core.
-/

namespace Sabrina.OWL2.ELCoreModular

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.EL
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Profile
open Sabrina.OWL2.ModuleExtraction

/-- Whether `ax` is accepted by EL++ normalization (`normAxiom`). -/
def isELAxiomCandidate (ax : Axiom) : Bool :=
  (normAxiom ax {}).isSome

/-- Untrusted fast heuristic: compute the set of classes that may reach any non-EL axiom
    upward through class inclusions / equivalences / disjointness in `oEL`.
    Soundness does NOT depend on this heuristic: it is certified afterwards by
    `oNonEL.all (isBotLocalAxiomFast fsSafe)`. -/
private def computeBadClasses (oEL oNonEL : Ontology) : Std.HashSet IRI := Id.run do
  let mut bad : Std.HashSet IRI := {}
  for ax in oNonEL do
    for c in (axiomSig ax).cls do
      bad := bad.insert c
  -- Count class frequencies in oEL so we can block complex defining expressions
  -- via their single lowest-frequency class (which suffices to make an intersection/existential ⊥).
  let mut freq : Std.HashMap IRI Nat := {}
  for ax in oEL do
    for c in (axiomSig ax).cls do
      freq := freq.alter c fun o => some (o.getD 0 + 1)
  let pickMinFreq (cs : List IRI) (avoid : IRI) : Option IRI :=
    cs.foldl (init := none) fun best c =>
      if c == avoid then best
      else match best with
        | none => some c
        | some b => if freq.getD c 0 < freq.getD b 0 then some c else some b
  let mut rev : Std.HashMap IRI (Array IRI) := {}
  let addEdge (r l : IRI) (mp : Std.HashMap IRI (Array IRI)) : Std.HashMap IRI (Array IRI) :=
    mp.alter r fun o => some ((o.getD #[]).push l)
  for ax in oEL do
    match ax with
    | .subClassOf lhs rhs =>
      let lCls := (exprSig lhs).cls
      let rCls := (exprSig rhs).cls
      match lhs with
      | .named a =>
        for r in rCls do
          if a != r then rev := addEdge r a rev
      | _ =>
        -- Complex LHS (e.g. A ⊓ ∃r.B ⊑ C): blocking its lowest-frequency class makes LHS = ⊥.
        for r in rCls do
          if let some m := pickMinFreq lCls r then
            rev := addEdge r m rev
    | .equivalentClasses cs =>
      -- Propagate into defined named classes from their defining expressions,
      -- AND from a bad defined class to the lowest-frequency class in each defining expression
      -- so `extractBotModule` cannot pull the equivalence back in from the RHS.
      let named := cs.filterMap fun | .named c => some c | _ => none
      let complex := cs.filter fun | .named _ => false | _ => true
      let allC := cs.flatMap fun c => (exprSig c).cls
      for r in allC do
        for l in named do
          if l != r then rev := addEdge r l rev
      for l in named do
        for e in complex do
          if let some m := pickMinFreq (exprSig e).cls l then
            rev := addEdge l m rev
    | .disjointClasses cs =>
      let allC := cs.flatMap fun c => (exprSig c).cls
      for r in allC do
        for l in allC do
          if l != r then rev := addEdge r l rev
    | _ => pure ()
  let mut q : Array IRI := bad.toArray
  let mut qi : Nat := 0
  while qi < q.size do
    let u := q[qi]!
    qi := qi + 1
    for v in rev.getD u #[] do
      if !bad.contains v then
        bad := bad.insert v
        q := q.push v
  return bad

/-- Core soundness theorem for the EL-local side: if `(mSafe, σSafe)` is a `ValidBotModule` of
    `oEL` and every axiom in `oNonEL` is ⊥-local wrt `σSafe`, then `(mSafe, σSafe)` is a
    `ValidBotModule` of the entire ontology `o`. -/
theorem validBotModule_of_el_split {o oEL oNonEL mSafe : Ontology} {seed σSafe : Sig}
    (hpart : ∀ a ∈ o, a ∈ oEL ∨ a ∈ oNonEL)
    (hsubEL : ∀ a ∈ oEL, a ∈ o)
    (hvEL : ValidBotModule oEL seed mSafe σSafe)
    (hNonEL : ∀ a ∈ oNonEL, isBotLocalAxiom σSafe a = true) :
    ValidBotModule o seed mSafe σSafe where
  subset a ha := hsubEL a (hvEL.subset a ha)
  seedSub := hvEL.seedSub
  modSig := hvEL.modSig
  localRest a ha hnot := by
    rcases hpart a ha with hEL | hNE
    · exact hvEL.localRest a hEL hnot
    · exact hNonEL a hNE

private theorem exprSig_named_subset {σ : Sig} {a : IRI} (ha : σ.hasCls a = true) :
    (exprSig (.named a)).Subset σ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasCls, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing
    · simp [h1] at hx
    · simp [h1, addUnique] at hx; subst hx; exact ha
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasObj, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing <;> simp [h1] at hx
  · simp only [exprSig, Sig.addCls, Sig.empty, Sig.hasData, List.contains_iff_mem] at hx
    by_cases h1 : a == thing || a == nothing <;> simp [h1] at hx

private theorem exprSig_nothing_subset (σ : Sig) :
    (exprSig (.named nothing)).Subset σ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
    simp [exprSig, Sig.addCls, Sig.empty, Sig.hasCls, Sig.hasObj, Sig.hasData] at hx

private theorem sig_union_subset {s1 s2 σ : Sig} (h1 : s1.Subset σ) (h2 : s2.Subset σ) :
    (s1.union s2).Subset σ := by
  have fold_mem : ∀ (ys xs : List IRI) (x : IRI),
      x ∈ ys.foldl addUnique xs → x ∈ xs ∨ x ∈ ys := by
    intro ys
    induction ys with
    | nil => intro xs x hx; exact .inl hx
    | cons y tl ih =>
      intro xs x hx
      rcases ih _ x hx with h | h
      · unfold addUnique at h
        split at h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h'
      · exact .inr (List.mem_cons_of_mem _ h)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Sig.union, Sig.hasCls, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.1 x (List.contains_iff_mem.mpr h)
    · exact h2.1 x (List.contains_iff_mem.mpr h)
  · simp only [Sig.union, Sig.hasObj, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.2.1 x (List.contains_iff_mem.mpr h)
    · exact h2.2.1 x (List.contains_iff_mem.mpr h)
  · simp only [Sig.union, Sig.hasData, List.contains_iff_mem] at hx
    rcases fold_mem _ _ x hx with h | h
    · exact h1.2.2 x (List.contains_iff_mem.mpr h)
    · exact h2.2.2 x (List.contains_iff_mem.mpr h)

/-- For any class `a` in a certified ⊥-module `(mSafe, σSafe)` of `o` with `mSafe ⊆ oEL ⊆ o`,
    unsatisfiability of `a` in `o` coincides with unsatisfiability in `oEL`. -/
theorem elLocal_unsat_iff {dm : DatatypeMap} {o oEL mSafe : Ontology} {seed σSafe : Sig} {a : IRI}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o)
    (hv : ValidBotModule o seed mSafe σSafe)
    (hmSubEL : ∀ ax ∈ mSafe, ax ∈ oEL)
    (ha : σSafe.hasCls a = true) :
    Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm oEL [.subClassOf (.named a) (.named nothing)] := by
  have hq : ∀ q ∈ ([.subClassOf (.named a) (.named nothing)] : Ontology), (axiomSig q).Subset σSafe := by
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact sig_union_subset (exprSig_named_subset ha) (exprSig_nothing_subset σSafe)
  constructor
  · intro hent
    have hm := (hv.entails_iff_of_signature hq).mp hent
    intro i ⟨assign, hsat⟩
    exact hm i ⟨assign, fun ax hax => hsat ax (hmSubEL ax hax)⟩
  · intro hent i ⟨assign, hsat⟩
    exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩

/-- For any class `a ∈ σSafe` (with `mSafe ⊆ oEL ⊆ o` a `ValidBotModule` of `o`) and ANY
    named class `b ≠ owl:Thing`, `o ⊨ a ⊑ b ↔ oEL ⊨ a ⊑ b`. -/
theorem elLocal_sub_iff {dm : DatatypeMap} {o oEL mSafe : Ontology} {seed σSafe : Sig} {a b : IRI}
    (hsubEL : ∀ ax ∈ oEL, ax ∈ o)
    (hv : ValidBotModule o seed mSafe σSafe)
    (hmSubEL : ∀ ax ∈ mSafe, ax ∈ oEL)
    (ha : σSafe.hasCls a = true)
    (hbTop : b ≠ thing) :
    Entails dm o [.subClassOf (.named a) (.named b)] ↔
      Entails dm oEL [.subClassOf (.named a) (.named b)] := by
  by_cases hb : σSafe.hasCls b = true
  · have hq : ∀ q ∈ ([.subClassOf (.named a) (.named b)] : Ontology), (axiomSig q).Subset σSafe := by
      intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      exact sig_union_subset (exprSig_named_subset ha) (exprSig_named_subset hb)
    constructor
    · intro hent
      have hm := (hv.entails_iff_of_signature hq).mp hent
      intro i ⟨assign, hsat⟩
      exact hm i ⟨assign, fun ax hax => hsat ax (hmSubEL ax hax)⟩
    · intro hent i ⟨assign, hsat⟩
      exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩
  · have hbFalse : σSafe.hasCls b = false := by
      cases h : σSafe.hasCls b
      · rfl
      · exact absurd h hb
    constructor
    · intro hent
      by_cases hunsat : Entails dm o [.subClassOf (.named a) (.named nothing)]
      · have hunsatEL := (elLocal_unsat_iff hsubEL hv hmSubEL ha).mp hunsat
        intro i hi
        obtain ⟨assign, hbot⟩ := hunsatEL i hi
        refine ⟨assign, fun ax hax => ?_⟩
        simp only [List.mem_singleton] at hax; subst hax
        intro x hx
        exact False.elim (i.nothingExt x (hbot _ (List.mem_singleton.mpr rfl) x hx))
      · have hvA : ValidBotModule o (exprSig (.named a)) mSafe σSafe :=
          ⟨hv.subset, exprSig_named_subset ha, hv.modSig, hv.localRest⟩
        exact False.elim (hvA.not_entails_sub_of_absent hunsat hbFalse hbTop hent)
    · intro hent i ⟨assign, hsat⟩
      exact hent i ⟨assign, fun ax hax => hsat ax (hsubEL ax hax)⟩

/-- For any class `a ∈ σRes` of a certified ⊥-module `(mRes, σRes)` of `o` and ANY `b ≠ thing`:
    - `o ⊨ a ⊑ ⊥ ↔ mRes ⊨ a ⊑ ⊥`
    - if `b ∈ σRes`: `o ⊨ a ⊑ b ↔ mRes ⊨ a ⊑ b`
    - if `b ∉ σRes`: `o ⊨ a ⊑ b ↔ mRes ⊨ a ⊑ ⊥`. -/
theorem resModule_sub_iff {dm : DatatypeMap} {o mRes : Ontology} {seed σRes : Sig} {a b : IRI}
    (hv : ValidBotModule o seed mRes σRes)
    (ha : σRes.hasCls a = true)
    (hbTop : b ≠ thing) :
    (Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm mRes [.subClassOf (.named a) (.named nothing)]) ∧
    (σRes.hasCls b = true →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm mRes [.subClassOf (.named a) (.named b)])) ∧
    (σRes.hasCls b = false →
      (Entails dm o [.subClassOf (.named a) (.named b)] ↔
        Entails dm mRes [.subClassOf (.named a) (.named nothing)])) := by
  have hunsat : Entails dm o [.subClassOf (.named a) (.named nothing)] ↔
      Entails dm mRes [.subClassOf (.named a) (.named nothing)] :=
    elLocal_unsat_iff hv.subset hv (fun _ h => h) ha
  refine ⟨hunsat, fun hb => ?_, fun hbFalse => ?_⟩
  · exact elLocal_sub_iff hv.subset hv (fun _ h => h) ha hbTop
  · constructor
    · intro hent
      by_cases hu : Entails dm o [.subClassOf (.named a) (.named nothing)]
      · exact hunsat.mp hu
      · have hvA : ValidBotModule o (exprSig (.named a)) mRes σRes :=
          ⟨hv.subset, exprSig_named_subset ha, hv.modSig, hv.localRest⟩
        exact False.elim (hvA.not_entails_sub_of_absent hu hbFalse hbTop hent)
    · intro hbot i hi
      have hbotO := hunsat.mpr hbot
      obtain ⟨assign, h⟩ := hbotO i hi
      refine ⟨assign, fun ax hax => ?_⟩
      simp only [List.mem_singleton] at hax; subst hax
      intro x hx
      exact False.elim (i.nothingExt x (h _ (List.mem_singleton.mpr rfl) x hx))

/-- Certified EL-Core ⊥-Locality Modular classifier returning `CompactELHierarchy`.
    `classifyRes` is any certified exact classifier (e.g. `classifyOntologyFastWithModelRuntime`). -/
def classifyELCoreModularCompact (o : Ontology) (namedClasses : List IRI)
    (numWorkers : Nat := 8)
    (classifyRes : Ontology → List IRI → Option ClassHierarchy) :
    Option ParallelEL.CompactELHierarchy :=
  if namedClasses.length < 25000 || o.length < 50000 then none
  else
  let (oEL, oNonEL) := o.partition isELAxiomCandidate
  if oEL.length < 40000 || oNonEL.isEmpty || oNonEL.length * 4 > oEL.length then none
  else
    -- Run the cheap ⊥-locality split check BEFORE ParallelEL so non-splittable ontologies abort fast.
    let badCls := Observability.timed "el_mod.bad_cls"
      (fun _ => computeBadClasses oEL oNonEL)
      (fun s => [("bad", .nat s.size)])
    let safeCls := namedClasses.filter (!badCls.contains ·)
    if safeCls.length * 2 < namedClasses.length then none
    else
      let idxEL := Observability.timed "el_mod.idx_el"
        (fun _ => LocalityIndex.build oEL)
        (fun _ => [])
      let (_mSafe0, σSafe0) := Observability.timed "el_mod.mod_safe"
        (fun _ => extractBotModuleWithIndex idxEL oEL { cls := safeCls, obj := [], data := [] })
        (fun r => [("mod_axs", .nat r.1.length), ("mod_cls", .nat r.2.cls.length)])
      let fsSafe0 := ModuleSig.ofSig σSafe0
      let viol0 := oNonEL.filter (!isBotLocalAxiomFast fsSafe0 ·)
      let (fsSafe, viol) :=
        if viol0.isEmpty || viol0.length > 16 then (fsSafe0, viol0)
        else
          -- 1-round shrink: remove classes of the few violating non-EL axioms from safeCls and retry.
          let extraBad := viol0.foldl (init := badCls) fun acc ax =>
            (axiomSig ax).cls.foldl (fun s c => s.insert c) acc
          let safeCls1 := namedClasses.filter (!extraBad.contains ·)
          if safeCls1.length * 2 < namedClasses.length then (fsSafe0, viol0)
          else
            let (_, σSafe1) := extractBotModuleWithIndex idxEL oEL { cls := safeCls1, obj := [], data := [] }
            let fs1 := ModuleSig.ofSig σSafe1
            (fs1, oNonEL.filter (!isBotLocalAxiomFast fs1 ·))
      if !viol.isEmpty then
        Observability.emit "el_mod.nonlocal" (fun _ => [("viol", .nat viol.length), ("non_el", .nat oNonEL.length)]) fun _ => none
      else
        let resCls := namedClasses.filter (!fsSafe.cls.contains ·)
        let (mRes, σRes) := if resCls.isEmpty then ([], Sig.empty)
          else Observability.timed "el_mod.mod_res"
            (fun _ => extractBotModuleFast o { cls := resCls, obj := [], data := [] })
            (fun r => [("res_cls", .nat resCls.length), ("res_axs", .nat r.1.length)])
        if !resCls.isEmpty && mRes.length * 4 ≥ o.length * 3 then none
        else
          match Observability.timed "el_mod.normalize_el"
              (fun _ => normalizeEL oEL namedClasses)
              (fun r => [("axioms", .nat (match r with | some xs => xs.length | none => 0))]) with
          | none => none
          | some elAxs =>
            -- Certify EL core via ParallelEL
            match Observability.timed "el_mod.parallel_el"
                (fun _ => ParallelEL.classifyParallelELCore elAxs namedClasses numWorkers)
                (fun r => [("answered", .bool r.isSome)]) with
            | none => none
            | some (_, cert, elCompact) =>
              if !elCompact.consistent || resCls.isEmpty then
                some elCompact
              else
                let fsRes := ModuleSig.ofSig σRes
                let resOutCls := namedClasses.filter (fsRes.cls.contains ·)
                match Observability.timed "el_mod.classify_res"
                    (fun _ => classifyRes mRes resOutCls)
                    (fun r => [("answered", .bool r.isSome)]) with
                | none => none
                | some resHier =>
                  if !resHier.consistent then
                    let clsArr := elCompact.classes
                    let unsat := Array.ofFn (n := clsArr.size) fun i => i.val
                    some {
                      consistent := false
                      classes := clsArr
                      classIds := elCompact.classIds
                      unsatisfiable := unsat
                      superClasses := #[]
                      equivalences := #[]
                      directParents := #[]
                    }
                  else
                    -- Merge elCompact (for a ∈ fsSafe.cls) and resHier (for a ∈ resCls)
                    let clsArr := elCompact.classes
                    let n := clsArr.size
                    let nameToIdx : Std.HashMap IRI Nat := Id.run do
                      let mut mp : Std.HashMap IRI Nat := {}
                      for i in [0:n] do
                        let c := clsArr[i]!
                        if !mp.contains c then mp := mp.insert c i
                      return mp
                    let resUnsat : Std.HashSet IRI :=
                      resHier.unsatisfiable.foldl (fun s c => s.insert c) {}
                    let resSupMap : Std.HashMap IRI (Array Nat) := Id.run do
                      let mut mp : Std.HashMap IRI (Array Nat) := {}
                      for (a, b) in resHier.subsumptions do
                        if let some bi := nameToIdx[b]? then
                          mp := mp.alter a fun cur =>
                            let arr := cur.getD #[]
                            some (if arr.contains bi then arr else arr.push bi)
                      return mp
                    let resSupSet : Std.HashSet (Nat × Nat) := Id.run do
                      let mut s : Std.HashSet (Nat × Nat) := {}
                      for (a, b) in resHier.subsumptions do
                        if let (some ai, some bi) := (nameToIdx[a]?, nameToIdx[b]?) then
                          s := s.insert (ai, bi)
                      return s
                    let isSafe : Array Bool := clsArr.map (fsSafe.cls.contains ·)
                    let isUnsat : Array Bool := Array.ofFn (n := n) fun i =>
                      if isSafe[i]! then cert.hasSub (elCompact.classIds[i]!) 1
                      else resUnsat.contains clsArr[i]!
                    let unsat : Array Nat := Id.run do
                      let mut out : Array Nat := #[]
                      for i in [0:n] do
                        if isUnsat[i]! then out := out.push i
                      return out
                    let superClasses : Array (Array Nat) := Array.ofFn (n := n) fun i =>
                      if isUnsat[i]! then #[]
                      else if isSafe[i]! then elCompact.superClasses[i]!
                      else resSupMap.getD clsArr[i]! #[]
                    let hasSubIdx (i j : Nat) : Bool :=
                      if isSafe[i]! then
                        cert.hasSub (elCompact.classIds[i]!) (elCompact.classIds[j]!)
                      else
                        resSupSet.contains (i, j)
                    let directParents : Array (Array Nat) := Array.ofFn (n := n) fun i =>
                      if isUnsat[i]! then #[]
                      else if isSafe[i]! then
                        -- All superclasses of a safe class are in σSafe, so EL directParents are exact!
                        elCompact.directParents[i]!
                      else
                        let sups := superClasses[i]!
                        let strictSups := sups.filter fun p => !hasSubIdx p i
                        strictSups.filter fun p =>
                          !strictSups.any fun mid => hasSubIdx mid p && !hasSubIdx p mid
                    let equivalences : Array (Array Nat) := Id.run do
                      let mut seen := Array.replicate n false
                      let mut groups : Array (Array Nat) := #[]
                      for i in [0:n] do
                        if !seen[i]! && !isUnsat[i]! then
                          let grp := (superClasses[i]!).filter fun j => hasSubIdx j i
                          for j in grp do seen := seen.set! j true
                          if !grp.isEmpty then groups := groups.push grp
                      return groups
                    some {
                      consistent := true
                      classes := clsArr
                      classIds := elCompact.classIds
                      unsatisfiable := unsat
                      superClasses
                      equivalences
                      directParents
                    }

end Sabrina.OWL2.ELCoreModular
