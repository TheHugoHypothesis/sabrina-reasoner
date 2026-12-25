import Sabrina.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Calculi.Tableau.SROIQD.Branch
import Proofs.Calculi.Tableau.SROIQD.Model
import Proofs.Calculi.Tableau.SROIQD.Search.Transitions
import Proofs.Semantics.SROIQD.Semantics

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole InclusionVerdict)
open Sabrina.RoleChains (Graph)
open Sabrina.OWL2.Datatypes (Value FloatVal DateTimeVal datatypeMap decodeLiteral samplePattern)
open Sabrina.OWL2.DataRanges (compile compileSolvedRange SolvedRange)

private local instance : Hashable DataRange := ⟨hashDataRange⟩

private local instance : Hashable Concept := ⟨hashConcept⟩

private local instance : LawfulHashable DataRange := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

private local instance : LawfulHashable Concept := ⟨fun _ _ h => by rw [beq_iff_eq.mp h]⟩

private theorem isTriggered_sound {s : Branch} {i : Interpretation datatypeMap}
    {env : Nat → i.Object} (hs : s.Realizes i env) {x : Nat} {c : Concept}
    (ht : isTriggered s x c = true) : holds i (env x) c := by
  induction c generalizing x with
  | top => trivial
  | bottom => simp [isTriggered] at ht
  | lit a b =>
    cases b <;> exact Branch.known_sound hs ht
  | nom a b =>
    cases b <;> exact Branch.known_sound hs ht
  | self r b =>
    cases b with
    | false => exact Branch.known_sound hs ht
    | true =>
      rcases Bool.or_eq_true_iff.mp ht with hk | he
      · exact Branch.known_sound hs hk
      · exact Branch.edge_sound hs he
  | dataValue dp l b =>
    cases b <;> exact Branch.known_sound hs ht
  | conj a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ht
    exact ⟨iha ha, ihb hb⟩
  | disj a b iha ihb =>
    rcases Bool.or_eq_true_iff.mp ht with ha | hb
    · exact Or.inl (iha ha)
    · exact Or.inr (ihb hb)
  | some r body ih =>
    rcases Bool.or_eq_true_iff.mp ht with hk | hany
    · exact Branch.known_sound hs hk
    · obtain ⟨⟨rn, a, b⟩, hmem, hcond⟩ := List.any_eq_true.mp hany
      obtain ⟨hrn, hdir⟩ := Bool.and_eq_true_iff.mp hcond
      have hrn' := beq_iff_eq.mp hrn
      subst hrn'
      rcases r with ⟨rn, _ | _⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hdir
        obtain ⟨rfl, hbody⟩ := hdir
        exact ⟨env b, hs.edges rn a b hmem, ih hbody⟩
      · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hdir
        obtain ⟨rfl, hbody⟩ := hdir
        exact ⟨env a, hs.edges rn a b hmem, ih hbody⟩
  | dataSome dp d =>
    rcases Bool.or_eq_true_iff.mp ht with hk | hany
    · exact Branch.known_sound hs hk
    · obtain ⟨⟨r, y, v⟩, hmem, hcond⟩ := List.any_eq_true.mp hany
      obtain ⟨⟨hr, hy⟩, hdok⟩ := Bool.and_eq_true_iff.mp hcond |>.imp_left Bool.and_eq_true_iff.mp
      have hr' := beq_iff_eq.mp hr
      have hy' := beq_iff_eq.mp hy
      subst hr' hy'
      refine ⟨i.embedValue v, hs.dataEdges r y v hmem, ?_⟩
      rcases Bool.or_eq_true_iff.mp hdok with hlit | hcomp
      · have hdeq := beq_iff_eq.mp hlit
        subst hdeq
        exact i.literalDatatypeExt _
      · cases hc : compile d with
        | none => simp [hc] at hcomp
        | some comp =>
          rw [hc] at hcomp
          exact (comp.holds_iff i v).mp hcomp
  | _ => exact Branch.known_sound hs ht

private def isTriggeredProof {s : Branch} (idx : BranchIndex s) (x : Nat) :
    (c : Concept) → Option (PLift (∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      s.Realizes i env → holds i (env x) c))
  | .top => some ⟨fun _ _ _ => trivial⟩
  | .bottom => none
  | .lit a true => idx.knownProof x (.lit a true)
  | .nom a true => idx.knownProof x (.nom a true)
  | .self r true =>
    match idx.knownProof x (.self r true) with
    | some hp => some hp
    | none => (idx.edgeProof r x x).map fun ⟨he⟩ => ⟨he⟩
  | .dataValue dp l true => idx.knownProof x (.dataValue dp l true)
  | .conj a b =>
    match isTriggeredProof idx x a, isTriggeredProof idx x b with
    | some ⟨ha⟩, some ⟨hb⟩ => some ⟨fun i env hs => ⟨ha i env hs, hb i env hs⟩⟩
    | _, _ => none
  | .disj a b =>
    match isTriggeredProof idx x a with
    | some ⟨ha⟩ => some ⟨fun i env hs => Or.inl (ha i env hs)⟩
    | none => (isTriggeredProof idx x b).map fun ⟨hb⟩ => ⟨fun i env hs => Or.inr (hb i env hs)⟩
  | .some r body =>
    idx.knownProof x (.some r body) <|>
    (idx.adj r x).findSome? fun y =>
      match idx.edgeProof r x y, isTriggeredProof idx y body with
      | some ⟨he⟩, some ⟨hb⟩ => some ⟨fun i env hs => ⟨env y, he i env hs, hb i env hs⟩⟩
      | _, _ => none
  | .dataSome dp d =>
    idx.knownProof x (.dataSome dp d) <|>
    (idx.dataEdgesByPropNode.getD (dp, x) []).findSome? fun ⟨(r, y, v), hmem⟩ =>
      if hr : r = dp ∧ y = x then
        if hlit : d = .datatype literalDatatype then
          some ⟨fun i _ hs => ⟨i.embedValue v, hr.2 ▸ hr.1 ▸ hs.dataEdges r y v hmem,
            hlit ▸ i.literalDatatypeExt _⟩⟩
        else match compile d with
          | none => none
          | some comp =>
            if hok : comp.holds v = true then
              some ⟨fun i _ hs => ⟨i.embedValue v, hr.2 ▸ hr.1 ▸ hs.dataEdges r y v hmem,
                (comp.holds_iff i v).mp hok⟩⟩
            else none
      else none
  | c => idx.knownProof x c

private def hierarchy (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) := Id.run do
  let mut added : Std.HashSet (OrientedRole × Nat × Nat) := {}
  let mut items : List { e : OrientedRole × Nat × Nat // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holdsOriented i e.1 (env e.2.1) (env e.2.2) } := []
  for ⟨(r, t), h⟩ in p.rules.attach do
    for (u, v) in idx.eidx.edgesByRole.getD r.1 [] do
      let x := if r.2 then v else u
      let y := if r.2 then u else v
      if !idx.fastEdge t x y && !added.contains (t, x, y) then
        if let some ⟨he⟩ := idx.edgeProof r x y then
          added := added.insert (t, x, y)
          items := ⟨(t, x, y), fun i env hm hs => hm.rules (r, t) h (env x) (env y) (he i env hs)⟩ :: items
  if items.isEmpty then return none else return some (addManyEdges items)

private def walkIdxTargetsProof {s : Branch} (idx : BranchIndex s) (x : Nat) :
    (rs : List OrientedRole) →
    List { y : Nat // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      s.Realizes i env → objPath i rs (env x) (env y) }
  | [] => [⟨x, fun _ _ _ => rfl⟩]
  | r :: rs =>
    (idx.adj r x).flatMap fun y =>
      match idx.edgeProof r x y with
      | none => []
      | some ⟨he⟩ =>
        (walkIdxTargetsProof idx y rs).map fun ⟨z, hz⟩ =>
          ⟨z, fun i env hs => ⟨env y, he i env hs, hz i env hs⟩⟩

def chains (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) := Id.run do
  let mut added : Std.HashSet (IRI × Nat × Nat) := {}
  let mut items : List { e : OrientedRole × Nat × Nat // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holdsOriented i e.1 (env e.2.1) (env e.2.2) } := []
  for ⟨c, hc⟩ in p.chains.attach do
    match hbody : c.body with
    | [] =>
      for x in idx.nodes do
        if !idx.eidx.edgeMap.contains (c.head, x, x) && !added.contains (c.head, x, x) then
          added := added.insert (c.head, x, x)
          items := ⟨((c.head, false), x, x), fun _ env hm _ =>
            hm.chains c hc (env x) (env x) (by rw [hbody]; rfl)⟩ :: items
    | r0 :: rs =>
      for (u, v) in idx.eidx.edgesByRole.getD r0.1 [] do
        let x := if r0.2 then v else u
        let mid := if r0.2 then u else v
        if let some ⟨h0⟩ := idx.edgeProof r0 x mid then
          for ⟨y, hy⟩ in walkIdxTargetsProof idx mid rs do
            if !idx.eidx.edgeMap.contains (c.head, x, y) && !added.contains (c.head, x, y) then
              added := added.insert (c.head, x, y)
              items := ⟨((c.head, false), x, y), fun i env hm hs =>
                hm.chains c hc (env x) (env y) (by rw [hbody]; exact ⟨env mid, h0 i env hs, hy i env hs⟩)⟩ :: items
  if items.isEmpty then return none else return some (addManyEdges items)

def collectConjLeaves (c : Concept) :
    List { d : Concept // ∀ (i : Interpretation datatypeMap) (w : i.Object), holds i w c → holds i w d } :=
  match c with
  | .conj a b =>
    (collectConjLeaves a).map (fun ⟨d, hd⟩ => ⟨d, fun i w h => hd i w h.1⟩) ++
    (collectConjLeaves b).map (fun ⟨d, hd⟩ => ⟨d, fun i w h => hd i w h.2⟩)
  | .top => []
  | other => [⟨other, fun _ _ h => h⟩]

private abbrev LabelStep (p : Problem) (s : Branch) :=
  { t : Transition p s // ∀ b ∈ t.branches, b.edges = s.edges ∧ s.labels <:+ b.labels }

private def addManySame {p : Problem} {s : Branch}
    (items : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 }) :
    LabelStep p s :=
  ⟨addMany items, fun b hb => by
    simp only [addMany, deterministic, List.mem_singleton] at hb
    subst hb
    exact ⟨rfl, ⟨_, rfl⟩⟩⟩

private def isBinaryNominalDisj (a b : Concept) : Bool :=
  match a, b with
  | .nom (.named _) true, .nom (.named _) true => true
  | _, _ => false

private def isAtomicBranchConcept : Concept → Bool
  | .nom (.named _) true => true
  | _ => false

private def findNamedNode (s : Branch) (an : IRI) : Option { y : Nat // (an, y) ∈ s.noms } :=
  s.noms.attach.findSome? fun ⟨(nm, y), hn⟩ =>
    if h : nm = an then some ⟨y, h ▸ hn⟩ else none

private def rightSemanticBranch (s : Branch) (x : Nat) (a b : Concept) : Branch :=
  if isAtomicBranchConcept a then
    let r0 := (s.add x b).add x a.dual
    match a with
    | .nom (.named an) true =>
      match findNamedNode s an with
      | some ⟨y, _⟩ => { r0 with unequal := (x, y) :: r0.unequal }
      | none => r0
    | _ => r0
  else
    s.add x b

private theorem rightSemanticBranch_edges (s : Branch) (x : Nat) (a b : Concept) :
    (rightSemanticBranch s x a b).edges = s.edges := by
  unfold rightSemanticBranch
  split
  · split
    · split <;> simp [Branch.add_edges_eq]
    · simp [Branch.add_edges_eq]
  · exact Branch.add_edges_eq ..

private theorem rightSemanticBranch_labels (s : Branch) (x : Nat) (a b : Concept) :
    (rightSemanticBranch s x a b).labels =
      if isAtomicBranchConcept a then ((s.add x b).add x a.dual).labels else (s.add x b).labels := by
  unfold rightSemanticBranch
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

private theorem rightSemanticBranch_realizes {s : Branch} {i : Interpretation datatypeMap}
    {env : Nat → i.Object} {x : Nat} {a b : Concept}
    (hs : s.Realizes i env) (hna : ¬ holds i (env x) a) (hb : holds i (env x) b) :
    (rightSemanticBranch s x a b).Realizes i env := by
  unfold rightSemanticBranch
  split
  · have hr0 : ((s.add x b).add x a.dual).Realizes i env :=
      Branch.add_realizes (Branch.add_realizes hs hb) ((holds_dual i (env x) a).mpr hna)
    split
    · rename_i an _
      split
      · rename_i y hy _
        refine ⟨hr0.labels, hr0.edges, hr0.negEdges, ?_, hr0.noms, hr0.anons, hr0.dataEdges,
          hr0.negDataEdges, hr0.dataConstraints⟩
        intro u v huv
        rcases List.mem_cons.mp huv with heq | huv
        · cases heq
          intro hxy
          exact hna (hxy.trans (hs.noms an y hy))
        · exact hr0.unequal u v huv
      · exact hr0
    · exact hr0
  · exact Branch.add_realizes hs hb

private def selectSemantic {p : Problem} {s : Branch} (x : Nat) (a b : Concept)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env x) a ∨ holds i (env x) b) : Transition p s :=
  ⟨[s.add x a, rightSemanticBranch s x a b], fun ⟨i, hm, env, hs⟩ => by
    classical
    rcases Classical.em (holds i (env x) a) with ha | hna
    · exact ⟨s.add x a, by simp, i, hm, env, Branch.add_realizes hs ha⟩
    · have hb := (h i env hm hs).resolve_left hna
      exact ⟨rightSemanticBranch s x a b, by simp, i, hm, env,
        rightSemanticBranch_realizes hs hna hb⟩⟩

private def selectSame {p : Problem} {s : Branch} (x : Nat) (a b : Concept)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env x) a ∨ holds i (env x) b) :
    LabelStep p s :=
  ⟨select x a b h, fun u hu => by
    simp only [select, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> constructor
    · exact Branch.add_edges_eq ..
    · unfold Branch.add; split <;> simp
    · exact Branch.add_edges_eq ..
    · unfold Branch.add; split <;> simp⟩

private def selectSemanticSame {p : Problem} {s : Branch} (x : Nat) (a b : Concept)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env x) a ∨ holds i (env x) b) :
    LabelStep p s :=
  ⟨selectSemantic x a b h, fun u hu => by
    simp only [selectSemantic, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> constructor
    · exact Branch.add_edges_eq ..
    · unfold Branch.add; split <;> simp
    · exact rightSemanticBranch_edges ..
    · rw [rightSemanticBranch_labels]
      have hsuf : ∀ (t : Branch) (c : Concept), t.labels <:+ (t.add x c).labels := by
        intro t c; unfold Branch.add; split <;> simp
      split
      · exact (hsuf s b).trans (hsuf (s.add x b) a.dual)
      · exact hsuf s b⟩

private def localLabels (p : Problem) (s : Branch) (idx : BranchIndex s) :
    Option (LabelStep p s) := Id.run do
  let mut added : Std.HashSet (Nat × Concept) := {}
  let mut items : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  for ⟨(x, c), h⟩ in s.labels.attach do
    match hc : c with
    | .conj a b =>
      for ⟨d, hd⟩ in collectConjLeaves (.conj a b) do
        if !idx.fastKnown x d && !added.contains (x, d) then
          added := added.insert (x, d)
          items := ⟨(x, d), fun i env _ hs => hd i (env x) (hs.labels x (.conj a b) (hc ▸ h))⟩ :: items
    | .all r body =>
      for y in idx.adj r x do
        if !idx.fastKnown y body && !added.contains (y, body) then
          if let some ⟨he⟩ := idx.edgeProof r x y then
            added := added.insert (y, body)
            items := ⟨(y, body), fun i env _ hs => hs.labels x (.all r body) (hc ▸ h) (env y) (he i env hs)⟩ :: items
    | _ => pure ()
  if items.isEmpty then return none else return some (addManySame items)

/-- Data-domain absorption. `DataPropertyDomain(dp, D)` normalizes to `∃dp.Literal ⊑ D`.
    A positive data requirement on `dp` already makes `∃dp.Literal` hold, so `D` is added
    before any data edge exists instead of splitting `¬∃dp.Literal ⊔ D` at every node. -/
private def dataDomainStep (p : Problem) (s : Branch) : Option (LabelStep p s) := Id.run do
  let doms := p.tbox.attach.filter fun ⟨q, _⟩ => match q.sub with
    | .dataSome _ (.datatype t) => t == literalDatatype
    | _ => false
  if doms.isEmpty then return none
  let mut added : Std.HashSet (Nat × Concept) := {}
  let mut items : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  for ⟨(x, c), hmem⟩ in s.labels.attach do
    match c, hmem with
    | .dataSome dp d, hmem =>
      for ⟨q, hq⟩ in doms do
        if hsub : q.sub = .dataSome dp (.datatype literalDatatype) then
          if !s.known x q.sup && !added.contains (x, q.sup) then
            added := added.insert (x, q.sup)
            items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (by
              rw [hsub]
              obtain ⟨y, hy, _⟩ := hs.labels x (.dataSome dp d) hmem
              exact ⟨y, hy, i.literalDatatypeExt y⟩)⟩ :: items
    | .dataValue dp l true, hmem =>
      for ⟨q, hq⟩ in doms do
        if hsub : q.sub = .dataSome dp (.datatype literalDatatype) then
          if !s.known x q.sup && !added.contains (x, q.sup) then
            added := added.insert (x, q.sup)
            items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (by
              rw [hsub]
              exact ⟨i.literalValue l, hs.labels x (.dataValue dp l true) hmem,
                i.literalDatatypeExt _⟩)⟩ :: items
    | _, _ => pure ()
  if items.isEmpty then return none else return some (addManySame items)

private def deterministicGCI (p : Problem) (st : StaticIndex p) (s : Branch) (idx : BranchIndex s)
    (absorb : Bool := false) :
    Option (LabelStep p s) := Id.run do
  let mut added : Std.HashSet (Nat × Concept) := {}
  let mut items : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  if absorb then
    for ⟨(q, r, body), hq, hsub, hsup⟩ in st.topAllGCIs do
      for (u, v) in idx.eidx.edgesByRole.getD r.1 [] do
        let x := if r.2 then v else u
        let y := if r.2 then u else v
        if !idx.fastKnown y body && !added.contains (y, body) then
          if let some ⟨he⟩ := idx.edgeProof r x y then
            added := added.insert (y, body)
            items := ⟨(y, body), fun i env hm hs => by
              have hAll := hm.tbox q hq (env x) (hsub ▸ trivial)
              rw [hsup] at hAll
              exact hAll (env y) (he i env hs)⟩ :: items
    for ⟨(q, n, r, _body), hq, hsub, _hsup⟩ in st.topMaxGCIs do
      for x in idx.eidx.roleSources.getD r [] do
        if !idx.fastKnown x q.sup && !added.contains (x, q.sup) then
          if (idx.adj r x).length ≥ n + 1 then
            added := added.insert (x, q.sup)
            items := ⟨(x, q.sup), fun i env hm _ => hm.tbox q hq (env x) (hsub ▸ trivial)⟩ :: items
    for ⟨q, hq, hsub⟩ in st.topOtherGCIs do
      let hasSup := idx.labels.knownNodes q.sup
      for x in idx.nodes do
        if !hasSup x && !added.contains (x, q.sup) then
          added := added.insert (x, q.sup)
          items := ⟨(x, q.sup), fun i env hm _ => hm.tbox q hq (env x) (hsub ▸ trivial)⟩ :: items
    for (cls, cands) in idx.classNodes do
      for ⟨q, hq⟩ in st.classGCIs.getD cls [] do
        let hasSup := idx.labels.knownNodes q.sup
        for x in cands do
          if !hasSup x && !added.contains (x, q.sup) then
            if let some ⟨ht⟩ := isTriggeredProof idx x q.sub then
              added := added.insert (x, q.sup)
              items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: items
    for (r, cands) in idx.eidx.roleSources do
      for ⟨q, hq⟩ in st.roleGCIs.getD r [] do
        let hasSup := idx.labels.knownNodes q.sup
        for x in cands do
          if !hasSup x && !added.contains (x, q.sup) then
            if let some ⟨ht⟩ := isTriggeredProof idx x q.sub then
              added := added.insert (x, q.sup)
              items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: items
    for (r, cands) in idx.someLabelNodes do
      for ⟨q, hq⟩ in st.roleGCIs.getD r [] do
        let hasSup := idx.labels.knownNodes q.sup
        for x in cands do
          if !hasSup x && !added.contains (x, q.sup) then
            if let some ⟨ht⟩ := isTriggeredProof idx x q.sub then
              added := added.insert (x, q.sup)
              items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: items
    for (k, cands) in idx.nomNodes do
      for ⟨q, hq⟩ in st.nomGCIs.getD k [] do
        let hasSup := idx.labels.knownNodes q.sup
        for x in cands do
          if !hasSup x && !added.contains (x, q.sup) then
            if let some ⟨ht⟩ := isTriggeredProof idx x q.sub then
              added := added.insert (x, q.sup)
              items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: items
    for (dp, cands) in idx.dataTouchNodes do
      for ⟨q, hq⟩ in st.dataGCIs.getD dp [] do
        let hasSup := idx.labels.knownNodes q.sup
        for x in cands do
          if !hasSup x && !added.contains (x, q.sup) then
            if let some ⟨ht⟩ := isTriggeredProof idx x q.sub then
              added := added.insert (x, q.sup)
              items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: items
    for ⟨q, hq⟩ in st.unanchoredGCIs do
      let hasSup := idx.labels.knownNodes q.sup
      for x in idx.nodes do
        if !hasSup x && !added.contains (x, q.sup) then
          if let some ⟨ht⟩ := isTriggeredProof idx x q.sub then
            added := added.insert (x, q.sup)
            items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: items
    -- Deterministic contrapositive (modus tollens) on complex-LHS GCIs: `x ⊢ ¬C` & `sub ⊑ C` ⇒ `x ⊢ sub.dual`
    for (cls, cands) in idx.negClassNodes do
      for ⟨q, hq⟩ in st.tboxBySup.getD (.lit cls true) [] do
        match q.sub with
        | .lit _ true => continue
        | _ =>
          for x in cands do
            if !idx.fastKnown x q.sub.dual && !added.contains (x, q.sub.dual) then
              if let some ⟨hneg⟩ := idx.knownProof x q.sup.dual then
                added := added.insert (x, q.sub.dual)
                items := ⟨(x, q.sub.dual), fun i env hm hs =>
                  (holds_dual i (env x) q.sub).mpr fun hsub =>
                    (holds_dual i (env x) q.sup).mp (hneg i env hs) (hm.tbox q hq (env x) hsub)⟩ :: items
  else
    for ⟨q, hq⟩ in p.tbox.attach do
      for x in idx.nodes do
        if !idx.fastKnown x q.sup && !added.contains (x, q.sup) then
          if hp : (q.sub.triggeringPremises (s.known x) false).isSome then
            let support := (q.sub.triggeringPremises (s.known x) false).get hp
            added := added.insert (x, q.sup)
            items := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x)
              (support.property.2 i (env x) (fun c hc => Branch.known_sound hs (support.property.1 c hc)))⟩ :: items
  if items.isEmpty then return none else return some (addManySame items)

/-- `x` is the node of a named individual `{a}`: the nominal disjunct is already satisfied
    (`Branch.noms`), so the disjunction need not be split. -/
def nomSatisfied (s : Branch) (x : Nat) : Concept → Bool
  | .nom (.named a) true => s.noms.contains (a, x)
  | .disj a b => nomSatisfied s x a || nomSatisfied s x b
  | _ => false

private def disjAlreadyKnown {s : Branch} (idx : BranchIndex s) (x : Nat) : Concept → Bool
  | .disj a b => idx.fastKnown x (.disj a b) || disjAlreadyKnown idx x a || disjAlreadyKnown idx x b
  | c => idx.fastKnown x c || nomSatisfied s x c

private def disjAlreadyKnownSmall (s : Branch) (x : Nat) : Concept → Bool
  | .disj a b => s.known x (.disj a b) || disjAlreadyKnownSmall s x a || disjAlreadyKnownSmall s x b
  | c => s.known x c || nomSatisfied s x c

/-- `c` cannot hold at node `x` because every nominal `{a}` in it names an individual bound
    to a node recorded as unequal to `x` (`{a}` at `x` would make the two nodes equal). Used by
    unit propagation over `ObjectOneOf` disjunctions. -/
def nomRefuted (s : Branch) (x : Nat) : (c : Concept) →
    Option { _u : Unit // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      s.Realizes i env → ¬ holds i (env x) c }
  | .nom (.named an) true =>
    s.noms.attach.findSome? fun ⟨(b, y), hn⟩ =>
      if hab : an = b then
        s.unequal.attach.findSome? fun ⟨(u, v), hu⟩ =>
          if h1 : u = x ∧ v = y then
            some ⟨(), fun i env hs hx => by
              subst hab; obtain ⟨rfl, rfl⟩ := h1
              exact hs.unequal u v hu (hx.trans (hs.noms an v hn).symm)⟩
          else if h2 : u = y ∧ v = x then
            some ⟨(), fun i env hs hx => by
              subst hab; obtain ⟨rfl, rfl⟩ := h2
              exact hs.unequal u v hu ((hs.noms an u hn).trans hx.symm)⟩
          else none
      else none
  | .disj c₁ c₂ => do
    let ⟨_, h₁⟩ ← nomRefuted s x c₁
    let ⟨_, h₂⟩ ← nomRefuted s x c₂
    some ⟨(), fun i env hs h => h.elim (h₁ i env hs) (h₂ i env hs)⟩
  | _ => none

def disjunctions (p : Problem) (st : StaticIndex p) (s : Branch) (idx : BranchIndex s) :
    Option (LabelStep p s) := Id.run do
  let mut added : Std.HashSet (Nat × Concept) := {}
  let mut unitItems : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  let refutesLit (x : Nat) (cls : IRI) :
      Option { _u : Unit // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
        p.Models i → s.Realizes i env → ¬ holds i (env x) (.lit cls true) } :=
    (st.disjMap.getD cls []).findSome? fun ⟨(other, q), hq⟩ =>
      match idx.knownProof x (.lit other true) with
      | some ⟨hkn⟩ =>
        if hsup : q.sup = .bottom then
          if hsub1 : q.sub = .conj (.lit cls true) (.lit other true) then
            some ⟨(), fun i env hm hs hcls => by
              have hbot := hm.tbox q hq (env x) (hsub1 ▸ ⟨hcls, hkn i env hs⟩)
              rw [hsup] at hbot; exact hbot⟩
          else if hsub2 : q.sub = .conj (.lit other true) (.lit cls true) then
            some ⟨(), fun i env hm hs hcls => by
              have hbot := hm.tbox q hq (env x) (hsub2 ▸ ⟨hkn i env hs, hcls⟩)
              rw [hsup] at hbot; exact hbot⟩
          else none
        else none
      | none => none
  for ⟨(x, c), h⟩ in s.labels.attach do
    match hc : c with
    | .disj a b =>
      if disjAlreadyKnown idx x a || disjAlreadyKnown idx x b then continue
      match idx.knownProof x a.dual with
      | some ⟨ha⟩ =>
        if !added.contains (x, b) then
          added := added.insert (x, b)
          unitItems := ⟨(x, b), fun i env _ hs =>
            (hs.labels x (.disj a b) (hc ▸ h)).resolve_left
              ((holds_dual i (env x) a).mp (ha i env hs))⟩ :: unitItems
      | none =>
        match idx.knownProof x b.dual with
        | some ⟨hb⟩ =>
          if !added.contains (x, a) then
            added := added.insert (x, a)
            unitItems := ⟨(x, a), fun i env _ hs =>
              (hs.labels x (.disj a b) (hc ▸ h)).resolve_right
                ((holds_dual i (env x) b).mp (hb i env hs))⟩ :: unitItems
        | none =>
          if let some ⟨_, hnotA⟩ := nomRefuted s x a then
            if !added.contains (x, b) then
              added := added.insert (x, b)
              unitItems := ⟨(x, b), fun i env _ hs =>
                (hs.labels x (.disj a b) (hc ▸ h)).resolve_left (hnotA i env hs)⟩ :: unitItems
            continue
          if let some ⟨_, hnotB⟩ := nomRefuted s x b then
            if !added.contains (x, a) then
              added := added.insert (x, a)
              unitItems := ⟨(x, a), fun i env _ hs =>
                (hs.labels x (.disj a b) (hc ▸ h)).resolve_right (hnotB i env hs)⟩ :: unitItems
            continue
          match haLit : a, hbLit : b with
          | .lit clsA true, _ =>
            if let some ⟨_, hnotA⟩ := refutesLit x clsA then
              if !added.contains (x, b) then
                added := added.insert (x, b)
                unitItems := ⟨(x, b), fun i env hm hs =>
                  (hs.labels x (.disj a b) (hc ▸ h)).resolve_left (haLit ▸ hnotA i env hm hs)⟩ :: unitItems
            else match hbLit2 : b with
            | .lit clsB true =>
              if let some ⟨_, hnotB⟩ := refutesLit x clsB then
                if !added.contains (x, a) then
                  added := added.insert (x, a)
                  unitItems := ⟨(x, a), fun i env hm hs =>
                    (hs.labels x (.disj a b) (hc ▸ h)).resolve_right (hbLit2 ▸ hnotB i env hm hs)⟩ :: unitItems
            | _ => pure ()
          | _, .lit clsB true =>
            if let some ⟨_, hnotB⟩ := refutesLit x clsB then
              if !added.contains (x, a) then
                added := added.insert (x, a)
                unitItems := ⟨(x, a), fun i env hm hs =>
                  (hs.labels x (.disj a b) (hc ▸ h)).resolve_right (hbLit ▸ hnotB i env hm hs)⟩ :: unitItems
          | _, _ => pure ()
    | _ => pure ()
  if !unitItems.isEmpty then
    return some (addManySame unitItems)
  let pick (onlyBinNom : Bool) : Option (LabelStep p s) :=
    s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
      match c with
      | .disj a b =>
        if disjAlreadyKnown idx x a || disjAlreadyKnown idx x b then none
        else if onlyBinNom && !isBinaryNominalDisj a b then none
        else some (selectSemanticSame x a b fun _ _ _ hs => hs.labels x (.disj a b) h)
      | _ => none
  return pick true <|> pick false

private def splitClass {p : Problem} {s : Branch} (x : Nat) (a : Concept) : Transition p s :=
  select x a a.dual fun i env _ _ => by
    classical
    rcases Classical.em (holds i (env x) a) with h | h
    · exact Or.inl h
    · exact Or.inr ((holds_dual i (env x) a).mpr h)

private def splitClassSame {p : Problem} {s : Branch} (x : Nat) (a : Concept) :
    LabelStep p s :=
  selectSame x a a.dual fun i env _ _ => by
    classical
    rcases Classical.em (holds i (env x) a) with h | h
    · exact Or.inl h
    · exact Or.inr ((holds_dual i (env x) a).mpr h)

private def undecidedGCI (p : Problem) (s : Branch) (idx : BranchIndex s)
    (deferAbsorbed : Bool := false) :
    Option (LabelStep p s) :=
  p.tbox.attach.findSome? fun ⟨q, hq⟩ =>
    if deferAbsorbed && (q.sub.isDeferrable || q.sub.absorptionPremises.isSome || q.sub.nominalGuard?.isSome) then none
    else idx.nodes.findSome? fun x =>
      if idx.fastKnown x q.sup || idx.fastKnown x q.sub.dual then none
      else some (selectSame x q.sub.dual q.sup (fun i env hm _ => by
        classical
        rcases Classical.em (holds i (env x) q.sub) with ha | ha
        · exact Or.inr (hm.tbox q hq (env x) ha)
        · exact Or.inl ((holds_dual i (env x) q.sub).mpr ha)))

def undecidedGCIFallback (p : Problem) (s : Branch) (nodes : List Nat) :
    Option (Transition p s) :=
  nodes.findSome? fun x => p.tbox.attach.findSome? fun ⟨q, hq⟩ =>
    if s.known x q.sup || s.known x q.sub.dual then none
    else
      match hng : q.sub.nominalGuard? with
      | some (inds, rest) =>
        let matched : Option { a : Individual // a ∈ inds ∧ s.known x (.nom a true) = true } :=
          inds.attach.findSome? fun ⟨a, ha⟩ =>
            if hnom : s.known x (.nom a true) then some ⟨a, ha, hnom⟩ else none
        match matched with
        | some ⟨a, ha, hnom⟩ =>
          if s.known x rest.dual then none
          else some (select x rest.dual q.sup (fun i env hm hs => by
            classical
            rcases Classical.em (holds i (env x) rest) with hr | hr
            · exact Or.inr (hm.tbox q hq (env x)
                (Concept.nominalGuard?_sound hng i (env x) ha (Branch.known_sound hs hnom) hr))
            · exact Or.inl ((holds_dual i (env x) rest).mpr hr)))
        | none =>
          some (select x q.sub.dual q.sup (fun i env hm _ => by
            classical
            rcases Classical.em (holds i (env x) q.sub) with ha | ha
            · exact Or.inr (hm.tbox q hq (env x) ha)
            · exact Or.inl ((holds_dual i (env x) q.sub).mpr ha)))
      | none =>
        some (select x q.sub.dual q.sup (fun i env hm _ => by
          classical
          rcases Classical.em (holds i (env x) q.sub) with ha | ha
          · exact Or.inr (hm.tbox q hq (env x) ha)
          · exact Or.inl ((holds_dual i (env x) q.sub).mpr ha)))

/-- Case split on one TBox inclusion `q₀` at node `x` when the branch has not decided it there:
    every model satisfies `¬sub ⊔ sup` at every object. Used to repair the inclusion that a
    branch's extracted model violates. -/
def gciSplitAt (p : Problem) (s : Branch) (x : Nat) (q₀ : Inclusion) : Option (Transition p s) :=
  p.tbox.attach.findSome? fun ⟨q, hq⟩ =>
    if q == q₀ && !(s.known x q.sup || s.known x q.sub.dual) then
      some (select x q.sub.dual q.sup (fun i env hm _ => by
        classical
        rcases Classical.em (holds i (env x) q.sub) with ha | ha
        · exact Or.inr (hm.tbox q hq (env x) ha)
        · exact Or.inl ((holds_dual i (env x) q.sub).mpr ha)))
    else none

private def qualifiers (p : Problem) (s : Branch) (idx : BranchIndex s) :
    Option (LabelStep p s) :=
  s.labels.findSome? fun (x, c) =>
    match c with
    | .max _ r body =>
      (idx.adj r x).findSome? fun y =>
        if !(idx.fastKnown y body || idx.fastKnown y body.dual) then
          some (splitClassSame y body)
        else none
    | _ => none

private def mergeChoices {p : Problem} {s : Branch} {x n : Nat} {r : OrientedRole} {c : Concept}
    (label : (x, .max n r c) ∈ s.labels) (nodes : List Nat)
    (hlen : nodes.length = n + 1) (hn : nodes.Nodup)
    (qualified : ∀ y ∈ nodes, s.edge r x y = true ∧ s.known y c = true) :
    Transition p s :=
  let pairs := (distinctPairs nodes).filter fun (a, b) => decide (a < b)
  ⟨pairs.map (fun (a, b) => s.merge a b), fun hs => by
    obtain ⟨i, hm, env, h⟩ := hs
    have he (y : Nat) (hy : y ∈ nodes) : holdsOriented i r (env x) (env y) ∧ holds i (env y) c :=
      ⟨Branch.edge_sound h (qualified y hy).1, Branch.known_sound h (qualified y hy).2⟩
    obtain ⟨a, ha, b, hb, hab, heq⟩ :=
      exists_equal_witnesses hlen hn he (h.labels x (.max n r c) label)
    have takePair (a b : Nat) (ha : a ∈ nodes) (hb : b ∈ nodes) (hlt : a < b)
        (he : env a = env b) : ∃ t ∈ pairs.map (fun (a, b) => s.merge a b), t.Sat p := by
      have hp : (a, b) ∈ pairs := List.mem_filter.mpr
        ⟨mem_distinctPairs.mpr ⟨ha, hb, Nat.ne_of_lt hlt⟩, decide_eq_true hlt⟩
      exact ⟨s.merge a b, List.mem_map.mpr ⟨(a, b), hp, rfl⟩, i, hm, env,
        Branch.merge_realizes h he⟩
    exact (Nat.lt_or_gt_of_ne hab).elim (fun hlt => takePair a b ha hb hlt heq)
      (fun hlt => takePair b a hb ha hlt heq.symm)⟩

private def upperBounds (p : Problem) (s : Branch) (idx : BranchIndex s) : Option (Transition p s) :=
  s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    match c with
    | .max n r body =>
      let adjQual := (idx.adj r x).filter fun y => idx.fastKnown y body
      if adjQual.length < n + 1 then none
      else
        let qualified := s.nodes.filter fun y => s.edge r x y && s.known y body
        if hn : n + 1 ≤ qualified.length then
          let ys := qualified.take (n + 1)
          some (mergeChoices h ys (List.length_take_of_le hn)
            ((List.take_sublist ..).nodup (List.filter_sublist.nodup s.nodes_nodup))
            (fun _ hy => Bool.and_eq_true_iff.mp ((List.mem_filter.mp (List.mem_of_mem_take hy)).2)))
        else none
    | _ => none

def witnesses (p : Problem) (s : Branch) (idx : BranchIndex s) (maxNodes : Nat) :
    Option (Transition p s) := Id.run do
  let budget := if maxNodes ≥ idx.nodes.length then maxNodes - idx.nodes.length else 0
  let mut someItems : List { item : Nat × OrientedRole × Concept // (item.1, .some item.2.1 item.2.2) ∈ s.labels } := []
  let mut seenSome : Std.HashSet (Nat × Concept) := {}
  for ⟨(x, c), h⟩ in s.labels.attach do
    if idx.expandedSet.contains (x, c) then continue
    match hc : c with
    | .some r body =>
      if !(idx.adj r x).any (fun y => idx.fastKnown y body) && !seenSome.contains (x, c) then
        if someItems.length < max 1 budget then
          seenSome := seenSome.insert (x, c)
          someItems := ⟨(x, r, body), hc ▸ h⟩ :: someItems
    | _ => pure ()
  if !someItems.isEmpty then
    return some (allocateManySome someItems)
  return s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    if idx.expandedSet.contains (x, c) then none
    else match c with
    | .min (n + 1) r body =>
      if n + 1 > maxNodes then none else
      some (deterministic (s.allocate x r body (.min (n + 1) r body) (n + 1) true)
        fun ⟨i, hm, env, hs⟩ => by
          obtain ⟨values, hln, hnd, hq⟩ := hs.labels x (.min (n + 1) r body) h
          obtain ⟨env', hh⟩ := Branch.allocate_sound hs (mark := .min (n + 1) r body)
            (n + 1) true values hln (fun _ => hnd) hq (Branch.label_support h)
          exact ⟨i, hm, env', hh⟩)
    | _ => none

def nextSmall (p : Problem) (s : Branch) (maxNodes : Nat) (deferAbsorbed : Bool := false) :
    Option (Transition p s) :=
  let nodes := s.nodes
  inequalityClash p s <|>
  (s.labels.attach.findSome? fun ⟨⟨x, c⟩, h⟩ =>
    if hc : c = .bottom then
      some (close fun ⟨_, _, _, hs⟩ => by have he := hs.labels x c h; rw [hc] at he; exact he)
    else if hd : s.known x c.dual then
      some (close fun ⟨i, _, env, hs⟩ =>
        (holds_dual i (env x) c).mp (Branch.known_sound hs hd) (hs.labels x c h))
    else none) <|>
  (s.negEdges.attach.findSome? fun ⟨⟨r, x, y⟩, h⟩ =>
    if he : s.edge (r, false) x y then
      some (close fun ⟨_, _, _, hs⟩ => hs.negEdges r x y h (Branch.edge_sound hs he))
    else none) <|>
  dataClash p s <|> ((dataDomainStep p s).map Subtype.val) <|> nominalMerge p s <|> keyMerge p s <|> selfSteps p s <|>
  (p.chars.irreflexive.attach.findSome? fun ⟨r, hr⟩ =>
    nodes.findSome? fun x =>
      if he : s.edge (r, false) x x then
        some (close fun ⟨_, hm, _, hs⟩ => hm.irreflexive r hr _ (Branch.edge_sound hs he))
      else none) <|>
  (p.chars.asymmetric.attach.findSome? fun ⟨r, hr⟩ =>
    nodes.findSome? fun x => nodes.findSome? fun y =>
      if hxy : s.edge (r, false) x y then
        if hyx : s.edge (r, false) y x then
          some (close fun ⟨_, hm, _, hs⟩ =>
            hm.asymmetric r hr _ _ (Branch.edge_sound hs hxy) (Branch.edge_sound hs hyx))
        else none
      else none) <|>
  (p.chars.disjoint.attach.findSome? fun ⟨(r, t), hd⟩ =>
    nodes.findSome? fun x => nodes.findSome? fun y =>
      if hr : s.edge r x y then
        if ht : s.edge t x y then
          some (close fun ⟨_, hm, _, hs⟩ =>
            hm.disjoint (r, t) hd _ _ ⟨Branch.edge_sound hs hr, Branch.edge_sound hs ht⟩)
        else none
      else none) <|>
  (p.chars.reflexive.attach.findSome? fun ⟨r, hr⟩ =>
    nodes.findSome? fun x =>
      if s.edge (r, false) x x then none
      else some (addEdge (r, false) x x fun _ _ hm _ => hm.reflexive r hr _)) <|>
  (s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    match c with
    | .dataValue dp l true =>
      match hdl : decodeLiteral l with
      | none => none
      | some v =>
        if s.dataEdges.contains (dp, x, v) then none
        else some (deterministic (s.addDataEdge dp x v) fun ⟨i, hm, env, hs⟩ => by
          have hv : i.dataProperties dp (env x) (i.literalValue l) := hs.labels x (.dataValue dp l true) h
          rw [i.lexicalAgreement l v hdl] at hv
          exact ⟨i, hm, env, Branch.addDataEdge_realizes hs hv⟩)
    | .dataValue dp l false =>
      match hdl : decodeLiteral l with
      | none => none
      | some v =>
        if s.negDataEdges.contains (dp, x, v) then none
        else some (deterministic (s.addNegDataEdge dp x v) fun ⟨i, hm, env, hs⟩ => by
          have hv : ¬ i.dataProperties dp (env x) (i.literalValue l) := hs.labels x (.dataValue dp l false) h
          rw [i.lexicalAgreement l v hdl] at hv
          exact ⟨i, hm, env, Branch.addNegDataEdge_realizes hs hv⟩)
    | .dataAll dp d =>
      if s.dataConstraints.contains (x, dp, d) then none
      else some (deterministic (s.addDataConstraint x dp d) fun ⟨i, hm, env, hs⟩ =>
        ⟨i, hm, env, Branch.addDataConstraint_realizes hs (hs.labels x (.dataAll dp d) h)⟩)
    | _ => none) <|>
  (p.dataRanges.attach.findSome? fun ⟨⟨dp, d⟩, hdr⟩ =>
    nodes.findSome? fun x =>
      if s.dataConstraints.contains (x, dp, d) then none
      else some (deterministic (s.addDataConstraint x dp d) fun ⟨i, hm, env, hs⟩ =>
        ⟨i, hm, env, Branch.addDataConstraint_realizes hs (hm.dataRanges (dp, d) hdr (env x))⟩)) <|>
  (p.subData.attach.findSome? fun ⟨⟨r, t⟩, hrt⟩ =>
    s.dataEdges.attach.findSome? fun ⟨⟨dp, x, v⟩, he⟩ =>
      if h1 : dp = r then
        if s.dataEdges.contains (t, x, v) then none
        else some (deterministic (s.addDataEdge t x v) fun ⟨i, hm, env, hs⟩ =>
          ⟨i, hm, env, Branch.addDataEdge_realizes hs
            (hm.subData (r, t) hrt (env x) _ (h1 ▸ hs.dataEdges dp x v he))⟩)
      else none) <|>
  (p.subData.attach.findSome? fun ⟨⟨r, t⟩, hrt⟩ =>
    s.dataConstraints.attach.findSome? fun ⟨⟨x, dp, d⟩, hc⟩ =>
      if h1 : dp = t then
        if s.dataConstraints.contains (x, r, d) then none
        else some (deterministic (s.addDataConstraint x r d) fun ⟨i, hm, env, hs⟩ =>
          ⟨i, hm, env, Branch.addDataConstraint_realizes hs fun y hy =>
            hs.dataConstraints x dp d hc y (h1 ▸ hm.subData (r, t) hrt (env x) y hy)⟩)
      else none) <|>
  (s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    match c with
    | .conj a b =>
      if !s.known x a then some (add x a fun _ _ _ hs => (hs.labels x (.conj a b) h).1)
      else if !s.known x b then some (add x b fun _ _ _ hs => (hs.labels x (.conj a b) h).2)
      else none
    | .all r body =>
      nodes.findSome? fun y =>
        if he : s.edge r x y then
          if s.known y body then none
          else some (add y body fun _ env _ hs => hs.labels x (.all r body) h (env y) (Branch.edge_sound hs he))
        else none
    | _ => none) <|>
  (p.rules.attach.findSome? fun ⟨(r, t), h⟩ =>
    nodes.findSome? fun x => nodes.findSome? fun y =>
      if hs : s.edge r x y then
        if s.edge t x y then none
        else some (addEdge t x y fun _ env hm he => hm.rules (r, t) h (env x) (env y) (Branch.edge_sound he hs))
      else none) <|>
  (p.chains.attach.findSome? fun ⟨c, hc⟩ =>
    nodes.findSome? fun x =>
      (s.targets x c.body).attach.findSome? fun ⟨y, hy⟩ =>
        if s.edge (c.head, false) x y then none
        else some (addEdge (c.head, false) x y fun _ env hm hs =>
          hm.chains c hc (env x) (env y) (Branch.targets_sound hs hy))) <|>
  (nodes.findSome? fun x => p.tbox.attach.findSome? fun ⟨q, hq⟩ =>
    if s.known x q.sup then none
    else if deferAbsorbed then
      if ht : isTriggered s x q.sub then
        some (add x q.sup fun _ env hm hs => hm.tbox q hq (env x) (isTriggered_sound hs ht))
      else none
    else if hp : (q.sub.triggeringPremises (s.known x) false).isSome then
      let support := (q.sub.triggeringPremises (s.known x) false).get hp
      some (add x q.sup fun i env hm hs => hm.tbox q hq (env x)
        (support.property.2 i (env x) fun c hc => Branch.known_sound hs (support.property.1 c hc)))
    else none) <|>
  (s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    match c with
    | .disj a b =>
      if disjAlreadyKnownSmall s x a || disjAlreadyKnownSmall s x b then none
      else if ha : s.known x a.dual then
        some (add x b fun i env _ hs =>
          (hs.labels x (.disj a b) h).resolve_left ((holds_dual i (env x) a).mp (Branch.known_sound hs ha)))
      else if hb : s.known x b.dual then
        some (add x a fun i env _ hs =>
          (hs.labels x (.disj a b) h).resolve_right ((holds_dual i (env x) b).mp (Branch.known_sound hs hb)))
      else some (select x a b fun _ _ _ hs => hs.labels x (.disj a b) h)
    | _ => none) <|>
  (s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    match c with
    | .max n r body =>
      let qualified := s.nodes.filter fun y => s.edge r x y && s.known y body
      if hn : n + 1 ≤ qualified.length then
        let ys := qualified.take (n + 1)
        some (mergeChoices h ys (List.length_take_of_le hn)
          ((List.take_sublist ..).nodup (List.filter_sublist.nodup s.nodes_nodup))
          (fun _ hy => Bool.and_eq_true_iff.mp ((List.mem_filter.mp (List.mem_of_mem_take hy)).2)))
      else none
    | _ => none) <|>
  (s.labels.attach.findSome? fun ⟨(x, c), h⟩ =>
    if s.expanded.contains (x, c) then none
    else match c with
    | .some r body =>
      if nodes.any (fun y => s.edge r x y && s.known y body) then none
      else some (deterministic (s.allocate x r body (.some r body) 1 false)
        fun ⟨i, hm, env, hs⟩ => by
          obtain ⟨y, hy⟩ := hs.labels x (.some r body) h
          obtain ⟨env', hh⟩ := Branch.allocate_sound hs (mark := .some r body) 1 false [y] rfl
            (by simp) (by simpa) (Branch.label_support h)
          exact ⟨i, hm, env', hh⟩)
    | .min (n + 1) r body =>
      if n + 1 > maxNodes then none else
      some (deterministic (s.allocate x r body (.min (n + 1) r body) (n + 1) true)
        fun ⟨i, hm, env, hs⟩ => by
          obtain ⟨values, hln, hnd, hq⟩ := hs.labels x (.min (n + 1) r body) h
          obtain ⟨env', hh⟩ := Branch.allocate_sound hs (mark := .min (n + 1) r body)
            (n + 1) true values hln (fun _ => hnd) hq (Branch.label_support h)
          exact ⟨i, hm, env', hh⟩)
    | _ => none) <|>
  (s.labels.findSome? fun (x, c) =>
    match c with
    | .max _ r body =>
      nodes.findSome? fun y =>
        if s.edge r x y && !(s.known y body || s.known y body.dual) then some (splitClass y body)
        else none
    | _ => none) <|>
  (nodes.findSome? fun x => p.tbox.attach.findSome? fun ⟨q, hq⟩ =>
    if s.known x q.sup || s.known x q.sub.dual ||
        (deferAbsorbed && (q.sub.isDeferrable || q.sub.absorptionPremises.isSome || q.sub.nominalGuard?.isSome)) then none
    else some (select x q.sub.dual q.sup fun i env hm _ => by
      classical
      rcases Classical.em (holds i (env x) q.sub) with ha | ha
      · exact Or.inr (hm.tbox q hq (env x) ha)
      · exact Or.inl ((holds_dual i (env x) q.sub).mpr ha)))

def isSpecialConcept : Concept → Bool
  | .nom _ _ | .self _ _ | .dataSome _ _ | .dataAll _ _ | .dataValue _ _ _ | .dataMin _ _ _ | .dataMax _ _ _ => true
  | _ => false

private def disjAlreadyKnownStore {labels : List (Nat × Concept)} (st : LabelStore labels) (x : Nat) :
    Concept → Bool
  | .disj a b => st.fastKnown x (.disj a b) || disjAlreadyKnownStore st x a || disjAlreadyKnownStore st x b
  | c => st.fastKnown x c

structure DeltaCache (s : Branch) where
  labels : LabelStore s.labels
  eidx : EdgeIndex s.edges
  openDisjs : List (Nat × Concept × Concept)
  disjsByNode : Std.HashMap Nat (List (Concept × Concept))
  dirtyLabels : List (Nat × Concept)
  nodeCount : Nat

private def buildDeltaCache (s : Branch) (labels : LabelStore s.labels) (eidx : EdgeIndex s.edges)
    (nodeCount : Nat) : DeltaCache s := Id.run do
  let mut smallDisjs : List (Nat × Concept × Concept) := []
  let mut largeDisjs : List (Nat × Concept × Concept) := []
  let mut disjsByNode : Std.HashMap Nat (List (Concept × Concept)) := {}
  for (x, c) in s.labels do
    match c with
    | .disj a b =>
      if !disjAlreadyKnownStore labels x a && !disjAlreadyKnownStore labels x b &&
         !nomSatisfied s x a && !nomSatisfied s x b then
        if isBinaryNominalDisj a b then
          smallDisjs := (x, a, b) :: smallDisjs
        else
          largeDisjs := (x, a, b) :: largeDisjs
        disjsByNode := disjsByNode.insert x ((a, b) :: disjsByNode.getD x [])
    | _ => pure ()
  return { labels, eidx, openDisjs := smallDisjs.reverse ++ largeDisjs.reverse, disjsByNode, dirtyLabels := [], nodeCount }

private def isTriggeredDelta {s : Branch} (labels : LabelStore s.labels) (eidx : EdgeIndex s.edges)
    (x : Nat) : (c : Concept) →
    Option (PLift (∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      s.Realizes i env → holds i (env x) c))
  | .top => some ⟨fun _ _ _ => trivial⟩
  | .bottom => none
  | .lit a true => labels.knownProof x (.lit a true)
  | .nom a true => labels.knownProof x (.nom a true)
  | .self r true =>
    match labels.knownProof x (.self r true) with
    | some hp => some hp
    | none => (eidx.edgeProof r x x).map fun ⟨he⟩ => ⟨he⟩
  | .dataValue dp l true => labels.knownProof x (.dataValue dp l true)
  | .conj a b =>
    match isTriggeredDelta labels eidx x a, isTriggeredDelta labels eidx x b with
    | some ⟨ha⟩, some ⟨hb⟩ => some ⟨fun i env hs => ⟨ha i env hs, hb i env hs⟩⟩
    | _, _ => none
  | .disj a b =>
    match isTriggeredDelta labels eidx x a with
    | some ⟨ha⟩ => some ⟨fun i env hs => Or.inl (ha i env hs)⟩
    | none => (isTriggeredDelta labels eidx x b).map fun ⟨hb⟩ => ⟨fun i env hs => Or.inr (hb i env hs)⟩
  | .some r body =>
    labels.knownProof x (.some r body) <|>
    (eidx.adj r x).findSome? fun y =>
      match eidx.edgeProof r x y, isTriggeredDelta labels eidx y body with
      | some ⟨he⟩, some ⟨hb⟩ => some ⟨fun i env hs => ⟨env y, he i env hs, hb i env hs⟩⟩
      | _, _ => none
  | c => labels.knownProof x c

private theorem Branch.mem_add_of_mem {s : Branch} {x : Nat} {c : Concept} {xc : Nat × Concept}
    (h : xc ∈ s.labels) : xc ∈ (s.add x c).labels := by
  unfold Branch.add
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

private theorem Branch.mem_add_self {s : Branch} {x : Nat} {c : Concept} (hne : c ≠ .top) :
    (x, c) ∈ (s.add x c).labels := by
  unfold Branch.add
  split
  · rename_i hk
    cases c with
    | top => exact (hne rfl).elim
    | _ => exact List.contains_iff_mem.mp hk
  · exact List.mem_cons_self ..

inductive DeltaStep (p : Problem) (s : Branch) where
  | closed (t : Transition p s)
  | pushed1 (t : Transition p s) (child : Branch) (added : List (Nat × Concept))
      (hBr : t.branches = [child])
      (hOld : ∀ xc ∈ s.labels, xc ∈ child.labels)
      (hAdded : ∀ xc ∈ added, xc ∈ child.labels)
      (hEdges : child.edges = s.edges)
      (openDisjs' : List (Nat × Concept × Concept))
  | pushed2 (t : Transition p s) (left right : Branch) (addedL addedR : List (Nat × Concept))
      (hBr : t.branches = [left, right])
      (hOldL : ∀ xc ∈ s.labels, xc ∈ left.labels)
      (hAddedL : ∀ xc ∈ addedL, xc ∈ left.labels)
      (hEdgesL : left.edges = s.edges)
      (hOldR : ∀ xc ∈ s.labels, xc ∈ right.labels)
      (hAddedR : ∀ xc ∈ addedR, xc ∈ right.labels)
      (hEdgesR : right.edges = s.edges)
      (openDisjs' : List (Nat × Concept × Concept))
  | fallback

private def addManyDelta {p : Problem} {s : Branch}
    (items : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 })
    (openDisjs' : List (Nat × Concept × Concept)) : DeltaStep p s :=
  .pushed1 (addMany items) { s with labels := items.map Subtype.val ++ s.labels }
    (items.map Subtype.val) rfl
    (fun _ hx => List.mem_append_right _ hx)
    (fun _ hx => List.mem_append_left _ hx)
    rfl openDisjs'

private def selectDelta {p : Problem} {s : Branch} (x : Nat) (a b : Concept)
    (ha : a ≠ .top) (hb : b ≠ .top) (had : a.dual ≠ .top)
    (h : ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env x) a ∨ holds i (env x) b)
    (openDisjs' : List (Nat × Concept × Concept)) : DeltaStep p s :=
  .pushed2 (selectSemantic x a b h) (s.add x a) (rightSemanticBranch s x a b)
    [(x, a)] (if isAtomicBranchConcept a then [(x, b), (x, a.dual)] else [(x, b)]) rfl
    (fun _ hx => Branch.mem_add_of_mem hx)
    (fun _ hx => (List.mem_singleton.mp hx) ▸ Branch.mem_add_self ha)
    (Branch.add_edges_eq ..)
    (fun _ hx => by
      rw [rightSemanticBranch_labels]
      split
      · exact Branch.mem_add_of_mem (Branch.mem_add_of_mem hx)
      · exact Branch.mem_add_of_mem hx)
    (fun _ hx => by
      rw [rightSemanticBranch_labels]
      split
      · rename_i hat
        simp only [hat, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Branch.mem_add_of_mem (Branch.mem_add_self hb)
        · exact Branch.mem_add_self had
      · rename_i hat
        simp only [hat, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
        exact hx ▸ Branch.mem_add_self hb)
    (rightSemanticBranch_edges ..)
    openDisjs'

private def popOpenDisj {labels : List (Nat × Concept)} (st : LabelStore labels) (s : Branch) :
    List (Nat × Concept × Concept) →
    Option ((Nat × Concept × Concept) × List (Nat × Concept × Concept))
  | [] => none
  | (x, a, b) :: rest =>
    if disjAlreadyKnownStore st x a || disjAlreadyKnownStore st x b ||
       nomSatisfied s x a || nomSatisfied s x b then
      popOpenDisj st s rest
    else some ((x, a, b), rest)

def nextDelta (p : Problem) (st : StaticIndex p) (s : Branch) (cache : DeltaCache s) :
    DeltaStep p s := Id.run do
  -- D1: labelClash on newly added dirty labels
  for (x, c) in cache.dirtyLabels do
    if hc : c = .bottom then
      if let some ⟨hmem⟩ := cache.labels.mem? (x, c) then
        return .closed (close fun ⟨_, _, _, hs⟩ => by have h := hs.labels x c hmem; rw [hc] at h; exact h)
    else
      if let some ⟨hd⟩ := cache.labels.knownProof x c.dual then
        if let some ⟨hmem⟩ := cache.labels.mem? (x, c) then
          return .closed (close fun ⟨i, _, env, hs⟩ =>
            (holds_dual i (env x) c).mp (hd i env hs) (hs.labels x c hmem))
  -- D2: localLabels on dirty labels
  let mut added : Std.HashSet (Nat × Concept) := {}
  let mut localItems : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  for (x, c) in cache.dirtyLabels do
    match hc : c with
    | .conj a b =>
      if let some ⟨hmem⟩ := cache.labels.mem? (x, c) then
        for ⟨d, hd⟩ in collectConjLeaves (.conj a b) do
          if !cache.labels.fastKnown x d && !added.contains (x, d) then
            added := added.insert (x, d)
            localItems := ⟨(x, d), fun i env _ hs => hd i (env x) (hs.labels x (.conj a b) (hc ▸ hmem))⟩ :: localItems
    | .all r body =>
      if let some ⟨hmem⟩ := cache.labels.mem? (x, c) then
        for y in cache.eidx.adj r x do
          if !cache.labels.fastKnown y body && !added.contains (y, body) then
            if let some ⟨he⟩ := cache.eidx.edgeProof r x y then
              added := added.insert (y, body)
              localItems := ⟨(y, body), fun i env _ hs => hs.labels x (.all r body) (hc ▸ hmem) (env y) (he i env hs)⟩ :: localItems
    | _ => pure ()
  if !localItems.isEmpty then
    return addManyDelta localItems cache.openDisjs
  -- D3: deterministicGCI on dirty labels & incoming role neighbors
  let mut dirtyNodeSet : Std.HashSet Nat := {}
  let mut dirtyNodes : Array Nat := #[]
  for (x, _) in cache.dirtyLabels do
    if !dirtyNodeSet.contains x then
      dirtyNodeSet := dirtyNodeSet.insert x
      dirtyNodes := dirtyNodes.push x
  let mut gciAdded : Std.HashSet (Nat × Concept) := {}
  let mut gciItems : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  for (x, c) in cache.dirtyLabels do
    match c with
    | .lit cls true =>
      for ⟨q, hq⟩ in st.classGCIs.getD cls [] do
        if !cache.labels.fastKnown x q.sup && !gciAdded.contains (x, q.sup) then
          if let some ⟨ht⟩ := isTriggeredDelta cache.labels cache.eidx x q.sub then
            gciAdded := gciAdded.insert (x, q.sup)
            gciItems := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: gciItems
    | .lit cls false =>
      if let some ⟨hneg⟩ := cache.labels.knownProof x (.lit cls false) then
        for ⟨q, hq⟩ in st.tboxBySup.getD (.lit cls true) [] do
          match q.sub with
          | .lit _ true => continue
          | _ =>
            if hsup : q.sup = .lit cls true then
              if !cache.labels.fastKnown x q.sub.dual && !gciAdded.contains (x, q.sub.dual) then
                gciAdded := gciAdded.insert (x, q.sub.dual)
                gciItems := ⟨(x, q.sub.dual), fun i env hm hs =>
                  (holds_dual i (env x) q.sub).mpr fun hsub =>
                    (holds_dual i (env x) q.sup).mp (hsup ▸ hneg i env hs) (hm.tbox q hq (env x) hsub)⟩ :: gciItems
    | .some r _ =>
      for ⟨q, hq⟩ in st.roleGCIs.getD r [] do
        if !cache.labels.fastKnown x q.sup && !gciAdded.contains (x, q.sup) then
          if let some ⟨ht⟩ := isTriggeredDelta cache.labels cache.eidx x q.sub then
            gciAdded := gciAdded.insert (x, q.sup)
            gciItems := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: gciItems
    | _ => pure ()
  for y in dirtyNodes do
    for (r, x) in cache.eidx.inEdgesByTarget.getD y [] do
      for ⟨q, hq⟩ in st.roleGCIs.getD r [] do
        if !cache.labels.fastKnown x q.sup && !gciAdded.contains (x, q.sup) then
          if let some ⟨ht⟩ := isTriggeredDelta cache.labels cache.eidx x q.sub then
            gciAdded := gciAdded.insert (x, q.sup)
            gciItems := ⟨(x, q.sup), fun i env hm hs => hm.tbox q hq (env x) (ht i env hs)⟩ :: gciItems
    for ⟨q, hq⟩ in st.unanchoredGCIs do
      if !cache.labels.fastKnown y q.sup && !gciAdded.contains (y, q.sup) then
        if let some ⟨ht⟩ := isTriggeredDelta cache.labels cache.eidx y q.sub then
          gciAdded := gciAdded.insert (y, q.sup)
          gciItems := ⟨(y, q.sup), fun i env hm hs => hm.tbox q hq (env y) (ht i env hs)⟩ :: gciItems
  if !gciItems.isEmpty then
    return addManyDelta gciItems cache.openDisjs
  -- D4: unit propagation on dirtyNodes' disjunctions only
  let mut unitAdded : Std.HashSet (Nat × Concept) := {}
  let mut unitItems : List { xc : Nat × Concept // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
      p.Models i → s.Realizes i env → holds i (env xc.1) xc.2 } := []
  let refutesLit (x : Nat) (cls : IRI) :
      Option { _u : Unit // ∀ (i : Interpretation datatypeMap) (env : Nat → i.Object),
        p.Models i → s.Realizes i env → ¬ holds i (env x) (.lit cls true) } :=
    (st.disjMap.getD cls []).findSome? fun ⟨(other, q), hq⟩ =>
      match cache.labels.knownProof x (.lit other true) with
      | some ⟨hkn⟩ =>
        if hsup : q.sup = .bottom then
          if hsub1 : q.sub = .conj (.lit cls true) (.lit other true) then
            some ⟨(), fun i env hm hs hcls => by
              have hbot := hm.tbox q hq (env x) (hsub1 ▸ ⟨hcls, hkn i env hs⟩)
              rw [hsup] at hbot; exact hbot⟩
          else if hsub2 : q.sub = .conj (.lit other true) (.lit cls true) then
            some ⟨(), fun i env hm hs hcls => by
              have hbot := hm.tbox q hq (env x) (hsub2 ▸ ⟨hkn i env hs, hcls⟩)
              rw [hsup] at hbot; exact hbot⟩
          else none
        else none
      | none => none
  for x in dirtyNodes do
    for (a, b) in cache.disjsByNode.getD x [] do
      if disjAlreadyKnownStore cache.labels x a || disjAlreadyKnownStore cache.labels x b ||
         nomSatisfied s x a || nomSatisfied s x b then continue
      let some ⟨hmem⟩ := cache.labels.mem? (x, .disj a b) | continue
      match cache.labels.knownProof x a.dual with
      | some ⟨ha⟩ =>
        if !unitAdded.contains (x, b) then
          unitAdded := unitAdded.insert (x, b)
          unitItems := ⟨(x, b), fun i env _ hs =>
            (hs.labels x (.disj a b) hmem).resolve_left
              ((holds_dual i (env x) a).mp (ha i env hs))⟩ :: unitItems
      | none =>
        match cache.labels.knownProof x b.dual with
        | some ⟨hb⟩ =>
          if !unitAdded.contains (x, a) then
            unitAdded := unitAdded.insert (x, a)
            unitItems := ⟨(x, a), fun i env _ hs =>
              (hs.labels x (.disj a b) hmem).resolve_right
                ((holds_dual i (env x) b).mp (hb i env hs))⟩ :: unitItems
        | none =>
          if let some ⟨_, hnotA⟩ := nomRefuted s x a then
            if !unitAdded.contains (x, b) then
              unitAdded := unitAdded.insert (x, b)
              unitItems := ⟨(x, b), fun i env _ hs =>
                (hs.labels x (.disj a b) hmem).resolve_left (hnotA i env hs)⟩ :: unitItems
            continue
          if let some ⟨_, hnotB⟩ := nomRefuted s x b then
            if !unitAdded.contains (x, a) then
              unitAdded := unitAdded.insert (x, a)
              unitItems := ⟨(x, a), fun i env _ hs =>
                (hs.labels x (.disj a b) hmem).resolve_right (hnotB i env hs)⟩ :: unitItems
            continue
          match haLit : a, hbLit : b with
          | .lit clsA true, _ =>
            if let some ⟨_, hnotA⟩ := refutesLit x clsA then
              if !unitAdded.contains (x, b) then
                unitAdded := unitAdded.insert (x, b)
                unitItems := ⟨(x, b), fun i env hm hs =>
                  (hs.labels x (.disj a b) hmem).resolve_left (haLit ▸ hnotA i env hm hs)⟩ :: unitItems
            else match hbLit2 : b with
            | .lit clsB true =>
              if let some ⟨_, hnotB⟩ := refutesLit x clsB then
                if !unitAdded.contains (x, a) then
                  unitAdded := unitAdded.insert (x, a)
                  unitItems := ⟨(x, a), fun i env hm hs =>
                    (hs.labels x (.disj a b) hmem).resolve_right (hbLit2 ▸ hnotB i env hm hs)⟩ :: unitItems
            | _ => pure ()
          | _, .lit clsB true =>
            if let some ⟨_, hnotB⟩ := refutesLit x clsB then
              if !unitAdded.contains (x, a) then
                unitAdded := unitAdded.insert (x, a)
                unitItems := ⟨(x, a), fun i env hm hs =>
                  (hs.labels x (.disj a b) hmem).resolve_right (hbLit ▸ hnotB i env hm hs)⟩ :: unitItems
          | _, _ => pure ()
  if !unitItems.isEmpty then
    return addManyDelta unitItems cache.openDisjs
  -- D5: pop the next unresolved disjunction and split
  match popOpenDisj cache.labels s cache.openDisjs with
  | some ((x, a, b), rest) =>
    if ha : a ≠ .top then
      if hb : b ≠ .top then
        if had : a.dual ≠ .top then
          if let some ⟨hmem⟩ := cache.labels.mem? (x, .disj a b) then
            return selectDelta x a b ha hb had (fun _ _ _ hs => hs.labels x (.disj a b) hmem) rest
    return .fallback
  | none => return .fallback

inductive NextStep (p : Problem) (s : Branch) where
  | sameEdges (step : LabelStep p s) (eidx : EdgeIndex s.edges) (idx : BranchIndex s)
      (labels : LabelStore s.labels) (edgesSat : Bool) (nodeCount : Nat)
  | enterDelta (cache : DeltaCache s) (step : DeltaStep p s)
  | changedEdges (t : Transition p s) (nodeCount : Nat)
  | done (nodeCount : Nat)

def nextWith (p : Problem) (st : StaticIndex p) (s : Branch) (maxNodes : Nat)
    (deferAbsorbed : Bool := false) (edgeCache : Option (EdgeIndex s.edges × Bool) := none)
    (labelCache : Option (LabelStore s.labels) := none)
    (idxCache : Option (BranchIndex s) := none) : NextStep p s :=
  let (eidx, edgesSat) := match edgeCache with
    | some pair => pair
    | none => (buildEdgeIndex s.edges, false)
  let idx := match idxCache with
    | some idx => idx
    | none => buildBranchIndexWith s (some eidx) labelCache
  let nodeCount := idx.nodes.length
  match inequalityClash p s <|> labelClash p s idx <|> negEdgeClash p s idx <|> dataClashIndexed p s idx <|>
        batchNominalMerge p s <|> nominalMergeIndexed p s idx <|> keyMergeIndexed p s idx <|>
        (if idx.hasSelfLabel then selfSteps p s else none) with
  | some t => .changedEdges t nodeCount
  | none =>
    match (if !edgesSat then roleCharSteps p s idx else none) <|> dataSteps p s idx with
    | some t => .changedEdges t nodeCount
    | none =>
      match localLabels p s idx with
      | some step => .sameEdges step eidx idx idx.labels edgesSat nodeCount
      | none =>
        match (if !edgesSat then hierarchy p s idx <|> chains p s idx else none) with
        | some t => .changedEdges t nodeCount
        | none =>
          match dataDomainStep p s <|> deterministicGCI p st s idx deferAbsorbed with
          | some step => .sameEdges step eidx idx idx.labels true nodeCount
          | none =>
            -- Successors before splits: a clash below a successor then refutes the split
            -- alternatives above it by backjumping (`ProbeBranches.jump`).
            match (if st.succFirst then witnesses p s idx maxNodes else none) with
            | some t => .changedEdges t nodeCount
            | none =>
            match disjunctions p st s idx with
            | some step =>
              if step.val.branches.length == 2 then
                let dcache := buildDeltaCache s idx.labels eidx nodeCount
                match nextDelta p st s dcache with
                | .fallback => .sameEdges step eidx idx idx.labels true nodeCount
                | ds => .enterDelta dcache ds
              else
                .sameEdges step eidx idx idx.labels true nodeCount
            | none =>
              match upperBounds p s idx <|> witnesses p s idx maxNodes with
              | some t => .changedEdges t nodeCount
              | none =>
                match qualifiers p s idx <|> undecidedGCI p s idx deferAbsorbed with
                | some step => .sameEdges step eidx idx idx.labels true nodeCount
                | none => .done nodeCount

def next (p : Problem) (s : Branch) (maxNodes : Nat) (deferAbsorbed : Bool := false) :
    Option (Transition p s) :=
  if s.labels.length ≤ 16 && p.tbox.length ≤ 16 && s.edges.length ≤ 16 &&
     p.rules.length ≤ 16 && p.chains.length ≤ 16 then
    nextSmall p s maxNodes deferAbsorbed
  else
    match nextWith p (buildStaticIndex p) s maxNodes deferAbsorbed none with
    | .sameEdges step .. => some step.val
    | .changedEdges t .. => some t
    | .enterDelta _ (.closed t) | .enterDelta _ (.pushed1 t ..) | .enterDelta _ (.pushed2 t ..) => some t
    | .enterDelta _ .fallback | .done _ => none

/-- Untrusted witness generator for data existential/cardinality labels during
    finite model proposal. All proposed models are verified by `checkModel`. -/
private def candidateValues (sr : SolvedRange r) (count : Nat) : List Value :=
  match sr.finiteValues? with
  | some vs => vs
  | none =>
    match sr with
    | .finite f => f.values
    | .intInterval iv =>
      let base : Int := match iv.bounds.lower, iv.bounds.upper with
        | some lo, _ => lo
        | none, some hi => hi - Int.ofNat count
        | none, none => 0
      (List.range (count + 8)).map fun k => Value.integer (base + Int.ofNat k)
    | .ratInterval rv =>
      let base : Int := match rv.bounds.lower, rv.bounds.upper with
        | some b, _ => b.1.num / b.1.den + 1
        | none, some b => b.1.num / b.1.den - Int.ofNat count - 1
        | none, none => 0
      (List.range (count + 8)).map fun k => Value.integer (base + Int.ofNat k)
    | .stringInterval sv =>
      let lo := sv.bounds.minLen
      (List.range (count + 8)).map fun k =>
        let ch := Char.ofNat (97 + (k % 26))
        Value.string (String.ofList (List.replicate lo ch ++ if k < 26 then [] else [Char.ofNat (48 + k / 26)]))

/-- Close the data edges under the subproperties `subData`, without duplicates. `seen` has the values of each property
and node, so a value is only compared with the others of its node: with many individuals (`ore_ont_7345`) a scan of
all edges for each one took most of the time. -/
private def closeSubDataEdges {n : Nat} (subData : List (IRI × IRI))
    (edges : List (IRI × Fin n × Value)) : List (IRI × Fin n × Value) := Id.run do
  let mut seen : Std.HashMap (IRI × Fin n) (List Value) := {}
  let mut first : List (IRI × Fin n × Value) := []
  for (dp, w, v) in edges do
    if !(seen.getD (dp, w) []).contains v then
      seen := seen.alter (dp, w) fun o => some (v :: o.getD [])
      first := (dp, w, v) :: first
  let mut acc := first.reverse
  let mut changed := !subData.isEmpty
  while changed do
    changed := false
    let mut additions : List (IRI × Fin n × Value) := []
    for (r, t) in subData do
      for (dp, w, v) in acc do
        if dp == r && !(seen.getD (t, w) []).contains v then
          seen := seen.alter (t, w) fun o => some (v :: o.getD [])
          additions := (t, w, v) :: additions
          changed := true
    acc := additions ++ acc
  return acc

private def extractDataRangeHints : DataRange → List Value
  | .datatype _ => []
  | .complement r => extractDataRangeHints r
  | .intersection a b | .union a b => extractDataRangeHints a ++ extractDataRangeHints b
  | .oneOf ls => ls.filterMap decodeLiteral
  | .restriction _ fs =>
    fs.flatMap fun f =>
      let bVal := match decodeLiteral f.bound with
        | some (.number q) =>
          [Value.number q, Value.number (q + 1), Value.number (q - 1),
           Value.number (q + mkRat 1 2), Value.number (q - mkRat 1 2)]
        | some (.float (.finite q)) =>
          [Value.float (.finite q), Value.float (.finite (q + 1)), Value.float (.finite (q - 1))]
        | some (.double (.finite q)) =>
          [Value.double (.finite q), Value.double (.finite (q + 1)), Value.double (.finite (q - 1))]
        | some (.dateTime dt) =>
          [Value.dateTime dt,
           Value.dateTime { dt with epochSeconds := dt.epochSeconds + 1 },
           Value.dateTime { dt with epochSeconds := dt.epochSeconds - 1 }]
        | some v => [v]
        | none => []
      let patVal := if f.name == "http://www.w3.org/2001/XMLSchema#pattern" then
          match samplePattern f.bound.lexical with
          | some s => [Value.string s, Value.anyURI s]
          | none => []
        else if f.name == "http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange" then
          let tag := if f.bound.lexical == "*" || f.bound.lexical.isEmpty then "en" else f.bound.lexical.toLower
          [Value.plainLiteral "a" tag, Value.plainLiteral "item" tag]
        else []
      bVal ++ patVal

/-- Broad candidate pool covering all 33 OWL 2 DL datatype families (`xsd:float`,
    `xsd:double`, `xsd:dateTime`, `xsd:dateTimeStamp`, `xsd:hexBinary`,
    `xsd:base64Binary`, `xsd:anyURI`, `rdf:XMLLiteral`, `rdf:PlainLiteral`,
    string subtypes, `xsd:pattern`, `rdf:langRange`, numeric, and boolean) for
    untrusted finite-model witness proposal (always checked by `checkModel`). -/
private def fallbackCandidates (d : DataRange) (count : Nat) : List Value :=
  let hints := extractDataRangeHints d
  let ks := List.range (count + 4)
  let ints := ks.map fun k => Value.integer (Int.ofNat k)
  let strs := [Value.string "en", Value.string "a", Value.string "item", Value.string ""] ++
    ks.map (fun k => Value.string s!"a{k}")
  let langs := ks.map (fun k => Value.plainLiteral s!"a{k}" "en") ++
    [Value.plainLiteral "a" "en-us", Value.plainLiteral "a" "fr"]
  let floats := ks.map (fun k => Value.float (.finite (Rat.ofInt (Int.ofNat k + 1)))) ++
    [Value.float .posZero, Value.float .negZero]
  let doubles := ks.map (fun k => Value.double (.finite (Rat.ofInt (Int.ofNat k + 1)))) ++
    [Value.double .posZero, Value.double .negZero]
  let dts := ks.map (fun k => Value.dateTime ⟨Rat.ofInt (Int.ofNat k * 3600), some 0⟩) ++
    ks.map (fun k => Value.dateTime ⟨Rat.ofInt (Int.ofNat k * 3600), none⟩)
  let bins := ks.map (fun k => Value.hexBinary (List.replicate k (UInt8.ofNat (k + 1)))) ++
    ks.map (fun k => Value.base64Binary (List.replicate k (UInt8.ofNat (k + 1))))
  let uris := ks.map (fun k => Value.anyURI s!"http://example.org/{k}")
  let xmls := ks.map (fun k => Value.xmlLiteral s!"<x{k}></x{k}>")
  let bools := [Value.boolean false, Value.boolean true]
  (hints ++ ints ++ strs ++ langs ++ floats ++ doubles ++ dts ++ bins ++ uris ++ xmls ++ bools).eraseDups

def completeDataEdges {n : Nat} (p : Problem) (s : Branch)
    (index : Nat → Option (Fin n)) :
    List (IRI × Fin n × Value) := Id.run do
  let mut edges := s.dataEdges.filterMap fun (dp, x, v) => (index x).map (dp, ·, v)
  for (x, c) in s.labels do
    let some wx := index x | continue
    let req : Option (IRI × DataRange × Nat) := match c with
      | .dataSome dp d => some (dp, d, 1)
      | .dataMin (n + 1) dp d => some (dp, d, n + 1)
      | _ => none
    let some (dp, d, need) := req | continue
    let comb := combineDataRange s x dp d
    let some comp := compile comb | continue
    let existing := (edges.filterMap fun (r, w, v) =>
      if r == dp && w == wx && comp.holds v then some v else none).eraseDups
    if existing.length >= need then continue
    let mut added := existing.length
    let srCands := match compileSolvedRange comb with
      | some sr => candidateValues sr (need + 4)
      | none => []
    for v in srCands do
      if added >= need then break
      if comp.holds v && !s.negDataEdges.contains (dp, x, v) &&
         !edges.contains (dp, wx, v) then
        edges := (dp, wx, v) :: edges
        added := added + 1
    if added < need then
      for v in fallbackCandidates comb (need + 4) do
        if added >= need then break
        if comp.holds v && !s.negDataEdges.contains (dp, x, v) &&
           !edges.contains (dp, wx, v) then
          edges := (dp, wx, v) :: edges
          added := added + 1
  return closeSubDataEdges p.subData edges

/-- Some data existential of the branch has a combined range that `compileSolvedRange` cannot
    represent, so value proposal may miss every witness and the range solver cannot prove it
    empty either. Search uses this to hand the problem to the exact data procedure. -/
def hasUnsolvedDataLabel (s : Branch) : Bool :=
  s.labels.any fun (x, c) => match c with
    | .dataSome dp d | .dataMin _ dp d => (compileSolvedRange (combineDataRange s x dp d)).isNone
    | _ => false

def toModel (p : Problem) (s : Branch) : SROIQDModel :=
  let nodes := (buildBranchIndex s).nodes
  let additional := nodes.length - 1
  let nodeIdxMap : Std.HashMap Nat (Fin (additional + 1)) := Id.run do
    let mut m : Std.HashMap Nat (Fin (additional + 1)) := {}
    let mut k := 0
    for a in nodes do
      if h : k < additional + 1 then
        m := m.insert a ⟨k, h⟩
      k := k + 1
    return m
  let index := fun a => nodeIdxMap[a]?
  let g : Graph :=
    ⟨additional,
     s.labels.filterMap fun
      | (n, .lit c true) => (index n).map (c, ·)
      | _ => none,
     s.edges.filterMap fun (r, a, b) => do
      return (r, ← index a, ← index b)⟩
  ⟨g,
   s.noms.filterMap fun (a, n) => (index n).map (a, ·),
   s.anons.filterMap fun (k, n) => (index n).map (k, ·),
   completeDataEdges p s index⟩

/-- Per-node facts of a branch, computed once for blocking: label sets, data constraints,
    parents (smaller-numbered predecessors), roles per ordered node pair, and fixed nodes. -/
private structure BlockIndex where
  labels : Std.HashMap Nat (Std.HashSet Concept)
  dcs : Std.HashMap Nat (List (IRI × DataRange))
  parents : Std.HashMap Nat (List Nat)
  roles : Std.HashMap (Nat × Nat) (List IRI)
  fixed : Std.HashSet Nat
  /-- Nodes grouped by label-set size and hash, to find equal label sets quickly. -/
  bySig : Std.HashMap (Nat × UInt64) (List Nat)

private def labelSig (ls : Std.HashSet Concept) : Nat × UInt64 :=
  (ls.size, ls.fold (fun h c => h + hashConcept c) 0)

private def buildBlockIndex (s : Branch) (nodes : List Nat) : BlockIndex := Id.run do
  let mut labels : Std.HashMap Nat (Std.HashSet Concept) := {}
  for (n, c) in s.labels do
    labels := labels.alter n fun o => some ((o.getD {}).insert c)
  let mut dcs : Std.HashMap Nat (List (IRI × DataRange)) := {}
  for (n, dp, d) in s.dataConstraints do
    dcs := dcs.alter n fun o =>
      let l := o.getD []
      some (if l.contains (dp, d) then l else (dp, d) :: l)
  let mut parents : Std.HashMap Nat (List Nat) := {}
  let mut roles : Std.HashMap (Nat × Nat) (List IRI) := {}
  for (r, x, y) in s.edges do
    if x < y then
      parents := parents.alter y fun o =>
        let l := o.getD []
        some (if l.contains x then l else x :: l)
    roles := roles.alter (x, y) fun o =>
      let l := o.getD []
      some (if l.contains r then l else r :: l)
  let mut fixed : Std.HashSet Nat := {}
  for (_, n) in s.noms do fixed := fixed.insert n
  for (_, n) in s.anons do fixed := fixed.insert n
  let mut bySig : Std.HashMap (Nat × UInt64) (List Nat) := {}
  for n in nodes do
    let sig := labelSig (labels.getD n {})
    bySig := bySig.alter sig fun o => some (n :: o.getD [])
  return { labels, dcs, parents, roles, fixed, bySig }

private def sameSet {α : Type} [BEq α] (xs ys : List α) : Bool :=
  xs.all (ys.contains ·) && ys.all (xs.contains ·)

private def BlockIndex.labelsOf (bi : BlockIndex) (x : Nat) : Std.HashSet Concept :=
  bi.labels.getD x {}

private def sameLabels (bi : BlockIndex) (x y : Nat) : Bool :=
  let lx := bi.labelsOf x
  let ly := bi.labelsOf y
  lx.size == ly.size && lx.fold (fun ok c => ok && ly.contains c) true

/-- Find a pairwise blocker `y' < y` for a non-fixed edge `(x, y)` (Horrocks-Sattler
    pairwise blocking: matching labels on `x`/`x'` and `y`/`y'`, matching forward/backward
    roles, and matching data constraints on `y`/`y'`). -/
private def pairwiseBlocker (bi : BlockIndex) (y : Nat) : Option Nat := Id.run do
  if bi.fixed.contains y then return none
  let dcy := bi.dcs.getD y []
  let candidates := bi.bySig.getD (labelSig (bi.labelsOf y)) []
  for x in bi.parents.getD y [] do
    let fwd := bi.roles.getD (x, y) []
    let bwd := bi.roles.getD (y, x) []
    for y' in candidates do
      if y' >= y || bi.fixed.contains y' then continue
      if !sameLabels bi y y' then continue
      if !sameSet dcy (bi.dcs.getD y' []) then continue
      for x' in bi.parents.getD y' [] do
        if sameLabels bi x x' &&
           sameSet fwd (bi.roles.getD (x', y') []) &&
           sameSet bwd (bi.roles.getD (y', x') []) then
          return some y'
  return none

/-- Find an earlier node `y' < y` whose labels and data constraints are a superset
    of `y`'s (for cyclic leaf quotienting, including root `0` for inverse-functional cycles). -/
private def subsetBlocker (bi : BlockIndex) (nodes : List Nat) (y : Nat) : Option Nat := Id.run do
  if bi.fixed.contains y then return none
  let ly := bi.labelsOf y
  let dcy := bi.dcs.getD y []
  for y' in nodes do
    if y' >= y || bi.fixed.contains y' then continue
    let ly' := bi.labelsOf y'
    if ly'.size >= ly.size && ly.fold (fun ok c => ok && ly'.contains c) true then
      let dcy' := bi.dcs.getD y' []
      if dcy.all (dcy'.contains ·) then return some y'
  return none

/-- Apply a blocking redirect map `redirect` (dropping redirected nodes and rewiring
    all incident edges to their blockers) to propose a compact finite model. -/
private def buildQuotientModel (p : Problem) (s : Branch) (redirects : List (Nat × Nat)) : Option SROIQDModel :=
  if redirects.isEmpty then none
  else
    let remap (n : Nat) : Nat := (redirects.lookup n).getD n
    let kept := s.nodes.filter fun n => (redirects.lookup n).isNone
    if kept.isEmpty then none
    else
      let additional := kept.length - 1
      let index := fun a =>
        let n := kept.idxOf (remap a)
        if h : n < additional + 1 then some (⟨n, h⟩ : Fin (additional + 1)) else none
      let g : Graph :=
        ⟨additional,
         (s.labels.filterMap fun
          | (n, .lit c true) => if (redirects.lookup n).isNone then (index n).map (c, ·) else none
          | _ => none).eraseDups,
         (s.edges.filterMap fun (r, a, b) => do
            return (r, ← index (remap a), ← index (remap b))).eraseDups⟩
      let noms := (s.noms.filterMap fun (a, n) => (index (remap n)).map (a, ·)).eraseDups
      let anons := (s.anons.filterMap fun (k, n) => (index (remap n)).map (k, ·)).eraseDups
      let sQuot : Branch := { s with
        labels := s.labels.filter fun (n, _) => (redirects.lookup n).isNone
        dataEdges := s.dataEdges.filter fun (_, n, _) => (redirects.lookup n).isNone
        negDataEdges := s.negDataEdges.filter fun (_, n, _) => (redirects.lookup n).isNone
        dataConstraints := s.dataConstraints.filter fun (n, _, _) => (redirects.lookup n).isNone }
      let dEdges := Id.run do
        let mut edges := sQuot.dataEdges.filterMap fun (dp, x, v) => (index x).map (dp, ·, v)
        for (x, c) in sQuot.labels do
          let some wx := index x | continue
          let req : Option (IRI × DataRange × Nat) := match c with
            | .dataSome dp d => some (dp, d, 1)
            | .dataMin (n + 1) dp d => some (dp, d, n + 1)
            | _ => none
          let some (dp, d, need) := req | continue
          let comb := combineDataRange sQuot x dp d
          let some comp := compile comb | continue
          let existing := (edges.filterMap fun (r, w, v) =>
            if r == dp && w == wx && comp.holds v then some v else none).eraseDups
          if existing.length >= need then continue
          let mut added := existing.length
          let srCands := match compileSolvedRange comb with
            | some sr => candidateValues sr (need + 4)
            | none => []
          for v in srCands do
            if added >= need then break
            if comp.holds v && !sQuot.negDataEdges.contains (dp, x, v) &&
               !edges.contains (dp, wx, v) then
              edges := (dp, wx, v) :: edges
              added := added + 1
          if added < need then
            for v in fallbackCandidates comb (need + 4) do
              if added >= need then break
              if comp.holds v && !sQuot.negDataEdges.contains (dp, x, v) &&
                 !edges.contains (dp, wx, v) then
                edges := (dp, wx, v) :: edges
                added := added + 1
        return closeSubDataEdges p.subData edges
      some ⟨g, noms, anons, dEdges⟩

/-- Propose finite quotient models via pairwise blocking and cyclic leaf blocking.
    Every returned model is verified by `checkModel` before acceptance. -/
def toBlockedModels (p : Problem) (s : Branch) : List SROIQDModel :=
  let idx := buildBranchIndex s
  if idx.nodes.length > 256 then []
  else
    let bi := buildBlockIndex s idx.nodes
    let hasChild : Std.HashSet Nat := s.edges.foldl (fun acc (_, a, b) => if b > a then acc.insert a else acc) {}
    let pairRedirs := idx.nodes.filterMap fun y => (pairwiseBlocker bi y).map (y, ·)
    let leafRedirs := idx.nodes.filterMap fun y =>
      if hasChild.contains y then none
      else (subsetBlocker bi idx.nodes y).map (y, ·)
    ([buildQuotientModel p s pairRedirs, buildQuotientModel p s leafRedirs]).filterMap id

end Sabrina.OWL2.SROIQD
