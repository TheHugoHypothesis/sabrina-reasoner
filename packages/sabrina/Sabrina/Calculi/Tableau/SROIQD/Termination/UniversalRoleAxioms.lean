import Sabrina.Calculi.Tableau.SROIQD.Termination.UniversalRoleRestrictions
import Proofs.Semantics.SROIQD.Semantics

/-! Verified support for `owl:topObjectProperty` (and its inverse) in OWL 2 DL
role axioms: unary role inclusions (`R ⊑ U`, `U ⊑ R`, `EquivalentObjectProperties`,
`InverseObjectProperties`), role characteristics (`Reflexive`, `Irreflexive`,
`Asymmetric`, `Disjoint`), `HasKey` axioms, positive and negative object property
assertions, and role chain bodies (`R₁ ∘ ... ∘ U ∘ ... ∘ Rₖ ⊑ S`), together with
OWL 2 DL §11.1–§11.2 global simplicity enforcement.

Pipeline:
1. Enforce OWL 2 DL simplicity on the original normalized problem
   (`Problem.checkSimpleWithTop`), treating `owl:topObjectProperty` and every
   role reachable from it via `roleClosure p.rules` as non-simple.
2. Eliminate bottom properties (`Problem.lowerBottom`).
3. Compute the closure `univRoles p` of all object properties forced universal
   by `p.rules` and nonempty all-universal `p.chains`, and collapse them to
   `topObjectProperty` (`Problem.collapseUnivRoles`).
4. Eliminate all non-chain-body occurrences of `topObjectProperty` from `rules`,
   tautological top-headed `chains`, `chars`, `keys` (dropping `U` from
   `k.objProps` via `hnx : i.named x`), `objAssertions`, and `negObjAssertions`
   (`Problem.lowerTopRoleAxioms`).
5. Eliminate every chain whose body contains `topObjectProperty` via the
   Rudolph–Krötzsch–Hitzler nominal bridge (`A ⊑ ∃w₁.{o}`, `B ⊑ ∃w₂⁻.{o}`,
   `w₁ ∘ w₂ ⊑ head`) using two provably fresh ordinary roles `w₁, w₂` and a
   provably fresh anonymous individual `o` so `i.named` and `HasKey` are
   preserved (`Problem.lowerTopChains`).
6. Lower chain aliases and run the verified fuel-free solver
   `decideSROIQDWithTopBool`. -/

namespace Sabrina.OWL2.SROIQD

open Sabrina.ALC (OrientedRole RoleTheory roleClosure)
open Sabrina.OWL2.Datatypes (datatypeMap)
open Sabrina.RoleChains (Chain Rank checkRegular findRank)
open Sabrina.RoleChains.TransitivePaths (flipWord)

/-! ### 1. OWL 2 DL simplicity with `owl:topObjectProperty` -/

/-- W3C OWL 2 DL §11.1–§11.2 simplicity check: in addition to `p.checkSimple`
(no chain-head sub-roles), `owl:topObjectProperty` is composite, so neither
`owl:topObjectProperty` nor any role reachable from it via `roleClosure p.rules`
may appear in `p.simpleRoles`. -/
def Problem.checkSimpleWithTop (p : Problem) : Bool :=
  let closed := roleClosure p.rules
  p.checkSimple &&
  p.simpleRoles.all fun r =>
    r.1 != topObjectProperty &&
    !closed.contains ((topObjectProperty, false), r) &&
    !closed.contains ((topObjectProperty, true), r)

theorem topRole_holds' (i : Interpretation datatypeMap)
    (r : OrientedRole) (hr : r.1 = topObjectProperty) (x y : i.Object) :
    holdsOriented i r x y := by
  rcases r with ⟨name, _ | _⟩
  · change i.objectProperties name x y
    rw [show name = topObjectProperty from hr]
    exact i.topObjectExt x y
  · change i.objectProperties name y x
    rw [show name = topObjectProperty from hr]
    exact i.topObjectExt y x

/-! ### 2. Universal-role closure (`univRoles`) and collapsing (`collapseUnivRoles`) -/

def univRolesStep (p : Problem) (cur : List IRI) : List IRI :=
  let fromRules := p.rules.filterMap fun rs =>
    if cur.contains rs.1.1 then Option.some rs.2.1 else none
  let fromChains := p.chains.filterMap fun c =>
    if !c.body.isEmpty && c.body.all (fun r => cur.contains r.1) then Option.some c.head else none
  (cur ++ fromRules ++ fromChains).eraseDups

def univRolesCand (p : Problem) : List IRI :=
  (topObjectProperty :: p.rules.map (fun rs => rs.2.1) ++ p.chains.map Chain.head).eraseDups

def univRolesLoop (p : Problem) : Nat → List IRI → List IRI
  | 0, cur => cur
  | n + 1, cur =>
    let next := univRolesStep p cur
    if next.all (cur.contains ·) then cur
    else univRolesLoop p n next

/-- All object-property IRIs forced universal in every model of `p` by
`topObjectProperty`, `p.rules`, and nonempty all-universal `p.chains`. -/
def univRoles (p : Problem) : List IRI :=
  univRolesLoop p (univRolesCand p).length [topObjectProperty]

def canonUniv (U : List IRI) (r : IRI) : IRI :=
  if U.contains r then topObjectProperty else r

def canonUnivOriented (U : List IRI) (r : OrientedRole) : OrientedRole :=
  (canonUniv U r.1, r.2)

def Concept.canonUniv (U : List IRI) : Concept → Concept
  | .self r b => .self (canonUnivOriented U r) b
  | .conj a b => .conj (a.canonUniv U) (b.canonUniv U)
  | .disj a b => .disj (a.canonUniv U) (b.canonUniv U)
  | .some r c => .some (canonUnivOriented U r) (c.canonUniv U)
  | .all r c => .all (canonUnivOriented U r) (c.canonUniv U)
  | .min n r c => .min n (canonUnivOriented U r) (c.canonUniv U)
  | .max n r c => .max n (canonUnivOriented U r) (c.canonUniv U)
  | c => c

/-- Collapse every object property in `univRoles p` to `topObjectProperty`.
If `bottomObjectProperty ∈ univRoles p`, the problem is immediately unsatisfiable
and lowers to `{ root := .bottom }`. -/
def Problem.collapseUnivRoles (p : Problem) : Problem :=
  let U := univRoles p
  if U.contains bottomObjectProperty then
    { root := .bottom }
  else
    { p with
      tbox := p.tbox.map fun q => ⟨q.sub.canonUniv U, q.sup.canonUniv U⟩
      rules := p.rules.map fun rs => (canonUnivOriented U rs.1, canonUnivOriented U rs.2)
      chains := p.chains.map fun c => ⟨c.body.map (canonUnivOriented U), canonUniv U c.head⟩
      chars := {
        reflexive := p.chars.reflexive.map (canonUniv U)
        irreflexive := p.chars.irreflexive.map (canonUniv U)
        asymmetric := p.chars.asymmetric.map (canonUniv U)
        disjoint := p.chars.disjoint.map fun rs => (canonUnivOriented U rs.1, canonUnivOriented U rs.2) }
      keys := p.keys.map fun k =>
        { k with cls := k.cls.canonUniv U, objProps := k.objProps.map (canonUnivOriented U) }
      classAssertions := p.classAssertions.map fun (a, c) => (a, c.canonUniv U)
      objAssertions := p.objAssertions.map fun (r, a, b) => (canonUniv U r, a, b)
      negObjAssertions := p.negObjAssertions.map fun (r, a, b) => (canonUniv U r, a, b)
      root := p.root.canonUniv U }

/-- Expand an interpretation by making every role in `U` universal (assuming
`bottomObjectProperty ∉ U`). Preserves `Object`, `Data`, `classes`,
`dataProperties`, `individuals`, `datatypes`, `literalValue`, and `named`
definitionally. -/
def withUniversalRoles (i : Interpretation datatypeMap) (U : List IRI)
    (hnb : bottomObjectProperty ∉ U) : Interpretation datatypeMap :=
  { i with
    objectProperties := fun r x y => if U.contains r then True else i.objectProperties r x y
    topObjectExt := fun x y => by
      by_cases ht : topObjectProperty ∈ U
      · simp [ht]
      · simp [ht, i.topObjectExt x y]
    bottomObjectExt := fun x y => by
      simp [hnb, i.bottomObjectExt x y] }

/-! ### 3. Model-preserving elimination of non-chain `owl:topObjectProperty` axioms -/

def isTopObj (r : IRI) : Bool := r == topObjectProperty

inductive TopRed where
  | keep
  | discard
  | forbid (c : Concept)

def topRetained (f : α → TopRed) (xs : List α) : List α :=
  xs.filter fun a => match f a with | .keep => true | _ => false

def topProhibs (f : α → TopRed) (xs : List α) : List Concept :=
  xs.filterMap fun a => match f a with | .forbid c => Option.some c | _ => none

def topDiscardWhen (bad : α → Bool) (a : α) : TopRed :=
  if bad a then .discard else .keep

def topForbidWhen (bad : α → Bool) (a : α) : TopRed :=
  if bad a then .forbid .top else .keep

def topDisjRed (rs : OrientedRole × OrientedRole) : TopRed :=
  if isTopObj rs.1.1 && isTopObj rs.2.1 then .forbid .top
  else if isTopObj rs.1.1 then .forbid (.some rs.2 .top)
  else if isTopObj rs.2.1 then .forbid (.some rs.1 .top)
  else .keep

/-- Eliminate every non-chain-body occurrence of `owl:topObjectProperty` from
role axioms, characteristics, `HasKey`, and object property assertions while
preserving every interpretation identically. -/
def Problem.lowerTopRoleAxioms (p : Problem) : Problem :=
  let extra :=
    topProhibs (topForbidWhen isTopObj) p.chars.irreflexive ++
    topProhibs (topForbidWhen isTopObj) p.chars.asymmetric ++
    topProhibs topDisjRed p.chars.disjoint ++
    topProhibs (topForbidWhen fun e : IRI × Individual × Individual => isTopObj e.1) p.negObjAssertions
  { p with
    tbox := p.tbox ++ extra.map fun c => ⟨c, .bottom⟩
    rules := topRetained (topDiscardWhen fun rs => isTopObj rs.2.1) p.rules
    chains := topRetained (topDiscardWhen fun c => isTopObj c.head) p.chains
    chars := {
      reflexive := topRetained (topDiscardWhen isTopObj) p.chars.reflexive
      irreflexive := topRetained (topForbidWhen isTopObj) p.chars.irreflexive
      asymmetric := topRetained (topForbidWhen isTopObj) p.chars.asymmetric
      disjoint := topRetained topDisjRed p.chars.disjoint }
    keys := p.keys.map fun k => { k with objProps := k.objProps.filter (fun r => !isTopObj r.1) }
    objAssertions := topRetained (topDiscardWhen fun e => isTopObj e.1) p.objAssertions
    negObjAssertions := topRetained (topForbidWhen fun e => isTopObj e.1) p.negObjAssertions }

/-! ### 4. Chain-body universal-role elimination (`lowerTopChains`) -/

def hasTopInBody (c : Chain) : Bool :=
  c.body.any fun r => r.1 == topObjectProperty

def splitFirst {α : Type} (f : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | a :: rest =>
    if f a then Option.some ([], a, rest)
    else match splitFirst f rest with
      | none => none
      | Option.some (pre, x, post) => Option.some (a :: pre, x, post)

private theorem splitFirst_some {α : Type} {f : α → Bool} {xs pre post : List α} {x : α}
    (h : splitFirst f xs = Option.some (pre, x, post)) :
    xs = pre ++ x :: post ∧ f x = true := by
  induction xs generalizing pre with
  | nil => simp [splitFirst] at h
  | cons a rest ih =>
    unfold splitFirst at h
    split at h
    · rename_i hfa
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hfa⟩
    · cases hs : splitFirst f rest with
      | none => simp [hs] at h
      | some triple =>
        rcases triple with ⟨pre', y, post'⟩
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨heq, hfx⟩ := ih hs
        exact ⟨by simp [heq], hfx⟩

/-- Split a chain body at every step whose IRI is `topObjectProperty`.
Returns `(prefix_before_first_U, segments_after_first_U)`. -/
def splitAtTop : List OrientedRole → List OrientedRole × List (List OrientedRole)
  | [] => ([], [])
  | r :: rs =>
    let (hd, tl) := splitAtTop rs
    if r.1 == topObjectProperty then ([], hd :: tl)
    else (r :: hd, tl)

private theorem holds_foldr_some (i : Interpretation datatypeMap) (rs : List OrientedRole)
    (x : i.Object) :
    holds i x (rs.foldr Concept.some .top) ↔ ∃ y, objPath i rs x y := by
  induction rs generalizing x with
  | nil => simp [holds, objPath]
  | cons r rest ih =>
    change (∃ z, holdsOriented i r x z ∧ holds i z (rest.foldr Concept.some .top)) ↔
      ∃ y z, holdsOriented i r x z ∧ objPath i rest z y
    constructor
    · rintro ⟨z, hr, hp⟩
      obtain ⟨y, hy⟩ := (ih z).mp hp
      exact ⟨y, z, hr, hy⟩
    · rintro ⟨y, z, hr, hy⟩
      exact ⟨z, hr, (ih z).mpr ⟨y, hy⟩⟩

theorem objPath_splitAtTop_iff (i : Interpretation datatypeMap)
    (rs : List OrientedRole) (x y : i.Object) :
    objPath i rs x y ↔
      match splitAtTop rs with
      | (hd, []) => objPath i hd x y
      | (hd, seg :: rest) =>
        holds i x (hd.foldr Concept.some .top) ∧
        (∀ m ∈ (seg :: rest).dropLast, ∃ a, holds i a (m.foldr Concept.some .top)) ∧
        holds i y ((flipWord ((seg :: rest).getLast (List.cons_ne_nil seg rest))).foldr Concept.some .top) := by
  induction rs generalizing x with
  | nil => simp [splitAtTop]
  | cons r rest ih =>
    unfold splitAtTop
    cases hs : splitAtTop rest with
    | mk hd tl =>
      simp only [hs] at ih
      by_cases hr : r.1 == topObjectProperty
      · have htop : r.1 = topObjectProperty := beq_iff_eq.mp hr
        simp only [hr, ↓reduceIte]
        have hstep : objPath i (r :: rest) x y ↔ ∃ z, objPath i rest z y := by
          constructor
          · rintro ⟨z, _, hz⟩; exact ⟨z, hz⟩
          · rintro ⟨z, hz⟩; exact ⟨z, topRole_holds' i r htop x z, hz⟩
        rw [hstep]
        cases tl with
        | nil =>
          simp only [List.dropLast_singleton, List.not_mem_nil, false_implies, implies_true,
            true_and, List.getLast_singleton, List.foldr_nil, holds]
          simp only [ih]
          rw [holds_foldr_some]
          exact exists_congr fun z => (objPath_flip_iff i hd z y).symm
        | cons seg tail =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil seg tail),
            List.mem_cons, forall_eq_or_imp,
            List.getLast_cons (List.cons_ne_nil seg tail), List.foldr_nil, holds, true_and]
          simp only [ih]
          constructor
          · rintro ⟨z, h1, h2, h3⟩; exact ⟨⟨⟨z, h1⟩, h2⟩, h3⟩
          · rintro ⟨⟨⟨z, h1⟩, h2⟩, h3⟩; exact ⟨z, h1, h2, h3⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        cases tl with
        | nil =>
          change (∃ z, holdsOriented i r x z ∧ objPath i rest z y) ↔
            ∃ z, holdsOriented i r x z ∧ objPath i hd z y
          exact exists_congr fun z => and_congr Iff.rfl (ih z)
        | cons seg tail =>
          change (∃ z, holdsOriented i r x z ∧ objPath i rest z y) ↔
            (∃ z, holdsOriented i r x z ∧ holds i z (hd.foldr Concept.some .top)) ∧
            (∀ m ∈ (seg :: tail).dropLast, ∃ a, holds i a (m.foldr Concept.some .top)) ∧
            holds i y ((flipWord ((seg :: tail).getLast (List.cons_ne_nil seg tail))).foldr Concept.some .top)
          simp only [ih]
          constructor
          · rintro ⟨z, hrz, h1, h2, h3⟩; exact ⟨⟨z, hrz, h1⟩, h2, h3⟩
          · rintro ⟨⟨z, hrz, h1⟩, h2, h3⟩; exact ⟨z, hrz, h1, h2, h3⟩

/-- Left and right concepts `(A, B)` encoding a chain body with at least one
universal-role step: `objPath i body x y ↔ holds i x A ∧ holds i y B`. -/
def chainTopEndpoints (body : List OrientedRole) : Concept × Concept :=
  match splitAtTop body with
  | (_, []) => (.top, .top)
  | (pre, seg :: rest) =>
    let suf := (seg :: rest).getLast (List.cons_ne_nil seg rest)
    let mids := (seg :: rest).dropLast
    let lhs := mids.foldr
      (fun m acc => .conj (.some (topObjectProperty, false) (m.foldr Concept.some .top)) acc)
      (pre.foldr Concept.some .top)
    let rhs := (flipWord suf).foldr Concept.some .top
    (lhs, rhs)

/-! Constructive fresh role pair `(w₁, w₂)` and fresh anonymous individual `o` -/

def maxLen : List String → Nat
  | [] => 0
  | s :: ss => max s.length (maxLen ss)

theorem len_le_maxLen {s : String} {ss : List String} (h : s ∈ ss) :
    s.length ≤ maxLen ss := by
  induction ss with
  | nil => cases h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

def padChar : Nat → String → String
  | 0, acc => acc
  | n + 1, acc => padChar n (acc.push 'x')

theorem padChar_length (n : Nat) (acc : String) :
    (padChar n acc).length = acc.length + n := by
  induction n generalizing acc with
  | zero => simp [padChar]
  | succ n ih => simp only [padChar, ih, String.length_push]; omega

def freshRole1 (p : Problem) : IRI :=
  let forbidden := topObjectProperty :: bottomObjectProperty :: p.objProps
  padChar (maxLen forbidden + 1) "urn:sabrina:tc:"

def freshRole2 (p : Problem) : IRI :=
  let forbidden := topObjectProperty :: bottomObjectProperty :: p.objProps
  padChar (maxLen forbidden + 2) "urn:sabrina:tc:"

def indLocalIds (p : Problem) : List String :=
  p.allIndividuals.filterMap fun
    | .anonymous _ lid => Option.some lid
    | .named _ => none

def freshAnonInd (p : Problem) : Individual :=
  .anonymous "urn:sabrina:tc" (padChar (maxLen (indLocalIds p) + 1) "o")

theorem freshRole1_not_forbidden (p : Problem) :
    freshRole1 p ∉ topObjectProperty :: bottomObjectProperty :: p.objProps := by
  intro hm
  have hle := len_le_maxLen hm
  have hlen : (freshRole1 p).length =
      "urn:sabrina:tc:".length +
      (maxLen (topObjectProperty :: bottomObjectProperty :: p.objProps) + 1) :=
    padChar_length _ _
  omega

theorem freshRole2_not_forbidden (p : Problem) :
    freshRole2 p ∉ topObjectProperty :: bottomObjectProperty :: p.objProps := by
  intro hm
  have hle := len_le_maxLen hm
  have hlen : (freshRole2 p).length =
      "urn:sabrina:tc:".length +
      (maxLen (topObjectProperty :: bottomObjectProperty :: p.objProps) + 2) :=
    padChar_length _ _
  omega

/-- Expand an interpretation with fresh roles `w₁, w₂` and fresh anonymous
individual `o` witnessing a product chain `A × B ⊑ head`, while preserving
`named`, `Data`, `classes`, `dataProperties`, and all existing roles/individuals. -/
def withTopChainWitness (i : Interpretation datatypeMap)
    (w₁ w₂ : IRI) (o : Individual) (A B : Concept) (x₀ : i.Object)
    (hw1_nt : w₁ ≠ topObjectProperty) (hw1_nb : w₁ ≠ bottomObjectProperty)
    (hw2_nt : w₂ ≠ topObjectProperty) (hw2_nb : w₂ ≠ bottomObjectProperty)
    (ho_anon : ∀ name, o ≠ .named name) :
    Interpretation datatypeMap :=
  { i with
    objectProperties := fun r x y =>
      if r = w₁ then holds i x A ∧ y = x₀
      else if r = w₂ then x = x₀ ∧ holds i y B
      else i.objectProperties r x y
    individuals := fun ind => if ind = o then x₀ else i.individuals ind
    namedIndividual := fun a => by simp [(ho_anon a).symm, i.namedIndividual a]
    topObjectExt := fun x y => by simp [hw1_nt.symm, hw2_nt.symm, i.topObjectExt x y]
    bottomObjectExt := fun x y => by simp [hw1_nb.symm, hw2_nb.symm, i.bottomObjectExt x y] }

/-- Replace one chain `c` (at `p.chains = pre ++ c :: post`) whose body contains
`owl:topObjectProperty` with a nominal bridge `A ⊑ ∃w₁.{o}`, `B ⊑ ∃w₂⁻.{o}`,
`w₁ ∘ w₂ ⊑ c.head` using fresh ordinary roles `w₁, w₂` and fresh anonymous `o`. -/
def replaceTopChainWith (p : Problem) (pre : List Chain) (c : Chain) (post : List Chain)
    (w₁ w₂ : IRI) (o : Individual) : Problem :=
  let (A, B) := chainTopEndpoints c.body
  { p with
    tbox := ⟨A, .some (w₁, false) (.nom o true)⟩ ::
            ⟨B, .some (w₂, true) (.nom o true)⟩ :: p.tbox
    chains := pre ++ Chain.named [w₁, w₂] c.head :: post }

def replaceTopChainAt (p : Problem) (pre : List Chain) (c : Chain) (post : List Chain) : Problem :=
  replaceTopChainWith p pre c post (freshRole1 p) (freshRole2 p) (freshAnonInd p)

private theorem replaceTopChainAt_count_lt {p : Problem} {pre post : List Chain} {c : Chain}
    (hsplit : p.chains = pre ++ c :: post) (htop : hasTopInBody c = true) :
    ((replaceTopChainAt p pre c post).chains.filter hasTopInBody).length <
      (p.chains.filter hasTopInBody).length := by
  have hnt1 : (freshRole1 p == topObjectProperty) = false :=
    beq_false_of_ne (fun h => freshRole1_not_forbidden p (h ▸ List.mem_cons_self ..))
  have hnt2 : (freshRole2 p == topObjectProperty) = false :=
    beq_false_of_ne (fun h => freshRole2_not_forbidden p (h ▸ List.mem_cons_self ..))
  have hnew : hasTopInBody (Chain.named [freshRole1 p, freshRole2 p] c.head) = false := by
    simp [hasTopInBody, Chain.named, hnt1, hnt2]
  simp only [replaceTopChainAt, replaceTopChainWith, List.filter_append, List.filter_cons, hnew,
    Bool.false_eq_true, ↓reduceIte, List.length_append]
  rw [hsplit]
  simp only [List.filter_append, List.filter_cons, htop, ↓reduceIte,
    List.length_append, List.length_cons]
  omega

/-! Fast nominal-free expansion for non-simple, key-free, sink product chains -/

def Concept.noSimpleRole (h : IRI) : Concept → Bool
  | .conj a b | .disj a b => a.noSimpleRole h && b.noSimpleRole h
  | .some _ c | .all _ c => c.noSimpleRole h
  | .min _ r c | .max _ r c => !(r.1 == h) && c.noSimpleRole h
  | .self r _ => !(r.1 == h)
  | _ => true

/-- Expand every existential/universal restriction over `h` under `h ↦ h ∪ (A × B)`. -/
def Concept.expandProdRole (h : IRI) (A B : Concept) : Concept → Concept
  | .conj a b => .conj (Concept.expandProdRole h A B a) (Concept.expandProdRole h A B b)
  | .disj a b => .disj (Concept.expandProdRole h A B a) (Concept.expandProdRole h A B b)
  | .some r c =>
    let c' := Concept.expandProdRole h A B c
    if r.1 == h then
      if r.2 then
        .disj (.some r c') (.conj B (.some (topObjectProperty, false) (.conj A c')))
      else
        .disj (.some r c') (.conj A (.some (topObjectProperty, false) (.conj B c')))
    else .some r c'
  | .all r c =>
    let c' := Concept.expandProdRole h A B c
    if r.1 == h then
      if r.2 then
        .conj (.all r c') (.disj B.dual (.all (topObjectProperty, false) (.disj A.dual c')))
      else
        .conj (.all r c') (.disj A.dual (.all (topObjectProperty, false) (.disj B.dual c')))
    else .all r c'
  | .min n r c => .min n r (Concept.expandProdRole h A B c)
  | .max n r c => .max n r (Concept.expandProdRole h A B c)
  | c => c

def canExpandTopChain (p : Problem) (pre : List Chain) (c : Chain) (post : List Chain) : Bool :=
  let h := c.head
  let A := (chainTopEndpoints c.body).1
  let B := (chainTopEndpoints c.body).2
  !(h == topObjectProperty) &&
  !(h == bottomObjectProperty) &&
  !A.objProps.contains h &&
  !B.objProps.contains h &&
  p.root.noSimpleRole h &&
  p.tbox.all (fun q => q.sub.noSimpleRole h && q.sup.noSimpleRole h) &&
  p.keys.all (fun k => k.cls.noSimpleRole h && k.objProps.all (fun r => !(r.1 == h))) &&
  p.classAssertions.all (fun ac => ac.2.noSimpleRole h) &&
  !p.chars.irreflexive.contains h &&
  !p.chars.asymmetric.contains h &&
  p.chars.disjoint.all (fun rs => !(rs.1.1 == h) && !(rs.2.1 == h)) &&
  p.rules.all (fun rs => !(rs.1.1 == h)) &&
  (pre ++ post).all (fun c' => c'.body.all (fun r => !(r.1 == h)))

/-- Eliminate a product chain `A × B ⊑ h` without introducing fresh nominals
or roles by expanding `h ↦ h ∪ (A × B)` directly in concepts and negative
object property assertions. -/
def expandTopChainAt (p : Problem) (pre : List Chain) (c : Chain) (post : List Chain) : Problem :=
  let h := c.head
  let A := (chainTopEndpoints c.body).1
  let B := (chainTopEndpoints c.body).2
  let f := Concept.expandProdRole h A B
  let extraNeg := p.negObjAssertions.filterMap fun (r, a, b) =>
    if r == h then
      Option.some (a, .disj A.dual (.all (topObjectProperty, false) (.disj (.nom b false) B.dual)))
    else none
  { p with
    root := f p.root
    tbox := p.tbox.map fun q => ⟨f q.sub, f q.sup⟩
    chains := pre ++ post
    keys := p.keys.map fun k => { k with cls := f k.cls }
    classAssertions := p.classAssertions.map (fun ac => (ac.1, f ac.2)) ++ extraNeg }

def addProdRole (i : Interpretation datatypeMap) (h : IRI) (A B : Concept)
    (hnt : h ≠ topObjectProperty) (hnb : h ≠ bottomObjectProperty) :
    Interpretation datatypeMap :=
  { i with
    objectProperties := fun r x y =>
      if r = h then i.objectProperties h x y ∨ (holds i x A ∧ holds i y B)
      else i.objectProperties r x y
    topObjectExt := fun x y => by simp [hnt.symm, i.topObjectExt x y]
    bottomObjectExt := fun x y => by simp [hnb.symm, i.bottomObjectExt x y] }

private theorem expandTopChainAt_count_lt {p : Problem} {pre post : List Chain} {c : Chain}
    (hsplit : p.chains = pre ++ c :: post) (htop : hasTopInBody c = true) :
    ((expandTopChainAt p pre c post).chains.filter hasTopInBody).length <
      (p.chains.filter hasTopInBody).length := by
  simp only [expandTopChainAt, List.filter_append, List.length_append]
  rw [hsplit]
  simp only [List.filter_append, List.filter_cons, htop, ↓reduceIte,
    List.length_append, List.length_cons]
  omega

def lowerTopChainStep (p : Problem) (pre : List Chain) (c : Chain) (post : List Chain) : Problem :=
  if canExpandTopChain p pre c post then expandTopChainAt p pre c post
  else replaceTopChainAt p pre c post

private theorem lowerTopChainStep_count_lt {p : Problem} {pre post : List Chain} {c : Chain}
    (hsplit : p.chains = pre ++ c :: post) (htop : hasTopInBody c = true) :
    ((lowerTopChainStep p pre c post).chains.filter hasTopInBody).length <
      (p.chains.filter hasTopInBody).length := by
  unfold lowerTopChainStep
  split
  · exact expandTopChainAt_count_lt hsplit htop
  · exact replaceTopChainAt_count_lt hsplit htop

/-- Exhaustively eliminate every chain whose body contains `owl:topObjectProperty`,
expanding sink non-simple chains directly via `expandTopChainAt` and falling back
to the nominal bridge `replaceTopChainAt` when the head feeds further role axioms
or `HasKey`. -/
def Problem.lowerTopChains (p : Problem) : Problem :=
  match h : splitFirst hasTopInBody p.chains with
  | none => p
  | Option.some (pre, c, post) =>
    have hs := splitFirst_some h
    have _ : ((lowerTopChainStep p pre c post).chains.filter hasTopInBody).length <
        (p.chains.filter hasTopInBody).length :=
      lowerTopChainStep_count_lt hs.1 hs.2
    (lowerTopChainStep p pre c post).lowerTopChains
termination_by (p.chains.filter hasTopInBody).length

/-- Structural invariant preserved across every step of `Problem.lowerTopChains`. -/
structure TopChainInv (p : Problem) : Prop where
  root : p.root.isSROIQDWithTop = true
  tbox : ∀ q ∈ p.tbox, q.sub.isSROIQDWithTop = true ∧ q.sup.isSROIQDWithTop = true
  rules : ∀ rs ∈ p.rules, isCoreObjPropIRI rs.1.1 = true ∧ isCoreObjPropIRI rs.2.1 = true
  chains : ∀ c ∈ p.chains, isCoreObjPropIRI c.head = true ∧ 2 ≤ c.body.length ∧
    ∀ r ∈ c.body, isObjPropOrTop r.1 = true
  reflexive : ∀ r ∈ p.chars.reflexive, isCoreObjPropIRI r = true
  irreflexive : ∀ r ∈ p.chars.irreflexive, isCoreObjPropIRI r = true
  asymmetric : ∀ r ∈ p.chars.asymmetric, isCoreObjPropIRI r = true
  disjoint : ∀ rs ∈ p.chars.disjoint, isCoreObjPropIRI rs.1.1 = true ∧ isCoreObjPropIRI rs.2.1 = true
  classAssertions : ∀ ac ∈ p.classAssertions, ac.2.isSROIQDWithTop = true
  objAssertions : ∀ rab ∈ p.objAssertions, isCoreObjPropIRI rab.1 = true
  negObjAssertions : ∀ rab ∈ p.negObjAssertions, isCoreObjPropIRI rab.1 = true
  keys : ∀ k ∈ p.keys, k.cls.isSROIQDWithTop = true ∧
    (∀ r ∈ k.objProps, isCoreObjPropIRI r.1 = true) ∧
    (∀ dp ∈ k.dataProps, isCoreDataPropIRI dp = true)
  subData : ∀ rs ∈ p.subData, isCoreDataPropIRI rs.1 = true ∧ isCoreDataPropIRI rs.2 = true
  disjointData : ∀ rs ∈ p.disjointData, isCoreDataPropIRI rs.1 = true ∧ isCoreDataPropIRI rs.2 = true
  funcData : ∀ dp ∈ p.funcData, isCoreDataPropIRI dp = true
  dataRanges : ∀ rd ∈ p.dataRanges, isCoreDataPropIRI rd.1 = true ∧ rd.2.isSROIQD = true
  dataAssertions : ∀ dal ∈ p.dataAssertions, isCoreDataPropIRI dal.1 = true ∧
    (Sabrina.OWL2.Datatypes.decodeLiteral dal.2.2).isSome = true
  negDataAssertions : ∀ dal ∈ p.negDataAssertions, isCoreDataPropIRI dal.1 = true ∧
    (Sabrina.OWL2.Datatypes.decodeLiteral dal.2.2).isSome = true
  simple : p.checkSimple = true
  ranked : ∃ rank : Rank,
    Sabrina.RoleChains.Ranked rank p.rules (p.chains.filter fun c => !hasTopInBody c)

/-! ### 5. Composed verified decision adapter (`decideWithTopRoleAxioms?`) -/

/-- Complete verified lowering pass for bottom properties, recursive chain aliases,
universal-role closure, non-chain universal role axioms, and universal-role chain bodies. -/
def Problem.lowerAllTopRoleAxioms (p : Problem) : Problem :=
  p.lowerBottom.lowerChainAliases.collapseUnivRoles.lowerTopRoleAxioms.lowerTopChains.lowerChainAliases

namespace Termination.BlockedForest

/-- Unified verified fuel-free decision adapter supporting `owl:topObjectProperty`
(and its inverse) across class restrictions, unary role inclusions, role
characteristics, `HasKey`, object property assertions, and role chain bodies,
together with OWL 2 DL §11.1–§11.2 simplicity validation, bottom-property
elimination, and recursive chain-alias lowering. -/
def decideWithTopRoleAxioms? (o : Ontology) : Option Bool :=
  (Normalize.normalizeWithDefs o).bind fun (_, p) =>
    if p.root = .top ∧ p.checkSimpleWithTop = true then
      let q := p.lowerAllTopRoleAxioms
      (findRank q.rules q.chains).bind fun rank =>
        if h : q.isSROIQDWithTop rank = true then
          Option.some (decideSROIQDWithTopBool h)
        else none
    else none

end Termination.BlockedForest
end Sabrina.OWL2.SROIQD
