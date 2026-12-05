import Sabrina.Services.ABox.Materialize
import Sabrina.Procedures.Classification.CoupledClassifier

/-!
# Materialization by the saturation-coupled classifier (`CoupledMaterialize`)

Materializes an ontology with **one** `classifyCoupled` call instead of one tableau run per
candidate axiom (`Materialize.materializeWith`, which this file leaves untouched).

Every query becomes a subsumption between fresh class names `nm k` (prefix
`urn:sabrina:coupledmat:`) added to the ontology by definitions:

| query                | fresh definition                    | subsumption          |
|----------------------|-------------------------------------|----------------------|
| `C(a)`               | `N_a ≡ {a}`                         | `N_a ⊑ C`            |
| `a = b`              | `N_a ≡ {a}`, `N_b ≡ {b}`            | `N_a ⊑ N_b`          |
| `r ⊑ s`              | `P_r ≡ ∃r.A`, `P_s ≡ ∃s.A`, `A` fresh | `P_r ⊑ P_s`        |
| `r(a,b)`             | `∃r.N_b ⊑ E_{r,b}`                  | `N_a ⊑ E_{r,b}`      |
| `dp(a,v)`            | `∃dp.{v} ⊑ V_{dp,v}`                | `N_a ⊑ V_{dp,v}`     |

The fresh names are a conservative extension (`withDefs`: reinterpret every fresh name by
its definition), so each subsumption is entailed by the extended ontology iff the original
query is entailed by `o`. `classifyCoupled_sound_complete` then gives soundness **and**
completeness of every output category (`coupledMatCore_sound_complete`). Property assertions are
decided exactly for every candidate pair `(r, b)` / `(dp, v)` handed in; the wrapper builds
these candidates from the told role/data-property closure.
-/

namespace Sabrina.OWL2.CoupledMaterialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.RoleAbsorption
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery (axiomAnonDocs classAnonDocs indAnonDocs axiomHolds_withAnonymous_agree)

/-! ### 1. Fresh names -/

def pre : String := "urn:sabrina:coupledmat:"

def nm (k : Nat) : IRI := pre ++ Nat.repr k

theorem nm_inj {j k : Nat} (h : nm j = nm k) : j = k :=
  Nat.repr_injective ((String.append_right_inj pre).mp h)

theorem nm_startsWith (k : Nat) : (nm k).startsWith pre = true := by
  simp [nm]

/-! ### 2. Definitions of fresh names -/

inductive Def where
  | ind (a : IRI)
  | prop (r : IRI)
  | objVal (r : IRI) (kb : Nat) (b : IRI)
  | dataVal (dp : IRI) (l : Literal)
  deriving Inhabited

/-- The class expression a fresh name is interpreted as. -/
def Def.sem : Def → ClassExpr
  | .ind a => .oneOf [.named a]
  | .prop r => .objectSome (.named r) (.named (nm 0))
  | .objVal r _ b => .objectSome (.named r) (.oneOf [.named b])
  | .dataVal dp l => .dataValue dp l

/-- The axiom introducing the fresh name `nm k`. -/
def Def.ax (k : Nat) : Def → Axiom
  | .ind a => .equivalentClasses [.named (nm k), .oneOf [.named a]]
  | .prop r => .equivalentClasses [.named (nm k), .objectSome (.named r) (.named (nm 0))]
  | .objVal r kb _ => .subClassOf (.objectSome (.named r) (.named (nm kb))) (.named (nm k))
  | .dataVal dp l => .subClassOf (.dataValue dp l) (.named (nm k))

def defAxioms : List Def → Nat → List Axiom
  | [], _ => []
  | d :: ds, k => d.ax k :: defAxioms ds (k + 1)

def lookupDef : List Def → Nat → IRI → Option Def
  | [], _, _ => none
  | d :: ds, k, c => if nm k == c then some d else lookupDef ds (k + 1) c

theorem lookupDef_nm : ∀ (ds : List Def) (s i : Nat), lookupDef ds s (nm (s + i)) = ds[i]?
  | [], _, _ => rfl
  | d :: ds, s, i => by
    unfold lookupDef
    cases i with
    | zero => simp
    | succ i =>
      have hne : (nm s == nm (s + (i + 1))) = false := by
        cases hb : (nm s == nm (s + (i + 1)))
        · rfl
        · have := nm_inj (beq_iff_eq.mp hb); omega
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ]
      have := lookupDef_nm ds (s + 1) i
      rw [show s + 1 + i = s + (i + 1) by omega] at this
      exact this

theorem lookupDef_some : ∀ {ds : List Def} {s : Nat} {c : IRI} {d : Def},
    lookupDef ds s c = some d → ∃ i, c = nm (s + i) ∧ ds[i]? = some d
  | [], _, _, _, h => by cases h
  | d' :: ds, s, c, d, h => by
    unfold lookupDef at h
    split at h
    · rename_i hc
      cases h
      exact ⟨0, (beq_iff_eq.mp hc).symm, by simp⟩
    · obtain ⟨i, hci, hi⟩ := lookupDef_some h
      exact ⟨i + 1, by rw [hci]; congr 1; omega, by simpa using hi⟩

theorem lookupDef_lt {ds : List Def} {s j : Nat} (hj : j < s) : lookupDef ds s (nm j) = none := by
  cases h : lookupDef ds s (nm j) with
  | none => rfl
  | some d =>
    obtain ⟨i, hci, _⟩ := lookupDef_some h
    have := nm_inj hci; omega

theorem defAx_mem : ∀ {ds : List Def} {s i : Nat} {d : Def},
    ds[i]? = some d → d.ax (s + i) ∈ defAxioms ds s
  | [], _, _, _, h => by cases h
  | d' :: ds, s, i, d, h => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [defAxioms]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have := defAx_mem (s := s + 1) h
      rw [show s + 1 + i = s + (i + 1) by omega] at this
      exact List.mem_cons_of_mem _ this

theorem mem_defAxioms : ∀ {ds : List Def} {s : Nat} {ax : Axiom},
    ax ∈ defAxioms ds s → ∃ i, ∃ d : Def, ds[i]? = some d ∧ ax = d.ax (s + i)
  | [], _, _, h => by simp [defAxioms] at h
  | d :: ds, s, ax, h => by
    simp only [defAxioms, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, d, by simp, by simp⟩
    · obtain ⟨i, d', hi, rfl⟩ := mem_defAxioms h
      exact ⟨i + 1, d', by simpa using hi, by congr 1; omega⟩

/-! ### 3. Reinterpreting all fresh names at once (`withDefs`) -/

section Transfer

variable {D : DatatypeMap}

/-- Reinterpret every class `c` with `P c = some e` as `e` (evaluated in `j`). -/
abbrev withDefs (j : Interpretation D) (P : IRI → Option ClassExpr) : Interpretation D :=
  { j with
    classes := fun c x =>
      if (c == thing || c == nothing) = true then j.classes c x
      else match P c with
        | some e => classHolds j x e
        | none => j.classes c x
    thingExt := fun x => by simp [j.thingExt x]
    nothingExt := fun x => by simp [j.nothingExt x] }

/-- `e` mentions no reinterpreted class. -/
def ExFree (P : IRI → Option ClassExpr) (e : ClassExpr) : Prop :=
  ∀ X, exprUsesClass X e = true → P X = none

/-- `ax` mentions no reinterpreted class. -/
def AxFree (P : IRI → Option ClassExpr) (ax : Axiom) : Prop :=
  ∀ X, axiomUsesClass X ax = true → P X = none

variable (j : Interpretation D) (P : IRI → Option ClassExpr)

theorem dataHolds_withDefs (y : j.Data) (r : DataRange) :
    dataHolds (withDefs j P) y r = dataHolds j y r := by
  induction r with
  | datatype _ | oneOf _ | restriction _ _ => rfl
  | complement a ih => exact congrArg Not ih
  | intersection a b iha ihb => exact propext (and_congr (iff_of_eq iha) (iff_of_eq ihb))
  | union a b iha ihb => exact propext (or_congr (iff_of_eq iha) (iff_of_eq ihb))

theorem objectHolds_withDefs (r : ObjectProperty) (x y : j.Object) :
    objectHolds (withDefs j P) r x y = objectHolds j r x y := by
  cases r <;> rfl

theorem rolePath_withDefs (rs : List ObjectProperty) (x y : j.Object) :
    rolePath (withDefs j P) rs x y ↔ rolePath j rs x y := by
  induction rs generalizing x with
  | nil => rfl
  | cons r tail ih => exact exists_congr fun z => and_congr Iff.rfl (ih z)

theorem classes_withDefs_none {c : IRI} (hc : P c = none) (x : j.Object) :
    (withDefs j P).classes c x ↔ j.classes c x := by
  show (if _ then _ else _) ↔ _
  simp [hc]

theorem classHolds_withDefs {c : ClassExpr} (h : ExFree P c) (x : j.Object) :
    classHolds (withDefs j P) x c ↔ classHolds j x c := by
  induction c generalizing x with
  | named iri =>
    exact classes_withDefs_none j P (h iri (by simp [exprUsesClass])) x
  | complement a ih =>
    exact not_congr (ih (fun X hX => h X hX) x)
  | intersection a b iha ihb =>
    exact and_congr (iha (fun X hX => h X (by simp [exprUsesClass, hX])) x)
      (ihb (fun X hX => h X (by simp [exprUsesClass, hX])) x)
  | union a b iha ihb =>
    exact or_congr (iha (fun X hX => h X (by simp [exprUsesClass, hX])) x)
      (ihb (fun X hX => h X (by simp [exprUsesClass, hX])) x)
  | oneOf _ | objectValue _ _ | objectSelf _ | dataValue _ _ => rfl
  | objectSome r a ih =>
    exact exists_congr fun y => and_congr Iff.rfl (ih (fun X hX => h X hX) y)
  | objectAll r a ih =>
    exact forall_congr' fun y => imp_congr Iff.rfl (ih (fun X hX => h X hX) y)
  | objectMin n r a ih =>
    have ih' := fun y => ih (fun X hX => h X hX) y
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mpr (hp y hy).2⟩⟩⟩
  | objectMax n r a ih =>
    have ih' := fun y => ih (fun X hX => h X hX) y
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mpr (hp y hy).2⟩⟩⟩
  | objectExact n r a ih =>
    have ih' := fun y => ih (fun X hX => h X hX) y
    have hAt : ∀ k, AtLeast k (fun y => objectHolds (withDefs j P) r x y ∧
            classHolds (withDefs j P) y a) ↔
        AtLeast k (fun y => objectHolds j r x y ∧ classHolds j y a) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (ih' y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))
  | dataSome dp d =>
    exact exists_congr fun y => and_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | dataAll dp d =>
    exact forall_congr' fun y => imp_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | dataMin n dp d =>
    have e := fun y => iff_of_eq (dataHolds_withDefs j P y d)
    exact ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mp (hp y hy).2⟩⟩,
           fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mpr (hp y hy).2⟩⟩⟩
  | dataMax n dp d =>
    have e := fun y => iff_of_eq (dataHolds_withDefs j P y d)
    exact not_congr
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mpr (hp y hy).2⟩⟩⟩
  | dataExact n dp d =>
    have e := fun y => iff_of_eq (dataHolds_withDefs j P y d)
    have hAt : ∀ k, AtLeast k (fun y => (withDefs j P).dataProperties dp x y ∧
            dataHolds (withDefs j P) y d) ↔
        AtLeast k (fun y => j.dataProperties dp x y ∧ dataHolds j y d) := fun k =>
      ⟨fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mp (hp y hy).2⟩⟩,
       fun ⟨xs, hl, hn, hp⟩ => ⟨xs, hl, hn, fun y hy => ⟨(hp y hy).1, (e y).mpr (hp y hy).2⟩⟩⟩
    exact and_congr (hAt n) (not_congr (hAt (n + 1)))

private theorem pairwise_withDefs {cs : List ClassExpr} (h : ∀ c ∈ cs, ExFree P c) :
    (cs.Pairwise fun a b => ∀ x, ¬ (classHolds (withDefs j P) x a ∧ classHolds (withDefs j P) x b)) ↔
    (cs.Pairwise fun a b => ∀ x, ¬ (classHolds j x a ∧ classHolds j x b)) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.pairwise_cons]
    refine and_congr (forall₂_congr fun d hd => forall_congr' fun x => not_congr ?_)
      (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    exact and_congr (classHolds_withDefs j P (h c List.mem_cons_self) x)
      (classHolds_withDefs j P (h d (List.mem_cons_of_mem _ hd)) x)

theorem axiomHolds_withDefs {ax : Axiom} (h : AxFree P ax) :
    axiomHolds (withDefs j P) ax ↔ axiomHolds j ax := by
  have hl : ∀ {cs : List ClassExpr} {X : IRI} {c : ClassExpr}, c ∈ cs → exprUsesClass X c = true →
      cs.any (exprUsesClass X) = true := fun hc hX => List.any_eq_true.mpr ⟨_, hc, hX⟩
  cases ax with
  | subClassOf a b =>
    exact forall_congr' fun x => imp_congr
      (classHolds_withDefs j P (fun X hX => h X (by simp [axiomUsesClass, hX])) x)
      (classHolds_withDefs j P (fun X hX => h X (by simp [axiomUsesClass, hX])) x)
  | equivalentClasses cs =>
    have hm : ∀ c ∈ cs, ExFree P c := fun c hc X hX => h X (by simp only [axiomUsesClass]; exact hl hc hX)
    exact forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun x =>
      iff_congr (classHolds_withDefs j P (hm a ha) x) (classHolds_withDefs j P (hm b hb) x)
  | disjointClasses cs =>
    exact pairwise_withDefs j P fun c hc X hX => h X (by simp only [axiomUsesClass]; exact hl hc hX)
  | disjointUnion head cs =>
    have hm : ∀ c ∈ cs, ExFree P c := fun c hc X hX =>
      h X (by simp only [axiomUsesClass, Bool.or_eq_true]; exact Or.inr (hl hc hX))
    have hhead : P head = none := h head (by simp [axiomUsesClass])
    refine and_congr (forall_congr' fun x => iff_congr (classes_withDefs_none j P hhead x) ?_)
      (pairwise_withDefs j P hm)
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨c, hc, (classHolds_withDefs j P (hm c hc) x).mp hx⟩,
           fun ⟨c, hc, hx⟩ => ⟨c, hc, (classHolds_withDefs j P (hm c hc) x).mpr hx⟩⟩
  | objectPropertyDomain r c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withDefs j P (fun X hX => h X hX) x)
  | objectPropertyRange r c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withDefs j P (fun X hX => h X hX) y)
  | dataPropertyDomain dp c =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (classHolds_withDefs j P (fun X hX => h X hX) x)
  | dataPropertyRange dp d =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | datatypeDefinition dt d =>
    exact forall_congr' fun y => iff_congr Iff.rfl (iff_of_eq (dataHolds_withDefs j P y d))
  | hasKey c os ds =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (classHolds_withDefs j P (fun X hX => h X hX) x)
        (imp_congr (classHolds_withDefs j P (fun X hX => h X hX) y) Iff.rfl)
  | classAssertion c a =>
    exact classHolds_withDefs j P (fun X hX => h X hX) (j.individuals a)
  | subObjectPropertyChain rs s =>
    exact forall_congr' fun x => forall_congr' fun y =>
      imp_congr (rolePath_withDefs j P rs x y) Iff.rfl
  | _ => rfl

end Transfer

/-! ### 4. Entailment of anonymous-free queries, per interpretation -/

section Entail

variable {D : DatatypeMap}

theorem withAnonymous_self (i : Interpretation D) :
    i.withAnonymous (fun d k => i.individuals (.anonymous d k)) = i := by
  cases i
  simp only [Interpretation.withAnonymous]
  congr
  funext a
  cases a <;> rfl

theorem holds_of_entails {o : Ontology} {q : Axiom} (hq : axiomAnonDocs q = [])
    (hent : Entails D o [q]) {J : Interpretation D} (hJ : satisfies J o) : axiomHolds J q := by
  obtain ⟨assign', hs'⟩ := hent J (satisfies_models hJ)
  have h1 := hs' q (List.mem_singleton.mpr rfl)
  have h2 := (axiomHolds_withAnonymous_agree J (a1 := fun d k => J.individuals (.anonymous d k))
    (a2 := assign') (ax := q) (fun d hd => by simp [hq] at hd)).mpr h1
  rwa [withAnonymous_self] at h2

theorem entails_of_holds {o : Ontology} {q : Axiom}
    (h : ∀ J : Interpretation D, satisfies J o → axiomHolds J q) : Entails D o [q] := by
  rintro i ⟨assign, hs⟩
  exact ⟨assign, fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact h _ hs⟩

end Entail

/-! ### 5. The extended ontology and its reductions -/

/-- Interpretation of fresh names: position `i` of `ds` is the name `nm (1 + i)`. -/
def defP (ds : List Def) : IRI → Option ClassExpr := fun c => (lookupDef ds 1 c).map Def.sem

/-- Every `objVal` entry points at the position of an `ind` entry for its value. -/
def WFDefs (ds : List Def) : Prop :=
  ∀ (i : Nat) (r : IRI) (kb : Nat) (b : IRI), ds[i]? = some (Def.objVal r kb b) → ∃ i', kb = 1 + i' ∧ ds[i']? = some (Def.ind b)

/-- Side conditions making the fresh names conservative over `o`. -/
structure Fresh (o : Ontology) (ds : List Def) : Prop where
  ont : ∀ ax ∈ o, axiomUsesPrefix pre ax = false
  thing : thing.startsWith pre = false
  nothing : nothing.startsWith pre = false
  wf : WFDefs ds

section Reductions

variable {D : DatatypeMap} {o : Ontology} {ds : List Def}

theorem defP_some_prefix {c : IRI} {e : ClassExpr} (h : defP ds c = some e) :
    c.startsWith pre = true := by
  simp only [defP, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, _⟩ := h
  obtain ⟨i, rfl, _⟩ := lookupDef_some hd
  exact nm_startsWith _

theorem defP_none_of_not_prefix {c : IRI} (h : c.startsWith pre = false) : defP ds c = none := by
  cases hc : defP ds c with
  | none => rfl
  | some e => rw [defP_some_prefix hc] at h; cases h

theorem axFree_of_prefix {ax : Axiom} (h : axiomUsesPrefix pre ax = false) : AxFree (defP ds) ax := by
  intro X hX
  cases hp : X.startsWith pre with
  | false => exact defP_none_of_not_prefix hp
  | true => rw [axiomUsesClass_of_prefix hp h] at hX; cases hX

theorem exFree_named {c : IRI} (h : c.startsWith pre = false) :
    ExFree (defP ds) (.named c) := by
  intro X hX
  simp only [exprUsesClass, beq_iff_eq] at hX
  subst hX
  exact defP_none_of_not_prefix h

theorem not_thing_nm (hF : Fresh o ds) (k : Nat) : (nm k == thing || nm k == nothing) = false := by
  have h1 : (nm k == thing) = false := by
    cases h : (nm k == thing)
    · rfl
    · have := nm_startsWith k; rw [beq_iff_eq.mp h, hF.thing] at this; cases this
  have h2 : (nm k == nothing) = false := by
    cases h : (nm k == nothing)
    · rfl
    · have := nm_startsWith k; rw [beq_iff_eq.mp h, hF.nothing] at this; cases this
  simp [h1, h2]

theorem defP_nm {i : Nat} {d : Def} (hd : ds[i]? = some d) : defP ds (nm (1 + i)) = some d.sem := by
  simp [defP, lookupDef_nm ds 1 i, hd]

theorem defP_nm0 : defP ds (nm 0) = none := by
  simp [defP, lookupDef_lt (ds := ds) (show 0 < 1 by omega)]

theorem classes_withDefs_nm (hF : Fresh o ds) (j : Interpretation D) {i : Nat} {d : Def}
    (hd : ds[i]? = some d) (x : j.Object) :
    (withDefs j (defP ds)).classes (nm (1 + i)) x ↔ classHolds j x d.sem := by
  change (if (nm (1 + i) == thing || nm (1 + i) == nothing) = true then j.classes (nm (1 + i)) x
    else match defP ds (nm (1 + i)) with
      | some e => classHolds j x e
      | none => j.classes (nm (1 + i)) x) ↔ _
  rw [not_thing_nm hF]
  simp only [Bool.false_eq_true, ↓reduceIte, defP_nm hd]

theorem sem_free (d : Def) : ExFree (defP ds) d.sem := by
  intro X hX
  cases d with
  | ind a => simp [Def.sem, exprUsesClass] at hX
  | prop r =>
    simp only [Def.sem, exprUsesClass, beq_iff_eq] at hX
    subst hX; exact defP_nm0
  | objVal r kb b => simp [Def.sem, exprUsesClass] at hX
  | dataVal dp l => simp [Def.sem, exprUsesClass] at hX

private theorem equiv2 {J : Interpretation D} {a b : ClassExpr}
    (h : ∀ x, classHolds J x a ↔ classHolds J x b) : axiomHolds J (.equivalentClasses [a, b]) := by
  intro c1 hc1 c2 hc2 x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1 hc2
  rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
  · exact Iff.rfl
  · exact h x
  · exact (h x).symm
  · exact Iff.rfl

/-- Conservativity: every model of `o` extends to a model of the definitions plus `o`. -/
theorem satisfies_ext (hF : Fresh o ds) {j : Interpretation D} (hj : satisfies j o) :
    satisfies (withDefs j (defP ds)) (defAxioms ds 1 ++ o) := by
  intro ax hax
  rcases List.mem_append.mp hax with hd | ho
  · obtain ⟨i, d, hi, rfl⟩ := mem_defAxioms hd
    have hX := classes_withDefs_nm hF j hi
    cases d with
    | ind a =>
      refine equiv2 fun x => ?_
      exact (hX x).trans (classHolds_withDefs j _ (sem_free (.ind a)) x).symm
    | prop r =>
      refine equiv2 fun x => ?_
      exact (hX x).trans (classHolds_withDefs j _ (sem_free (.prop r)) x).symm
    | objVal r kb b =>
      obtain ⟨i', rfl, hi'⟩ := hF.wf i r kb b hi
      intro x hx
      apply (hX x).mpr
      obtain ⟨y, hxy, hy⟩ := hx
      have hy' := (classes_withDefs_nm hF j hi' y).mp hy
      exact ⟨y, (objectHolds_withDefs j _ _ x y).mp hxy, hy'⟩
    | dataVal dp l =>
      intro x hx
      exact (hX x).mpr hx
  · exact (axiomHolds_withDefs j _ (axFree_of_prefix (hF.ont ax ho))).mpr (hj ax ho)

theorem sat_ext_iff (hF : Fresh o ds) :
    Satisfiable D (defAxioms ds 1 ++ o) ↔ Satisfiable D o := by
  constructor
  · rintro ⟨i, assign, hs⟩
    exact ⟨i, assign, fun a ha => hs a (List.mem_append_right _ ha)⟩
  · rintro ⟨i, assign, hs⟩
    exact ⟨_, satisfies_models (satisfies_ext hF hs)⟩

private theorem sat_of_ext {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o)) :
    satisfies J o := fun a ha => hJ a (List.mem_append_right _ ha)

private theorem defHolds {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {d : Def} (hi : ds[i]? = some d) : axiomHolds J (d.ax (1 + i)) :=
  hJ _ (List.mem_append_left _ (defAx_mem hi))

theorem ind_iff {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {a : IRI} (hi : ds[i]? = some (.ind a)) (x : J.Object) :
    J.classes (nm (1 + i)) x ↔ J.individuals (.named a) = x := by
  have h := defHolds hJ hi (.named (nm (1 + i))) (by simp) (.oneOf [.named a]) (by simp [Def.ax]) x
  simpa [classHolds] using h

theorem prop_iff {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {r : IRI} (hi : ds[i]? = some (.prop r)) (x : J.Object) :
    J.classes (nm (1 + i)) x ↔ ∃ y, J.objectProperties r x y ∧ J.classes (nm 0) y := by
  have h := defHolds hJ hi (.named (nm (1 + i))) (by simp)
    (.objectSome (.named r) (.named (nm 0))) (by simp [Def.ax]) x
  simpa [classHolds, objectHolds] using h

theorem objVal_imp (hF : Fresh o ds) {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {r : IRI} {kb : Nat} {b : IRI} (hi : ds[i]? = some (.objVal r kb b)) (x : J.Object)
    (hx : J.objectProperties r x (J.individuals (.named b))) : J.classes (nm (1 + i)) x := by
  obtain ⟨i', rfl, hi'⟩ := hF.wf i r kb b hi
  exact defHolds hJ hi x ⟨_, hx, (ind_iff hJ hi' _).mpr rfl⟩

theorem dataVal_imp {J : Interpretation D} (hJ : satisfies J (defAxioms ds 1 ++ o))
    {i : Nat} {dp : IRI} {l : Literal} (hi : ds[i]? = some (.dataVal dp l)) (x : J.Object)
    (hx : J.dataProperties dp x (J.literalValue l)) : J.classes (nm (1 + i)) x :=
  defHolds hJ hi x hx

/-- Queries mentioning no fresh name are entailed by `o` and its extension alike. -/
theorem entails_free_iff (hF : Fresh o ds) {q : Axiom} (hq : axiomAnonDocs q = [])
    (hfree : AxFree (defP ds) q) :
    Entails D (defAxioms ds 1 ++ o) [q] ↔ Entails D o [q] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    exact (axiomHolds_withDefs J _ hfree).mp (holds_of_entails hq h hJ')
  · intro h
    exact entails_of_holds fun J hJ => holds_of_entails hq h (sat_of_ext hJ)

theorem entails_type_iff (hF : Fresh o ds) {i : Nat} {a C : IRI} (hi : ds[i]? = some (.ind a))
    (hC : C.startsWith pre = false) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named C)] ↔
      Entails D o [.classAssertion (.named C) (.named a)] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hX := (ind_iff hJ' hi _).mpr rfl
    have hCa : axiomHolds (withDefs J (defP ds)) (.classAssertion (.named C) (.named a)) := hsub _ hX
    exact (axiomHolds_withDefs J _ (show AxFree (defP ds) (.classAssertion (.named C) (.named a)) from
      fun X hX' => exFree_named hC X hX')).mp hCa
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hCa := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    rw [← (ind_iff hJ hi x).mp hx]
    exact hCa

theorem entails_same_iff (hF : Fresh o ds) {i k : Nat} {a b : IRI} (hi : ds[i]? = some (.ind a))
    (hk : ds[k]? = some (.ind b)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.sameIndividuals [.named a, .named b]] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hab : J.individuals (.named b) = J.individuals (.named a) :=
      (ind_iff hJ' hk _).mp (hsub _ ((ind_iff hJ' hi _).mpr rfl))
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact hab.symm
    · exact hab
    · rfl
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hs := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    have hxa := (ind_iff hJ hi x).mp hx
    have hab : J.individuals (.named a) = J.individuals (.named b) := hs _ (by simp) _ (by simp)
    exact (ind_iff hJ hk x).mpr (hab ▸ hxa)

theorem entails_subprop_iff (hF : Fresh o ds) {i k : Nat} {r s : IRI}
    (hi : ds[i]? = some (.prop r)) (hk : ds[k]? = some (.prop s)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.subObjectProperty (.named r) (.named s)] := by
  have hA1 : (thing == nm 0) = false := by
    cases h : (thing == nm 0)
    · rfl
    · have := nm_startsWith 0; rw [← beq_iff_eq.mp h, hF.thing] at this; cases this
  have hA2 : (nothing == nm 0) = false := by
    cases h : (nothing == nm 0)
    · rfl
    · have := nm_startsWith 0; rw [← beq_iff_eq.mp h, hF.nothing] at this; cases this
  have hOnt : ontologyUsesClass (nm 0) o = false := by
    unfold ontologyUsesClass
    rw [List.any_eq_false]
    intro ax hax hu
    rw [axiomUsesClass_of_prefix (nm_startsWith 0) (hF.ont ax hax)] at hu
    cases hu
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    intro x y hxy
    let J1 := withClass J (nm 0) hA1 hA2 (fun z => z = y)
    have hJ1 : satisfies J1 o := (satisfies_withClass_of_not_uses J (nm 0) hA1 hA2 _ hOnt).mpr hJ
    have hJ' := satisfies_ext hF hJ1
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hA : ∀ z, (withDefs J1 (defP ds)).classes (nm 0) z ↔ z = y := fun z =>
      (classes_withDefs_none J1 _ defP_nm0 z).trans (by simp [J1, withClass])
    have hPi : (withDefs J1 (defP ds)).classes (nm (1 + i)) x :=
      (prop_iff hJ' hi x).mpr ⟨y, hxy, (hA y).mpr rfl⟩
    obtain ⟨y', hxy', hy'⟩ := (prop_iff hJ' hk x).mp (hsub x hPi)
    rw [(hA y').mp hy'] at hxy'
    exact hxy'
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hrs := holds_of_entails (by simp [axiomAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    obtain ⟨y, hxy, hy⟩ := (prop_iff hJ hi x).mp hx
    exact (prop_iff hJ hk x).mpr ⟨y, hrs x y hxy, hy⟩

theorem entails_objAssert_iff (hF : Fresh o ds) {i k : Nat} {a r b : IRI} {kb : Nat}
    (hi : ds[i]? = some (.ind a)) (hk : ds[k]? = some (.objVal r kb b)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.objectAssertion (.named r) (.named a) (.named b)] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    have hE := (classes_withDefs_nm hF J hk _).mp (hsub _ ((ind_iff hJ' hi _).mpr rfl))
    obtain ⟨y, hy, ⟨b', hb', rfl⟩⟩ := hE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'
    exact hy
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hra := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    rw [← (ind_iff hJ hi x).mp hx]
    exact objVal_imp hF hJ hk _ hra

theorem entails_dataAssert_iff (hF : Fresh o ds) {i k : Nat} {a dp : IRI} {l : Literal}
    (hi : ds[i]? = some (.ind a)) (hk : ds[k]? = some (.dataVal dp l)) :
    Entails D (defAxioms ds 1 ++ o) [.subClassOf (.named (nm (1 + i))) (.named (nm (1 + k)))] ↔
      Entails D o [.dataAssertion dp (.named a) l] := by
  constructor
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hJ' := satisfies_ext hF hJ
    have hsub := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) h hJ'
    exact (classes_withDefs_nm hF J hk _).mp (hsub _ ((ind_iff hJ' hi _).mpr rfl))
  · intro h
    refine entails_of_holds fun J hJ => ?_
    have hda := holds_of_entails (by simp [axiomAnonDocs, indAnonDocs]) h (sat_of_ext hJ)
    intro x hx
    rw [← (ind_iff hJ hi x).mp hx]
    exact dataVal_imp hJ hk _ hda

end Reductions


/-! ### 6. The materializer core (`coupledMatCore`) -/

structure CoupledMatOut where
  consistent : Bool
  subsumptions : List (IRI × IRI)
  unsatisfiable : List IRI
  /-- `(individual, class)` -/
  types : List (IRI × IRI)
  sameAs : List (IRI × IRI)
  subProps : List (IRI × IRI)
  /-- `(role, subject, object)` -/
  objAsserts : List (IRI × IRI × IRI)
  /-- `(data property, subject, literal)` -/
  dataAsserts : List (IRI × IRI × Literal)
  deriving Inhabited

/-- Position of each individual (any position, if repeated). -/
def indIndex (inds : List IRI) : Std.HashMap IRI Nat :=
  inds.zipIdx.foldl (fun m p => m.insert p.1 p.2) {}

def buildDefs (inds props : List IRI) (objCands : List (IRI × IRI))
    (dataCands : List (IRI × Literal)) : List Def :=
  let idx := indIndex inds
  inds.map Def.ind ++ props.map Def.prop ++
  objCands.filterMap (fun rb => (idx[rb.2]?).map fun i => Def.objVal rb.1 (1 + i) rb.2) ++
  dataCands.map (fun dl => Def.dataVal dl.1 dl.2)

def checkWF (ds : List Def) : Bool :=
  let arr := ds.toArray
  ds.all fun d => match d with
    | .objVal _ kb b => decide (1 ≤ kb) && (match arr[kb - 1]? with
        | some (.ind b') => b' == b
        | _ => false)
    | _ => true

def posMap (n : Nat) : Std.HashMap IRI Nat :=
  (List.range n).foldl (fun m i => m.insert (nm (1 + i)) i) {}

def decode (pm : Std.HashMap IRI Nat) (arr : Array Def) (X : IRI) : Option Def :=
  match pm[X]? with
  | some i => if nm (1 + i) == X then arr[i]? else none
  | none => none

def typeOf (cs : Std.HashSet IRI) : Option Def → IRI → Option (IRI × IRI)
  | some (.ind a), Y => if cs.contains Y then some (a, Y) else none
  | _, _ => none

def sameOf : Option Def → Option Def → Option (IRI × IRI)
  | some (.ind a), some (.ind b) => if a == b then none else some (a, b)
  | _, _ => none

def subPropOf : Option Def → Option Def → Option (IRI × IRI)
  | some (.prop r), some (.prop s) => if r == s then none else some (r, s)
  | _, _ => none

def objOf : Option Def → Option Def → Option (IRI × IRI × IRI)
  | some (.ind a), some (.objVal r _ b) => some (r, a, b)
  | _, _ => none

def dataOf : Option Def → Option Def → Option (IRI × IRI × Literal)
  | some (.ind a), some (.dataVal dp l) => some (dp, a, l)
  | _, _ => none

/-- Guards that make the fresh names conservative and the decoding total. -/
def guards (o : Ontology) (classes inds : List IRI) (objCands : List (IRI × IRI)) (ds : List Def) : Bool :=
  let pm := posMap ds.length
  let indsSet := Std.HashSet.ofList inds
  let idx := indIndex inds
  o.all (fun ax => !axiomUsesPrefix pre ax) && !thing.startsWith pre && !nothing.startsWith pre &&
  classes.all (fun c => !c.startsWith pre) && checkWF ds &&
  (List.range ds.length).all (fun i => pm[nm (1 + i)]? == some i) &&
  objCands.all (fun rb => !indsSet.contains rb.2 || (idx[rb.2]?).isSome)

/-- Materialize with one `classifyCoupled` call over `o` plus fresh definitions. `none` when the
    guards fail or `classifyCoupled` cannot certify the extended ontology. -/
def coupledMatCore (o : Ontology) (classes inds props : List IRI) (objCands : List (IRI × IRI))
    (dataCands : List (IRI × Literal)) (numWorkers : Nat := 8)
    (params : SatGraph.Coupled.CoupledParams := {}) : Option CoupledMatOut :=
  let ds := buildDefs inds props objCands dataCands
  if guards o classes inds objCands ds then
    let names := classes ++ (List.range ds.length).map (fun i => nm (1 + i))
    match classifyCoupledTraced (defAxioms ds 1 ++ o) names numWorkers params with
    | none => none
    | some h =>
      if h.consistent then
        let cs := Std.HashSet.ofList classes
        let dec := decode (posMap ds.length) ds.toArray
        some {
          consistent := true
          subsumptions := h.subsumptions.filter fun p => cs.contains p.1 && cs.contains p.2
          unsatisfiable := h.unsatisfiable.filter fun c => cs.contains c
          types := h.subsumptions.filterMap fun p => typeOf cs (dec p.1) p.2
          sameAs := h.subsumptions.filterMap fun p => sameOf (dec p.1) (dec p.2)
          subProps := h.subsumptions.filterMap fun p => subPropOf (dec p.1) (dec p.2)
          objAsserts := h.subsumptions.filterMap fun p => objOf (dec p.1) (dec p.2)
          dataAsserts := h.subsumptions.filterMap fun p => dataOf (dec p.1) (dec p.2)
        }
      else
        some { consistent := false, subsumptions := [], unsatisfiable := [], types := [],
               sameAs := [], subProps := [], objAsserts := [], dataAsserts := [] }
  else none

/-! ### 7. Correctness of the core -/

section CoreProof

theorem typeOf_eq_some {cs : Std.HashSet IRI} {x : Option Def} {Y a C : IRI} :
    typeOf cs x Y = some (a, C) ↔ x = some (.ind a) ∧ cs.contains Y = true ∧ C = Y := by
  rcases x with _ | ⟨a' | _ | _ | _⟩ <;> simp only [typeOf, reduceCtorEq, false_and, false_iff,
    Option.some.injEq, Def.ind.injEq, not_false_eq_true]
  by_cases hY : cs.contains Y = true
  · simp only [hY, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · simp [hY]

theorem sameOf_eq_some {x y : Option Def} {a b : IRI} :
    sameOf x y = some (a, b) ↔ x = some (.ind a) ∧ y = some (.ind b) ∧ a ≠ b := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [sameOf] <;> grind

theorem subPropOf_eq_some {x y : Option Def} {r s : IRI} :
    subPropOf x y = some (r, s) ↔ x = some (.prop r) ∧ y = some (.prop s) ∧ r ≠ s := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [subPropOf] <;> grind

theorem objOf_eq_some {x y : Option Def} {r a b : IRI} :
    objOf x y = some (r, a, b) ↔ x = some (.ind a) ∧ ∃ kb, y = some (.objVal r kb b) := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [objOf] <;> grind

theorem dataOf_eq_some {x y : Option Def} {dp a : IRI} {l : Literal} :
    dataOf x y = some (dp, a, l) ↔ x = some (.ind a) ∧ y = some (.dataVal dp l) := by
  rcases x with _ | ⟨_ | _ | _ | _⟩ <;> rcases y with _ | ⟨_ | _ | _ | _⟩ <;> simp [dataOf] <;> grind

theorem decode_some {pm : Std.HashMap IRI Nat} {ds : List Def} {X : IRI} {d : Def}
    (h : decode pm ds.toArray X = some d) : ∃ i, X = nm (1 + i) ∧ ds[i]? = some d := by
  unfold decode at h
  split at h
  · rename_i i _
    split at h
    · rename_i hX
      exact ⟨i, (beq_iff_eq.mp hX).symm, by simpa using h⟩
    · cases h
  · cases h

theorem decode_nm {ds : List Def} {i : Nat} {d : Def}
    (hpos : (posMap ds.length)[nm (1 + i)]? = some i) (hd : ds[i]? = some d) :
    decode (posMap ds.length) ds.toArray (nm (1 + i)) = some d := by
  unfold decode
  rw [hpos]
  simp [hd]

theorem mem_buildDefs {inds props : List IRI} {objCands : List (IRI × IRI)}
    {dataCands : List (IRI × Literal)} {d : Def} :
    d ∈ buildDefs inds props objCands dataCands ↔
      (∃ a ∈ inds, d = .ind a) ∨ (∃ r ∈ props, d = .prop r) ∨
      (∃ rb ∈ objCands, ∃ i, (indIndex inds)[rb.2]? = some i ∧ d = .objVal rb.1 (1 + i) rb.2) ∨
      (∃ dl ∈ dataCands, d = .dataVal dl.1 dl.2) := by
  simp only [buildDefs, List.mem_append, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro (((⟨a, ha, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨rb, hrb, i, hi, rfl⟩) | ⟨dl, hdl, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rb, hrb, i, hi, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨dl, hdl, rfl⟩))
  · rintro (⟨a, ha, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨rb, hrb, i, hi, rfl⟩ | ⟨dl, hdl, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))
    · exact Or.inl (Or.inr ⟨rb, hrb, i, hi, rfl⟩)
    · exact Or.inr ⟨dl, hdl, rfl⟩

theorem checkWF_spec {ds : List Def} (h : checkWF ds = true) : WFDefs ds := by
  intro i r kb b hi
  have hmem := List.mem_of_getElem? hi
  have := List.all_eq_true.mp h _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨hkb, hm⟩ := this
  refine ⟨kb - 1, by omega, ?_⟩
  split at hm
  · rename_i b' hb'
    rw [beq_iff_eq.mp hm] at hb'
    simpa using hb'
  · cases hm

theorem mem_names_nm {classes : List IRI} {ds : List Def} {i : Nat} {d : Def}
    (hd : ds[i]? = some d) : nm (1 + i) ∈ classes ++ (List.range ds.length).map (fun i => nm (1 + i)) := by
  have hi : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- Soundness **and** completeness of every output category of `coupledMatCore`. Object and data
    property assertions are complete for the candidate pairs handed in. -/
theorem coupledMatCore_sound_complete {o : Ontology} {classes inds props : List IRI}
    {objCands : List (IRI × IRI)} {dataCands : List (IRI × Literal)} {numWorkers : Nat}
    {params : SatGraph.Coupled.CoupledParams}
    {m : CoupledMatOut} (hm : coupledMatCore o classes inds props objCands dataCands numWorkers params = some m) :
    (m.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (m.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ a b, (a, b) ∈ m.subsumptions ↔
        a ∈ classes ∧ b ∈ classes ∧ Entails datatypeMap o [.subClassOf (.named a) (.named b)]) ∧
      (∀ c, c ∈ m.unsatisfiable ↔
        c ∈ classes ∧ Entails datatypeMap o [.subClassOf (.named c) (.named nothing)]) ∧
      (∀ a c, (a, c) ∈ m.types ↔
        a ∈ inds ∧ c ∈ classes ∧ Entails datatypeMap o [.classAssertion (.named c) (.named a)]) ∧
      (∀ a b, (a, b) ∈ m.sameAs ↔
        a ∈ inds ∧ b ∈ inds ∧ a ≠ b ∧ Entails datatypeMap o [.sameIndividuals [.named a, .named b]]) ∧
      (∀ r s, (r, s) ∈ m.subProps ↔
        r ∈ props ∧ s ∈ props ∧ r ≠ s ∧ Entails datatypeMap o [.subObjectProperty (.named r) (.named s)]) ∧
      (∀ r a b, (r, a, b) ∈ m.objAsserts ↔
        (r, b) ∈ objCands ∧ a ∈ inds ∧ b ∈ inds ∧
        Entails datatypeMap o [.objectAssertion (.named r) (.named a) (.named b)]) ∧
      (∀ dp a l, (dp, a, l) ∈ m.dataAsserts ↔
        (dp, l) ∈ dataCands ∧ a ∈ inds ∧ Entails datatypeMap o [.dataAssertion dp (.named a) l])) := by
  unfold coupledMatCore at hm
  generalize hds : buildDefs inds props objCands dataCands = ds at hm
  dsimp only at hm
  split at hm
  case isFalse => cases hm
  rename_i hg
  simp only [guards, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨hpre, hT⟩, hN⟩, hcls⟩, hwf⟩, hpos⟩, hobj⟩ := hg
  have hF : Fresh o ds := {
    ont := fun ax hax => by simpa using hpre ax hax
    thing := by simpa using hT
    nothing := by simpa using hN
    wf := checkWF_spec hwf }
  have hclsP : ∀ c ∈ classes, c.startsWith pre = false := fun c hc => by simpa using hcls c hc
  have hposI : ∀ {i d}, ds[i]? = some d → (posMap ds.length)[nm (1 + i)]? = some i := fun {i d} hd => by
    have hi : i < ds.length := (List.getElem?_eq_some_iff.mp hd).1
    simpa using hpos i (List.mem_range.mpr hi)
  have hdec : ∀ {i d}, ds[i]? = some d → decode (posMap ds.length) ds.toArray (nm (1 + i)) = some d :=
    fun hd => decode_nm (hposI hd) hd
  -- membership in `ds`
  have hindMem : ∀ {a}, Def.ind a ∈ ds ↔ a ∈ inds := fun {a} => by
    rw [← hds, mem_buildDefs]; simp
  have hpropMem : ∀ {r}, Def.prop r ∈ ds ↔ r ∈ props := fun {r} => by
    rw [← hds, mem_buildDefs]; simp
  have hdataMem : ∀ {dp l}, Def.dataVal dp l ∈ ds ↔ (dp, l) ∈ dataCands := fun {dp l} => by
    rw [← hds, mem_buildDefs]; simp
  have hobjMem : ∀ {r kb b}, Def.objVal r kb b ∈ ds → (r, b) ∈ objCands := fun {r kb b} h => by
    rw [← hds, mem_buildDefs] at h
    simp only [reduceCtorEq, and_false, exists_false, Def.objVal.injEq, false_or, or_false] at h
    obtain ⟨rb, hrb, i, _, rfl, _, rfl⟩ := h
    exact hrb
  have hobjMem' : ∀ {r b}, (r, b) ∈ objCands → b ∈ inds → ∃ kb, Def.objVal r kb b ∈ ds := by
    intro r b hrb hb
    have hc : (Std.HashSet.ofList inds).contains b = true := by simpa using hb
    have hs := hobj (r, b) hrb
    simp only [hc, Bool.not_true, Bool.false_or] at hs
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨1 + i, ?_⟩
    rw [← hds, mem_buildDefs]
    exact Or.inr (Or.inr (Or.inl ⟨(r, b), hrb, i, hi, rfl⟩))
  have hget : ∀ {d}, d ∈ ds → ∃ i, ds[i]? = some d := fun hd => List.mem_iff_getElem?.mp hd
  split at hm
  case h_1 => cases hm
  rename_i hh hcls5
  have spec := classifyCoupled_sound_complete ((classifyCoupledTraced_eq _ _ _ _).symm.trans hcls5)
  split at hm
  case isFalse hcons =>
    cases hm
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    have := spec.1 (by simpa using hcons)
    exact fun hs => this ((sat_ext_iff hF).mpr hs)
  case isTrue hcons =>
    cases hm
    obtain ⟨hsat, _hunsat, hsub⟩ := spec.2 hcons
    have hcsMem : ∀ c, (Std.HashSet.ofList classes).contains c = true ↔ c ∈ classes := fun c => by simp
    refine ⟨fun h => (by cases h), fun _ => ⟨(sat_ext_iff hF).mp hsat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · -- class subsumptions
      intro a b
      simp only [List.mem_filter, Bool.and_eq_true, hcsMem]
      have hfree : AxFree (defP ds) (.subClassOf (.named a) (.named b)) → _ :=
        fun hf => entails_free_iff (D := datatypeMap) hF (q := .subClassOf (.named a) (.named b))
          (by simp [axiomAnonDocs, classAnonDocs]) hf
      constructor
      · rintro ⟨hab, ha, hb⟩
        obtain ⟨_, _, he⟩ := (hsub a b).mp hab
        refine ⟨ha, hb, (hfree ?_).mp he⟩
        intro X hX
        simp only [axiomUsesClass, exprUsesClass, Bool.or_eq_true, beq_iff_eq] at hX
        rcases hX with rfl | rfl
        · exact defP_none_of_not_prefix (hclsP _ ha)
        · exact defP_none_of_not_prefix (hclsP _ hb)
      · rintro ⟨ha, hb, he⟩
        refine ⟨(hsub a b).mpr ⟨List.mem_append_left _ ha, List.mem_append_left _ hb, (hfree ?_).mpr he⟩, ha, hb⟩
        intro X hX
        simp only [axiomUsesClass, exprUsesClass, Bool.or_eq_true, beq_iff_eq] at hX
        rcases hX with rfl | rfl
        · exact defP_none_of_not_prefix (hclsP _ ha)
        · exact defP_none_of_not_prefix (hclsP _ hb)
    · -- unsatisfiable classes
      intro c
      simp only [List.mem_filter, hcsMem]
      have hfree : ∀ hc : c ∈ classes, AxFree (defP ds) (.subClassOf (.named c) (.named nothing)) := by
        intro hc X hX
        simp only [axiomUsesClass, exprUsesClass, Bool.or_eq_true, beq_iff_eq] at hX
        rcases hX with rfl | rfl
        · exact defP_none_of_not_prefix (hclsP _ hc)
        · exact defP_none_of_not_prefix hF.nothing
      have heq := fun hc => entails_free_iff (D := datatypeMap) hF (q := .subClassOf (.named c) (.named nothing))
          (by simp [axiomAnonDocs, classAnonDocs]) (hfree hc)
      constructor
      · rintro ⟨hu, hc⟩
        exact ⟨hc, (heq hc).mp ((_hunsat c).mp hu).2⟩
      · rintro ⟨hc, he⟩
        exact ⟨(_hunsat c).mpr ⟨List.mem_append_left _ hc, (heq hc).mpr he⟩, hc⟩
    · -- types
      intro a C
      simp only [List.mem_filterMap, typeOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY, rfl⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        have hC : C ∈ classes := (hcsMem C).mp hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hindMem.mp (List.mem_of_getElem? hi), hC, (entails_type_iff hF hi (hclsP _ hC)).mp he⟩
      · rintro ⟨ha, hC, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        refine ⟨(nm (1 + i), C), (hsub _ _).mpr ⟨mem_names_nm hi, List.mem_append_left _ hC,
          (entails_type_iff hF hi (hclsP _ hC)).mpr he⟩, hdec hi, (hcsMem C).mpr hC, rfl⟩
    · -- same individuals
      intro a b
      simp only [List.mem_filterMap, sameOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY, hab⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hindMem.mp (List.mem_of_getElem? hi), hindMem.mp (List.mem_of_getElem? hk), hab,
          (entails_same_iff hF hi hk).mp he⟩
      · rintro ⟨ha, hb, hab, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        obtain ⟨k, hk⟩ := hget (hindMem.mpr hb)
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_same_iff hF hi hk).mpr he⟩, hdec hi, hdec hk, hab⟩
    · -- sub-object-properties
      intro r s
      simp only [List.mem_filterMap, subPropOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY, hrs⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hpropMem.mp (List.mem_of_getElem? hi), hpropMem.mp (List.mem_of_getElem? hk), hrs,
          (entails_subprop_iff hF hi hk).mp he⟩
      · rintro ⟨hr, hs, hrs, he⟩
        obtain ⟨i, hi⟩ := hget (hpropMem.mpr hr)
        obtain ⟨k, hk⟩ := hget (hpropMem.mpr hs)
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_subprop_iff hF hi hk).mpr he⟩, hdec hi, hdec hk, hrs⟩
    · -- object property assertions
      intro r a b
      simp only [List.mem_filterMap, objOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, kb, hY⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        obtain ⟨i', _, hi'⟩ := hF.wf k r kb b hk
        exact ⟨hobjMem (List.mem_of_getElem? hk), hindMem.mp (List.mem_of_getElem? hi),
          hindMem.mp (List.mem_of_getElem? hi'), (entails_objAssert_iff hF hi hk).mp he⟩
      · rintro ⟨hrb, ha, hb, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        obtain ⟨kb, hkbMem⟩ := hobjMem' hrb hb
        obtain ⟨k, hk⟩ := hget hkbMem
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_objAssert_iff hF hi hk).mpr he⟩, hdec hi, kb, hdec hk⟩
    · -- data property assertions
      intro dp a l
      simp only [List.mem_filterMap, dataOf_eq_some]
      constructor
      · rintro ⟨⟨X, Y⟩, hXY, hX, hY⟩
        obtain ⟨i, rfl, hi⟩ := decode_some hX
        obtain ⟨k, rfl, hk⟩ := decode_some hY
        obtain ⟨_, _, he⟩ := (hsub _ _).mp hXY
        exact ⟨hdataMem.mp (List.mem_of_getElem? hk), hindMem.mp (List.mem_of_getElem? hi),
          (entails_dataAssert_iff hF hi hk).mp he⟩
      · rintro ⟨hdl, ha, he⟩
        obtain ⟨i, hi⟩ := hget (hindMem.mpr ha)
        obtain ⟨k, hk⟩ := hget (hdataMem.mpr hdl)
        exact ⟨(nm (1 + i), nm (1 + k)), (hsub _ _).mpr ⟨mem_names_nm hi, mem_names_nm hk,
          (entails_dataAssert_iff hF hi hk).mpr he⟩, hdec hi, hdec hk⟩

end CoreProof


/-! ### 8. Told-closure candidates for property assertions (untrusted) -/

/-- Oriented role `(iri, inverted?)`. -/
private def orient : ObjectProperty → IRI × Bool
  | .named r => (r, false)
  | .inverse r => (r, true)

private def flipO (x : IRI × Bool) : IRI × Bool := (x.1, !x.2)

private def pushEdge (m : Std.HashMap (IRI × Bool) (Array (IRI × Bool))) (x y : IRI × Bool) :
    Std.HashMap (IRI × Bool) (Array (IRI × Bool)) :=
  let m := m.alter x fun o => some ((o.getD #[]).push y)
  m.alter (flipO x) fun o => some ((o.getD #[]).push (flipO y))

/-- Told super-role edges, closed under inversion. -/
private def roleEdges (o : Ontology) : Std.HashMap (IRI × Bool) (Array (IRI × Bool)) := Id.run do
  let mut m : Std.HashMap (IRI × Bool) (Array (IRI × Bool)) := {}
  for ax in o do
    match ax with
    | .subObjectProperty a b => m := pushEdge m (orient a) (orient b)
    | .subObjectPropertyChain [a] b => m := pushEdge m (orient a) (orient b)
    | .equivalentObjectProperties rs =>
      for a in rs do
        for b in rs do
          if a != b then m := pushEdge m (orient a) (orient b)
    | .inverseObjectProperties a b =>
      m := pushEdge m (orient a) (flipO (orient b))
      m := pushEdge m (flipO (orient b)) (orient a)
    | .symmetricObjectProperty r =>
      m := pushEdge m (orient r) (flipO (orient r))
    | _ => pure ()
  return m

/-- Nominals at the boolean top level of a filler. -/
private def topNominals : ClassExpr → List IRI
  | .oneOf is => is.filterMap fun | .named a => some a | _ => none
  | .intersection a b | .union a b => topNominals a ++ topNominals b
  | _ => []

/-- Facts `(ρ, x?, y)`: `ρ(x, y)` with `x` named (`some`) or unknown (`none`). -/
private partial def exprFacts : ClassExpr → List ((IRI × Bool) × Option IRI × IRI)
  | .objectValue r b => match b with
    | .named b => [(orient r, none, b)]
    | _ => []
  | .objectSome r f | .objectAll r f | .objectMin _ r f | .objectMax _ r f | .objectExact _ r f =>
    (topNominals f).map (fun b => (orient r, none, b)) ++ exprFacts f
  | .complement a => exprFacts a
  | .intersection a b | .union a b => exprFacts a ++ exprFacts b
  | _ => []

private def axiomExprs : Axiom → List ClassExpr
  | .subClassOf a b => [a, b]
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => cs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .hasKey c _ _ | .classAssertion c _ => [c]
  | _ => []

private partial def selfRoles : ClassExpr → List (IRI × Bool)
  | .objectSelf r => [orient r]
  | .objectSome _ f | .objectAll _ f | .objectMin _ _ f | .objectMax _ _ f | .objectExact _ _ f
  | .complement f => selfRoles f
  | .intersection a b | .union a b => selfRoles a ++ selfRoles b
  | _ => []

/-- Candidate pairs `(r, b)`: `b` may be an `r`-successor of a named individual according to
    the told role closure of assertions, nominals, self restrictions, and chains. -/
def objCandidates (o : Ontology) (inds props : List IRI) : List (IRI × IRI) := Id.run do
  let edges := roleEdges o
  let chains : List (List (IRI × Bool) × (IRI × Bool)) := o.filterMap fun
    | .subObjectPropertyChain body s => if body.length ≥ 2 then some (body.map orient, orient s) else none
    | _ => none
  -- seeds `(ρ, b)`: `ρ(?, b)`
  let mut seeds : Array ((IRI × Bool) × IRI) := #[]
  for ax in o do
    match ax with
    | .objectAssertion r (.named x) (.named y) =>
      seeds := seeds.push (orient r, y) |>.push (flipO (orient r), x)
    | _ => pure ()
    for e in axiomExprs ax do
      for (ρ, x?, b) in exprFacts e do
        seeds := seeds.push (ρ, b)
        match x? with
        | some x => seeds := seeds.push (flipO ρ, x)
        | none => for a in inds do seeds := seeds.push (flipO ρ, a)
      for ρ in selfRoles e do
        for a in inds do seeds := seeds.push (ρ, a) |>.push (flipO ρ, a)
  -- sameIndividuals groups
  let sameOfInd : Std.HashMap IRI (List IRI) := Id.run do
    let mut m : Std.HashMap IRI (List IRI) := {}
    for ax in o do
      if let .sameIndividuals is := ax then
        let names := is.filterMap fun | .named a => some a | _ => none
        for a in names do m := m.insert a (names ++ m.getD a [])
    return m
  let mut seen : Std.HashSet ((IRI × Bool) × IRI) := {}
  let mut queue : Array ((IRI × Bool) × IRI) := #[]
  for s0 in seeds do
    if !seen.contains s0 then
      seen := seen.insert s0; queue := queue.push s0
  let mut qi := 0
  let mut rounds := 0
  while true do
    while qi < queue.size do
      let (ρ, b) := queue[qi]!
      qi := qi + 1
      let mut nexts : Array ((IRI × Bool) × IRI) := (edges.getD ρ #[]).map (·, b)
      for c in sameOfInd.getD b [] do nexts := nexts.push (ρ, c)
      for nx in nexts do
        if !seen.contains nx then
          seen := seen.insert nx; queue := queue.push nx
    -- chains: last body role reaches `b` ⇒ the chain's super role reaches `b`
    let mut added := false
    for (body, sup) in chains do
      match body.getLast? with
      | some last =>
        for (ρ, b) in queue do
          if ρ == last && !seen.contains (sup, b) then
            seen := seen.insert (sup, b); queue := queue.push (sup, b); added := true
      | none => pure ()
      match body.head? with
      | some first =>
        for (ρ, b) in queue do
          if ρ == flipO first && !seen.contains (flipO sup, b) then
            seen := seen.insert (flipO sup, b); queue := queue.push (flipO sup, b); added := true
      | none => pure ()
    rounds := rounds + 1
    if !added || rounds > props.length + 1 then break
  let propSet := Std.HashSet.ofList props
  let mut out : Array (IRI × IRI) := #[]
  for (ρ, b) in queue do
    if !ρ.2 && propSet.contains ρ.1 then out := out.push (ρ.1, b)
  return out.toList

/-- Candidate pairs `(dp, v)` from data assertions and `DataHasValue`, closed under told
    super-data-properties. -/
def dataCandidates (o : Ontology) : List (IRI × Literal) := Id.run do
  let mut sup : Std.HashMap IRI (Array IRI) := {}
  for ax in o do
    match ax with
    | .subDataProperty a b => sup := sup.alter a fun x => some ((x.getD #[]).push b)
    | .equivalentDataProperties rs =>
      for a in rs do
        for b in rs do
          if a != b then sup := sup.alter a fun x => some ((x.getD #[]).push b)
    | _ => pure ()
  let rec vals : ClassExpr → List (IRI × Literal)
    | .dataValue dp l => [(dp, l)]
    | .complement a => vals a
    | .intersection a b | .union a b => vals a ++ vals b
    | .objectSome _ f | .objectAll _ f | .objectMin _ _ f | .objectMax _ _ f | .objectExact _ _ f => vals f
    | _ => []
  let mut seeds : Array (IRI × Literal) := #[]
  for ax in o do
    match ax with
    | .dataAssertion dp (.named _) l => seeds := seeds.push (dp, l)
    | _ => pure ()
    for e in axiomExprs ax do
      for v in vals e do seeds := seeds.push v
  let mut seen : Std.HashSet (IRI × String × IRI) := {}
  let mut out : Array (IRI × Literal) := #[]
  let mut queue := seeds
  let mut qi := 0
  while qi < queue.size do
    let some (dp, l) := queue[qi]? | break
    qi := qi + 1
    if dp != topDataProperty && !seen.contains (dp, l.lexical, l.datatype) then
      seen := seen.insert (dp, l.lexical, l.datatype)
      out := out.push (dp, l)
      for s in sup.getD dp #[] do queue := queue.push (s, l)
  return out.toList

/-! ### 9. Materialization output (`coupledMaterializeWith`) -/

open Sabrina.OWL2.Materialize (MaterializeOptions MaterializeResult)

/-- Direct pairs among `subs`: `(a, b)` with no strictly-between class. Untrusted (guarded). -/
private def directPairs (subs : List (IRI × IRI)) (subsSet : Std.HashSet (IRI × IRI)) : List (IRI × IRI) :=
  let supers : Std.HashMap IRI (Array IRI) :=
    subs.foldl (fun acc p => if p.1 == p.2 then acc else acc.alter p.1 fun o => some ((o.getD #[]).push p.2)) {}
  supers.toList.flatMap fun (a, ss) =>
    let strict := ss.filter fun b => !subsSet.contains (b, a)
    (strict.filter fun b => !strict.any fun c => c != b && subsSet.contains (c, b) && !subsSet.contains (b, c)).toList.map (a, ·)

/-- Groups of mutually subsuming classes. Untrusted (guarded). -/
private def eqGroups (subs : List (IRI × IRI)) (subsSet : Std.HashSet (IRI × IRI))
    (unsSet : Std.HashSet IRI) : List (List IRI) :=
  let supers : Std.HashMap IRI (Array IRI) :=
    subs.foldl (fun acc p => acc.alter p.1 fun o => some ((o.getD #[]).push p.2)) {}
  supers.toList.filterMap fun (a, ss) =>
    if unsSet.contains a then none else
    let g := ss.filter fun b => b != a && subsSet.contains (b, a)
    if g.size ≥ 1 && g.all (fun b => decide (a < b)) then some (a :: g.toList) else none

/-- Direct types per individual. Untrusted (guarded). -/
private def directTypePairs (types : List (IRI × IRI)) (subsSet : Std.HashSet (IRI × IRI)) :
    List (IRI × IRI) :=
  let byInd : Std.HashMap IRI (Array IRI) :=
    types.foldl (fun acc p => acc.alter p.1 fun o => some ((o.getD #[]).push p.2)) {}
  byInd.toList.flatMap fun (a, cs) =>
    (cs.filter fun c => !cs.any fun d => d != c && subsSet.contains (d, c) && !subsSet.contains (c, d)).toList.map (a, ·)

/-- Inferred axioms of each requested category. -/
def rawInferred (m : CoupledMatOut) (opts : MaterializeOptions) : List Axiom :=
  let subsSet := Std.HashSet.ofList m.subsumptions
  let typesSet := Std.HashSet.ofList m.types
  let unsSet := Std.HashSet.ofList m.unsatisfiable
  let sub : List Axiom :=
    if opts.includeAllSubClass then
      m.subsumptions.filterMap fun p => if p.1 == p.2 then none else some (.subClassOf (.named p.1) (.named p.2))
    else if opts.includeDirectSubClass then
      (directPairs m.subsumptions subsSet).filterMap fun p =>
        if subsSet.contains p then some (.subClassOf (.named p.1) (.named p.2)) else none
    else []
  let eqs : List Axiom :=
    if opts.includeEquivalentClasses then
      (eqGroups m.subsumptions subsSet unsSet).filterMap fun g =>
        if g.all (fun a => g.all fun b => a == b || subsSet.contains (a, b)) then
          some (.equivalentClasses (g.map .named)) else none
    else []
  let uns : List Axiom :=
    if opts.includeUnsatisfiable then m.unsatisfiable.map fun c => .subClassOf (.named c) (.named nothing)
    else []
  let tys : List Axiom :=
    if opts.includeAllTypes then m.types.map fun p => .classAssertion (.named p.2) (.named p.1)
    else if opts.includeDirectTypes then
      (directTypePairs m.types subsSet).filterMap fun p =>
        if typesSet.contains p then some (.classAssertion (.named p.2) (.named p.1)) else none
    else []
  let sps : List Axiom :=
    if opts.includeSubObjectProperties then m.subProps.map fun p => .subObjectProperty (.named p.1) (.named p.2)
    else []
  let oas : List Axiom :=
    if opts.includeObjectPropertyAssertions then
      m.objAsserts.map fun t => .objectAssertion (.named t.1) (.named t.2.1) (.named t.2.2)
    else []
  let das : List Axiom :=
    if opts.includeDataPropertyAssertions then m.dataAsserts.map fun t => .dataAssertion t.1 (.named t.2.1) t.2.2
    else []
  let sames : List Axiom :=
    if opts.includeSameIndividuals then
      m.sameAs.filterMap fun p => if decide (p.1 < p.2) then some (.sameIndividuals [.named p.1, .named p.2]) else none
    else []
  sub ++ eqs ++ uns ++ tys ++ sps ++ oas ++ das ++ sames

/-- Keep the first occurrence of each axiom (keyed by its rendering). -/
def dedupStep (key : Axiom → String) (st : Std.HashMap String (List Axiom) × Array Axiom) (ax : Axiom) :
    Std.HashMap String (List Axiom) × Array Axiom :=
  if (st.1.getD (key ax) []).contains ax then st
  else (st.1.insert (key ax) (ax :: st.1.getD (key ax) []), st.2.push ax)

def dedupBy (key : Axiom → String) (raw : List Axiom) : List Axiom :=
  (raw.foldl (dedupStep key) ({}, #[])).2.toList

def assertedStep (m : Std.HashMap String (List Axiom)) (a : Axiom) : Std.HashMap String (List Axiom) :=
  m.insert (FunctionalSyntax.renderAxiom a) (a :: m.getD (FunctionalSyntax.renderAxiom a) [])

def assertedIndex (o : Ontology) : Std.HashMap String (List Axiom) :=
  o.foldl assertedStep {}

/-- Classes, individuals, properties, and candidates for `o`, then `coupledMatCore`. -/
def coupledMaterializeWith (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8)
    (params : SatGraph.Coupled.CoupledParams := {}) : Option (CoupledMatOut × MaterializeResult) :=
  let classes := (Classification.collectNamedClasses o decls).filter fun c =>
    SROIQD.isCoreClassIRI c && !usesAbsorbPrefix c && !c.startsWith pre
  let inds := Classification.collectNamedIndividuals o decls
  let allProps := Materialize.collectNamedObjectProperties o decls
  let props := if opts.includeSubObjectProperties then allProps else []
  let objCands := if opts.includeObjectPropertyAssertions then objCandidates o inds allProps else []
  let dataCands := if opts.includeDataPropertyAssertions then dataCandidates o else []
  match coupledMatCore o classes inds props objCands dataCands numWorkers params with
  | none => none
  | some m =>
    if m.consistent then
      let ai := assertedIndex o
      let fresh := (rawInferred m opts).filter fun ax =>
        !(ai.getD (FunctionalSyntax.renderAxiom ax) []).contains ax
      let inferred := dedupBy FunctionalSyntax.renderAxiom fresh
      some (m, { consistent := true, assertedAxioms := o, inferredAxioms := inferred,
                 materializedOntology := if opts.includeAsserted then o ++ inferred else inferred })
    else
      some (m, { consistent := false, assertedAxioms := o, inferredAxioms := [],
                 materializedOntology := if opts.includeAsserted then o else [] })

def coupledMaterialize (o : Ontology) (decls : List FunctionalSyntax.EntityDecl := [])
    (opts : MaterializeOptions := {}) (numWorkers : Nat := 8) : Option MaterializeResult :=
  (coupledMaterializeWith o decls opts numWorkers).map Prod.snd

/-! ### 10. Correctness of the materialization output -/

section OutputProof

theorem mem_dedup_foldl (key : Axiom → String) :
    ∀ (raw : List Axiom) (st : Std.HashMap String (List Axiom) × Array Axiom) {a : Axiom},
      a ∈ (raw.foldl (dedupStep key) st).2.toList → a ∈ st.2.toList ∨ a ∈ raw
  | [], _, _, h => Or.inl h
  | x :: xs, st, a, h => by
    rcases mem_dedup_foldl key xs _ h with h' | h'
    · unfold dedupStep at h'
      split at h'
      · exact Or.inl h'
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h'
        rcases h' with h' | rfl
        · exact Or.inl h'
        · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem mem_dedupBy {key : Axiom → String} {raw : List Axiom} {a : Axiom} (h : a ∈ dedupBy key raw) :
    a ∈ raw := by
  rcases mem_dedup_foldl key raw _ h with h' | h'
  · simp at h'
  · exact h'

/-- `dedupBy` keeps every axiom: invariant `map values ⊆ kept`. -/
theorem dedup_foldl_complete (key : Axiom → String) :
    ∀ (raw : List Axiom) (st : Std.HashMap String (List Axiom) × Array Axiom),
      (∀ k b, b ∈ st.1.getD k [] → b ∈ st.2.toList) →
      ∀ a, (a ∈ st.2.toList ∨ a ∈ raw) → a ∈ (raw.foldl (dedupStep key) st).2.toList
  | [], _, _, a, h => by simpa using h
  | x :: xs, st, hinv, a, h => by
    have hinv' : ∀ k b, b ∈ (dedupStep key st x).1.getD k [] → b ∈ (dedupStep key st x).2.toList := by
      intro k b hb
      unfold dedupStep at hb ⊢
      split
      · rename_i hc; simp only [hc, ↓reduceIte] at hb; exact hinv k b hb
      · rename_i hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getD_insert] at hb
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        split at hb
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inr rfl
          · exact Or.inl (hinv _ b hb)
        · exact Or.inl (hinv k b hb)
    apply dedup_foldl_complete key xs _ hinv' a
    have hx : x ∈ (dedupStep key st x).2.toList := by
      unfold dedupStep
      split
      · rename_i hc; exact hinv _ x (List.contains_iff_mem.mp hc)
      · simp
    have hst : ∀ b, b ∈ st.2.toList → b ∈ (dedupStep key st x).2.toList := by
      intro b hb
      unfold dedupStep
      split
      · exact hb
      · simp [hb]
    rcases h with h | h
    · exact Or.inl (hst a h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hx
      · exact Or.inr h

theorem mem_dedupBy_of_mem {key : Axiom → String} {raw : List Axiom} {a : Axiom} (h : a ∈ raw) :
    a ∈ dedupBy key raw :=
  dedup_foldl_complete key raw _ (fun k b hb => by simp at hb) a (Or.inr h)

theorem mem_asserted_foldl : ∀ (o : Ontology) (m : Std.HashMap String (List Axiom)) {k : String} {b : Axiom},
    b ∈ (o.foldl assertedStep m).getD k [] → b ∈ m.getD k [] ∨ b ∈ o
  | [], _, _, _, h => Or.inl h
  | x :: xs, m, k, b, h => by
    rcases mem_asserted_foldl xs _ h with h' | h'
    · simp only [assertedStep, Std.HashMap.getD_insert] at h'
      split at h'
      next hk =>
        rcases List.mem_cons.mp h' with rfl | h''
        · exact Or.inr List.mem_cons_self
        · exact Or.inl (by rw [← beq_iff_eq.mp hk]; exact h'')
      next => exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem mem_assertedIndex {o : Ontology} {k : String} {b : Axiom}
    (h : b ∈ (assertedIndex o).getD k []) : b ∈ o := by
  rcases mem_asserted_foldl o _ h with h' | h'
  · simp at h'
  · exact h'

/-- Every raw inferred axiom comes from one of the output categories. -/
theorem mem_rawInferred {m : CoupledMatOut} {opts : MaterializeOptions} {ax : Axiom}
    (h : ax ∈ rawInferred m opts) :
    (∃ a b, (a, b) ∈ m.subsumptions ∧ ax = .subClassOf (.named a) (.named b)) ∨
    (∃ g : List IRI, (∀ a ∈ g, ∀ b ∈ g, a ≠ b → (a, b) ∈ m.subsumptions) ∧
      ax = .equivalentClasses (g.map .named)) ∨
    (∃ c ∈ m.unsatisfiable, ax = .subClassOf (.named c) (.named nothing)) ∨
    (∃ a c, (a, c) ∈ m.types ∧ ax = .classAssertion (.named c) (.named a)) ∨
    (∃ r s, (r, s) ∈ m.subProps ∧ ax = .subObjectProperty (.named r) (.named s)) ∨
    (∃ r a b, (r, a, b) ∈ m.objAsserts ∧ ax = .objectAssertion (.named r) (.named a) (.named b)) ∨
    (∃ dp a l, (dp, a, l) ∈ m.dataAsserts ∧ ax = .dataAssertion dp (.named a) l) ∨
    (∃ a b, (a, b) ∈ m.sameAs ∧ ax = .sameIndividuals [.named a, .named b]) := by
  unfold rawInferred at h
  simp only [List.mem_append] at h
  rcases h with ((((((hs | he) | hu) | ht) | hp) | ho) | hd) | hsa
  · left
    split at hs
    · obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hs
      split at hpe
      · cases hpe
      · cases hpe; exact ⟨p.1, p.2, hp, rfl⟩
    · split at hs
      · obtain ⟨p, _, hpe⟩ := List.mem_filterMap.mp hs
        split at hpe
        · rename_i hc; cases hpe
          exact ⟨p.1, p.2, by simpa using hc, rfl⟩
        · cases hpe
      · simp at hs
  · right; left
    split at he
    · obtain ⟨g, _, hge⟩ := List.mem_filterMap.mp he
      split at hge
      · rename_i hc; cases hge
        refine ⟨g, fun a ha b hb hne => ?_, rfl⟩
        have := List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b hb
        simpa [hne] using this
      · cases hge
    · simp at he
  · right; right; left
    split at hu
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu; exact ⟨c, hc, rfl⟩
    · simp at hu
  · right; right; right; left
    split at ht
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht; exact ⟨p.1, p.2, hp, rfl⟩
    · split at ht
      · obtain ⟨p, _, hpe⟩ := List.mem_filterMap.mp ht
        split at hpe
        · rename_i hc; cases hpe
          exact ⟨p.1, p.2, by simpa using hc, rfl⟩
        · cases hpe
      · simp at ht
  · right; right; right; right; left
    split at hp
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp; exact ⟨p.1, p.2, hp', rfl⟩
    · simp at hp
  · right; right; right; right; right; left
    split at ho
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ho; exact ⟨t.1, t.2.1, t.2.2, ht', rfl⟩
    · simp at ho
  · right; right; right; right; right; right; left
    split at hd
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hd; exact ⟨t.1, t.2.1, t.2.2, ht', rfl⟩
    · simp at hd
  · right; right; right; right; right; right; right
    split at hsa
    · obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hsa
      split at hpe
      · cases hpe; exact ⟨p.1, p.2, hp, rfl⟩
      · cases hpe
    · simp at hsa

theorem entails_equivalent {D : DatatypeMap} {o : Ontology} {g : List IRI}
    (h : ∀ a ∈ g, ∀ b ∈ g, a ≠ b → Entails D o [.subClassOf (.named a) (.named b)]) :
    Entails D o [.equivalentClasses (g.map .named)] := by
  refine entails_of_holds fun J hJ => ?_
  intro c1 hc1 c2 hc2 x
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc1
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc2
  by_cases hne : a = b
  · subst hne; exact Iff.rfl
  have hab := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) (h a ha b hb hne) hJ
  have hba := holds_of_entails (by simp [axiomAnonDocs, classAnonDocs]) (h b hb a ha (Ne.symm hne)) hJ
  exact ⟨hab x, hba x⟩

/-- `coupledMaterializeWith` meets the `materializeWith_entailed` specification, its core output is
    sound and complete (`coupledMatCore_sound_complete`), and every axiom of a requested category is
    either asserted or inferred. -/
theorem coupledMaterializeWith_spec {o : Ontology} {decls : List FunctionalSyntax.EntityDecl}
    {opts : MaterializeOptions} {numWorkers : Nat} {params : SatGraph.Coupled.CoupledParams}
    {m : CoupledMatOut} {res : MaterializeResult}
    (hm : coupledMaterializeWith o decls opts numWorkers params = some (m, res)) :
    (res.consistent = false → ¬ Satisfiable datatypeMap o) ∧
    (res.consistent = true →
      Satisfiable datatypeMap o ∧
      (∀ a ∈ res.inferredAxioms, Entails datatypeMap o [a] ∧ axiomAnonDocs a = []) ∧
      (opts.includeAsserted = true →
        ∀ i : Interpretation datatypeMap, models i res.materializedOntology ↔ models i o) ∧
      (∀ ax ∈ rawInferred m opts, ax ∈ o ∨ ax ∈ res.inferredAxioms)) ∧
    ∃ classes inds props objCands dataCands,
      coupledMatCore o classes inds props objCands dataCands numWorkers params = some m ∧
      m.consistent = res.consistent := by
  unfold coupledMaterializeWith at hm
  dsimp only at hm
  split at hm
  · cases hm
  rename_i m' hcore
  have hspec := coupledMatCore_sound_complete hcore
  split at hm
  case isFalse hcons =>
    cases hm
    refine ⟨fun _ => hspec.1 (by simpa using hcons), fun h => (by cases h), _, _, _, _, _, hcore, ?_⟩
    simpa using hcons
  case isTrue hcons =>
    cases hm
    obtain ⟨hsat, hsubs, hunsat, htypes, hsame, hsubp, hobj, hdata⟩ := hspec.2 hcons
    have hraw : ∀ ax ∈ rawInferred m opts, Entails datatypeMap o [ax] ∧ axiomAnonDocs ax = [] := by
      intro ax hax
      rcases mem_rawInferred hax with ⟨a, b, h, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨a, c, h, rfl⟩ |
          ⟨r, s, h, rfl⟩ | ⟨r, a, b, h, rfl⟩ | ⟨dp, a, l, h, rfl⟩ | ⟨a, b, h, rfl⟩
      · exact ⟨((hsubs a b).mp h).2.2, by simp [axiomAnonDocs, classAnonDocs]⟩
      · refine ⟨entails_equivalent fun a ha b hb hne => ((hsubs a b).mp (hg a ha b hb hne)).2.2, ?_⟩
        simp only [axiomAnonDocs, List.flatMap_eq_nil_iff, List.mem_map]
        rintro _ ⟨a, _, rfl⟩; simp [classAnonDocs]
      · exact ⟨((hunsat c).mp hc).2, by simp [axiomAnonDocs, classAnonDocs]⟩
      · exact ⟨((htypes a c).mp h).2.2, by simp [axiomAnonDocs, classAnonDocs, indAnonDocs]⟩
      · exact ⟨((hsubp r s).mp h).2.2.2, by simp [axiomAnonDocs]⟩
      · exact ⟨((hobj r a b).mp h).2.2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
      · exact ⟨((hdata dp a l).mp h).2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
      · exact ⟨((hsame a b).mp h).2.2.2, by simp [axiomAnonDocs, indAnonDocs]⟩
    have hinf : ∀ a ∈ dedupBy FunctionalSyntax.renderAxiom ((rawInferred m opts).filter fun ax =>
        !((assertedIndex o).getD (FunctionalSyntax.renderAxiom ax) []).contains ax),
        Entails datatypeMap o [a] ∧ axiomAnonDocs a = [] := fun a ha =>
      hraw a (List.mem_filter.mp (mem_dedupBy ha)).1
    refine ⟨fun h => (by cases h), fun _ => ⟨hsat, hinf, ?_, ?_⟩, _, _, _, _, _, hcore, by simpa using hcons⟩
    · intro hasr i
      simp only [hasr, ↓reduceIte]
      constructor
      · rintro ⟨assign, hs⟩
        exact ⟨assign, fun a ha => hs a (List.mem_append_left _ ha)⟩
      · rintro ⟨assign, hs⟩
        refine ⟨assign, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha | ha
        · exact hs a ha
        · obtain ⟨hent, hno⟩ := hinf a ha
          obtain ⟨assign', hs'⟩ := hent i ⟨assign, hs⟩
          exact (axiomHolds_withAnonymous_agree i (a1 := assign) (a2 := assign')
            (fun d hd => by simp [hno] at hd)).mpr (hs' a (List.mem_singleton.mpr rfl))
    · intro ax hax
      by_cases hc : ((assertedIndex o).getD (FunctionalSyntax.renderAxiom ax) []).contains ax = true
      · left
        exact mem_assertedIndex (List.contains_iff_mem.mp hc)
      · right
        exact mem_dedupBy_of_mem (List.mem_filter.mpr ⟨hax, by simpa using hc⟩)

end OutputProof

end Sabrina.OWL2.CoupledMaterialize
