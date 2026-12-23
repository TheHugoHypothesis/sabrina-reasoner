import Sabrina.CLI.Routes
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Services.ABox.IncrementalABox
import Sabrina.Services.ABox.IncrementalRL
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.OWL2.RealTransferFull
import Proofs.Semantics.Rules.SWRL
import Proofs.Services.ABox.IncrementalABox
import Proofs.Services.ABox.IncrementalRL
import Proofs.Services.ABox.SWRLAbstraction

/-!
# Answers of the incremental session engines

A session keeps two engines that follow asserted and retracted facts: EL (`IncrementalABox`) and
OWL 2 RL with rules (`IncrementalRL`). Their stored proofs and models are untrusted here: each is
checked again against the document as it is now (`base ++ abox`), and the answer is a theorem about
that document. A proof left over from a retracted fact fails the check.
-/

namespace Sabrina.CLI

open Sabrina.OWL2 Sabrina.OWL2.Datatypes Sabrina.OWL2.EL
open Sabrina.OWL2.IncrementalABox Sabrina.OWL2.IncrementalRL
open Sabrina.OWL2.FunctionalSyntax (ResolvedOFNClosure)
open Sabrina.ALC (InclusionVerdict)

/-- An asserted fact of a session: its name, its tag in the engines and the axiom. -/
abbrev Asserted := String × Nat × Axiom

def assertedAxioms (abox : List Asserted) : Ontology := abox.map fun (_, _, ax) => ax

/-! ## OWL 2 RL with rules -/

/-- The facts of the document, tagged as the engine tags them: 0 for those of the loaded text. -/
def rlFacts (base : Ontology) (abox : List Asserted) : List TaggedRLFact :=
  base.filterMap (fun ax => (RLFact.ofAxiom? ax).map (0, ·)) ++
    abox.filterMap fun (_, tag, ax) => (RLFact.ofAxiom? ax).map (tag, ·)

theorem ofAxiom?_toAxiom {ax : Axiom} {f : RLFact} (h : RLFact.ofAxiom? ax = some f) :
    f.toAxiom = ax := by
  unfold RLFact.ofAxiom? at h
  split at h <;> first | (cases h; rfl) | cases h

theorem rlFacts_mem {base : Ontology} {abox : List Asserted} :
    ∀ tf ∈ rlFacts base abox, tf.2.toAxiom ∈ base ++ assertedAxioms abox := by
  intro tf h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨ax, hax, h⟩ := List.mem_filterMap.mp h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.mem_append_left _ (ofAxiom?_toAxiom hf ▸ hax)
  · obtain ⟨⟨n, t, ax⟩, hax, h⟩ := List.mem_filterMap.mp h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.mem_append_right _ (ofAxiom?_toAxiom hf ▸ List.mem_map_of_mem (f := fun x => x.2.2) hax)

section RL

variable {c : ResolvedOFNClosure} {base : Ontology} {abox : List Asserted}

/-- The individuals the rules of the document apply to. Without rules none are needed, which keeps
    the live answers fast on large documents. -/
def rlNames (c : ResolvedOFNClosure) : List IRI := if c.rules.isEmpty then [] else ruleInds c

theorem satC_rlNames (E : List IRI) (hE : c.rules.isEmpty = true ∨ ∀ x ∈ E, x ∈ rlNames c) :
    (SWRL.SatisfiableWithRules realDatatypeMap SWRL.realBuiltinSem (rlNames c) c.ontology c.rules ↔
      SatC c E) ∧ ∀ q, (SWRL.EntailsWithRules realDatatypeMap SWRL.realBuiltinSem (rlNames c)
        c.ontology c.rules q ↔ EntC c E q) := by
  by_cases hr : c.rules = []
  · refine ⟨.trans ?_ (satC_free hr E []).symm, fun q => .trans ?_ (entC_free hr E q).symm⟩
    · rw [hr]; exact SWRL.satisfiableWithRules_nil_iff _ _ _
    · rw [hr]; exact SWRL.entailsWithRules_nil_iff _ _ _ _
  · have hn : rlNames c = ruleInds c := if_neg (by simpa using hr)
    have hE := hE.resolve_left (by simpa using hr)
    rw [hn] at hE ⊢
    have h : ∀ x, x ∈ ruleInds c E ↔ x ∈ ruleInds c := fun x => by
      simp only [ruleInds, SWRL.collectNamedIndividuals, List.mem_eraseDups, List.mem_append,
        List.append_nil] at hE ⊢
      constructor
      · rintro (h | h | h)
        · exact .inl h
        · exact .inr h
        · exact hE x h
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inl h)
    exact ⟨⟨Materialize.satisfiableWithRules_names_mono fun x => (h x).mp,
        Materialize.satisfiableWithRules_names_mono fun x => (h x).mpr⟩,
      fun q => ⟨Materialize.entailsWithRules_names_mono fun x => (h x).mpr,
        Materialize.entailsWithRules_names_mono fun x => (h x).mp⟩⟩

/-- The engine's contradiction, checked for the document; `names` is `rlNames c`, computed once. -/
def rlClash (names : { l : List IRI // l = rlNames c }) (ho : c.ontology = base ++ assertedAxioms abox) (rl : RLDRedState) :
    Option (Proved (Claim.consistency c false).Holds) :=
  match rl.clashProof with
  | none => none
  | some pf => if h : checkRLProof c.ontology c.rules names.1 (rlFacts base abox) pf .clash = true
      then some (.yes (inconsistent_holds fun hs => checkRLProof_inconsistent _ (fun _ h => h)
        (fun tf htf => ho ▸ rlFacts_mem tf htf) (names.2 ▸ h)
        ((satC_rlNames [] (.inr fun _ h => nomatch h)).1.mpr hs)))
      else none

/-- A fact the engine derived, checked for the document. -/
def rlEntailed (names : { l : List IRI // l = rlNames c })
    (ho : c.ontology = base ++ assertedAxioms abox) (rl : RLDRedState) (q : Axiom)
    (consistent : Proved (SatC c)) : Option (QueryAnswer c q) :=
  match hf : RLFact.ofAxiom? q with
  | none => none
  | some f =>
    let pf? := match f with
      | .cls x a => if x == thing then some (.topInst a) else rl.derived.get? f
      | _ => rl.derived.get? f
    match pf? with
    | none => none
    | some pf =>
      if h : ((c.rules.isEmpty || (SWRL.axiomNamedInds q).all names.1.contains) &&
          checkRLProof c.ontology c.rules names.1 (rlFacts base abox) pf (.fact f)) = true then
        some ⟨.entailed, consistent.imp fun hs => by
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          rw [names.2] at h1 h2
          have hn := satC_rlNames (c := c) (SWRL.axiomNamedInds q)
            ((Bool.or_eq_true_iff.mp h1).imp id fun h x hx => by
              simpa using List.all_eq_true.mp h x hx)
          have h0 := satC_rlNames (c := c) [] (.inr fun _ h => nomatch h)
          exact ⟨hn.1.mp (h0.1.mpr hs), (hn.2 _).mp (ofAxiom?_toAxiom hf ▸ checkRLProof_entails _
            (fun _ h => h) (fun tf htf => ho ▸ rlFacts_mem tf htf) h2)⟩⟩
      else none

/-- The engine rebuilt from the document's facts. -/
def rlRebuild (c : ResolvedOFNClosure) (base : Ontology) (abox : List Asserted) : RLDRedState :=
  (rlFacts base abox).foldl (fun st (tag, f) => (st.assertFact tag f).1)
    (.init (compileRL base c.rules))

end RL

section EL

variable {c : ResolvedOFNClosure} {base : Ontology} {abox : List Asserted}

def aboxFact? : Axiom → Option ABoxFact
  | .classAssertion (.named c) (.named a) => some (.cls c a)
  | .objectAssertion (.named r) (.named a) (.named b) =>
    if r == topObjectProperty || r == bottomObjectProperty then none else some (.obj r a b)
  | .negativeObjectAssertion (.named r) (.named a) (.named b) =>
    if r == topObjectProperty || r == bottomObjectProperty then none else some (.negObj r a b)
  | _ => none

theorem aboxFact?_toAxiom {ax : Axiom} {f : ABoxFact} (h : aboxFact? ax = some f) :
    f.toAxiom = ax := by
  unfold aboxFact? at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl
  · split at h <;> cases h; rfl
  · cases h

/-- No auxiliary name of the normalization occurs in the fact. -/
def plainFact (B : ELBase base) : ABoxFact → Bool
  | .cls x _ => !B.clsKeys.contains x
  | .obj r _ _ | .negObj r _ _ => !B.roleKeys.contains r

/-- The asserted facts for the EL engine, when all of them are plain facts. -/
def elFacts (B : ELBase base) (abox : List Asserted) :
    Option { fs : List TaggedFact // aboxOntology fs = assertedAxioms abox ∧
      ∀ tf ∈ fs, plainFact B tf.2 = true } :=
  match abox with
  | [] => some ⟨[], rfl, fun _ h => by cases h⟩
  | (_, tag, ax) :: rest =>
    match hf : aboxFact? ax, elFacts B rest with
    | some f, some ⟨fs, h1, h2⟩ =>
      if hp : plainFact B f = true then
        some ⟨(tag, f) :: fs, by
          simp only [aboxOntology, assertedAxioms, List.map_cons] at h1 ⊢
          rw [h1, aboxFact?_toAxiom hf], fun tf h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact hp
            · exact h2 tf h⟩
      else none
    | _, _ => none

/-- A model of `base` and plain facts extends to one of the normalized axioms and the facts. -/
theorem elBase_fwd (B : ELBase base) {fs : List TaggedFact}
    (hp : ∀ tf ∈ fs, plainFact B tf.2 = true) {J : Interpretation realDatatypeMap}
    (hb : satisfies J base) (hf : satisfies J (aboxOntology fs)) :
    ∃ I : Interpretation realDatatypeMap, satisfies I (elOntology B.axs) ∧
      satisfies I (aboxOntology fs) ∧
      ∀ f, plainFact B f = true → (axiomHolds I f.toAxiom ↔ axiomHolds J f.toAxiom) := by
  obtain ⟨I, hI, hc, ho, hn⟩ := B.fwd J hb
  have hag : ∀ f, plainFact B f = true → (axiomHolds I f.toAxiom ↔ axiomHolds J f.toAxiom) := by
    intro f hf
    cases f with
    | cls x a => exact hc x a (by simpa [plainFact] using hf)
    | obj r a b => exact ho r a b (by simpa [plainFact] using hf)
    | negObj r a b => exact hn r a b (by simpa [plainFact] using hf)
  refine ⟨I, hI, fun ax hax => ?_, hag⟩
  obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp hax
  exact (hag _ (hp tf htf)).mpr (hf _ (List.mem_map_of_mem (f := fun tf : TaggedFact => tf.2.toAxiom) htf))

theorem el_sat (hr : c.rules = []) (ho : c.ontology = base ++ assertedAxioms abox)
    (B : ELBase base) {fs : List TaggedFact} (hfs : aboxOntology fs = assertedAxioms abox)
    {m : ABoxModel} (h : checkABoxModel B.axs fs m = true) (E : List IRI) : SatC c E := by
  obtain ⟨hne, hs⟩ := checkABoxModel_sound h
  refine (satC_free hr E []).mpr ((satisfiable_real_iff_all _).mp
    ⟨m.toInterpretation hne, satisfies_models ?_⟩)
  rw [List.nil_append, ho, ← hfs]
  intro ax hax
  rcases List.mem_append.mp hax with hax | hax
  · exact B.bwd _ (fun a ha => hs a (List.mem_append_left _ ha)) ax hax
  · exact hs ax (List.mem_append_right _ hax)

theorem el_unsat (hr : c.rules = []) (ho : c.ontology = base ++ assertedAxioms abox)
    (B : ELBase base) {fs : List TaggedFact} (hfs : aboxOntology fs = assertedAxioms abox)
    (hp : ∀ tf ∈ fs, plainFact B tf.2 = true) {pf : ABoxProof}
    (h : checkABoxProof B.axs fs pf .clash = true) (E : List IRI) : ¬ SatC c E := by
  intro hs
  obtain ⟨i, a, hi⟩ := (satC_free hr E []).mp hs
  rw [List.nil_append, ho, ← hfs] at hi
  obtain ⟨I, h1, h2, -⟩ := elBase_fwd B hp (fun x hx => hi x (List.mem_append_left _ hx))
    (fun x hx => hi x (List.mem_append_right _ hx))
  exact checkABoxProof_sound h h1 h2

theorem el_entails (hr : c.rules = []) (ho : c.ontology = base ++ assertedAxioms abox)
    (B : ELBase base) {fs : List TaggedFact} (hfs : aboxOntology fs = assertedAxioms abox)
    (hp : ∀ tf ∈ fs, plainFact B tf.2 = true) {f : ABoxFact} (hq : plainFact B f = true)
    (h : ∀ I : Interpretation realDatatypeMap, satisfies I (elOntology B.axs) →
      satisfies I (aboxOntology fs) → axiomHolds I f.toAxiom) (E : List IRI) :
    EntC c E [f.toAxiom] := by
  refine (entC_free hr E _).mpr fun i ⟨a, hi⟩ => ⟨a, fun x hx => ?_⟩
  rw [ho, ← hfs] at hi
  obtain ⟨I, h1, h2, h3⟩ := elBase_fwd B hp (fun x hx => hi x (List.mem_append_left _ hx))
    (fun x hx => hi x (List.mem_append_right _ hx))
  rw [List.mem_singleton.mp hx]
  exact (h3 f hq).mp (h I h1 h2)

/-- Consistency by the live EL state. -/
def elConsistency (hr : c.rules = []) (ho : c.ontology = base ++ assertedAxioms abox)
    (B : ELBase base) (inc : IncrementalState) : Option (ConsAnswer c × Sum ABoxModel ABoxProof) :=
  match elFacts B abox, inc.checkConsistency with
  | some ⟨fs, hfs, _⟩, some (.inl m) =>
    if h : checkABoxModel B.axs fs m = true then
      some (⟨true, .yes ⟨fun _ => el_sat hr ho B hfs h [], fun _ => rfl⟩⟩, .inl m)
    else none
  | some ⟨fs, hfs, hp⟩, some (.inr pf) =>
    if h : checkABoxProof B.axs fs pf .clash = true then
      some (⟨false, .yes (inconsistent_holds (el_unsat hr ho B hfs hp h []))⟩, .inr pf)
    else none
  | _, _ => none

/-- What the live EL state knows about a fact. -/
inductive ELAnswer (c : ResolvedOFNClosure) (q : Axiom) where
  | inconsistent (a : QueryAnswer c q) (pf : ABoxProof)
  | entailed (p : Proved (Claim.entailment c q).Holds) (pf : ABoxProof)
  | refuted (a : QueryAnswer c q) (counter : ABoxModel) (pf : ABoxProof)
  | independent (a : QueryAnswer c q) (counter model : ABoxModel)

/-- A class or object property assertion by the live EL state. -/
def elQuery (hr : c.rules = []) (ho : c.ontology = base ++ assertedAxioms abox)
    (B : ELBase base) (inc : IncrementalState) (q : Axiom) : Option (ELAnswer c q) :=
  match elFacts B abox, hf : aboxFact? q with
  | some ⟨fs, hfs, hp⟩, some f =>
    have hfq := aboxFact?_toAxiom hf
    if hq : plainFact B f = true then
      match inc.clashProof with
      | some pf => if h : checkABoxProof B.axs fs pf .clash = true then
          some (.inconsistent ⟨.inconsistent, .yes (el_unsat hr ho B hfs hp h _)⟩ pf) else none
      | none => match f, hfq, hq with
        | .obj r a b, hfq, hq => match inc.derivedRel.get? (r, a, b) with
          | none => none
          | some pf => if h : checkABoxProof B.axs fs pf (.edge r a b) = true then
              some (.entailed (.yes (hfq ▸ el_entails hr ho B hfs hp hq
                (fun _ h1 h2 => checkABoxProof_sound h h1 h2) _)) pf)
            else none
        | .negObj .., _, _ => none
        | .cls x a, hfq, hq =>
          let pf? := if x == thing then some (ABoxProof.topInst a) else inc.derivedCls.get? (a, x)
          match pf? with
          | some pf => if h : checkABoxProof B.axs fs pf (.inst x a) = true then
              some (.entailed (.yes (hfq ▸ el_entails hr ho B hfs hp hq
                (fun _ h1 h2 => checkABoxProof_sound h h1 h2) _)) pf)
            else none
          | none =>
            let m := inc.extractModel [a]
            match hu : m.resolveInd a with
            | none => none
            | some u =>
              if hm : (checkABoxModel B.axs fs m && m.base.nodes.contains u &&
                  !m.base.hasCls x u) = true then
                have hne : ∀ E, ¬ EntC c E [q] := fun E he => by
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hm
                  refine checkABoxModel_counter_cls hm.1.1 hu hm.1.2 hm.2 fun i ⟨s, hs⟩ => ?_
                  have he := (entails_real_iff_all _ _).mpr ((entC_free hr E _).mp he)
                  rw [ho, ← hfs, ← hfq] at he
                  refine he i ⟨s, fun y hy => ?_⟩
                  rcases List.mem_append.mp hy with hy | hy
                  · exact B.bwd _ (fun z hz => hs z (List.mem_append_left _ hz)) y hy
                  · exact hs y (List.mem_append_right _ hy)
                have hsat : ∀ E, SatC c E := fun E => el_sat hr ho B hfs
                  (by simp only [Bool.and_eq_true] at hm; exact hm.1.1) E
                -- Is the document consistent with the fact?
                let c' : ResolvedOFNClosure := { c with ontology := base ++ assertedAxioms (("", 0, q) :: abox) }
                have hfs' : aboxOntology ((0, .cls x a) :: fs) = assertedAxioms (("", 0, q) :: abox) := by
                  simp only [aboxOntology, assertedAxioms, List.map_cons] at hfs ⊢
                  rw [hfs, hfq]
                have hc' : ∀ E, SatC c' E ↔ SatC c E [q] := fun E => by
                  rw [satC_free (c := c') hr E [], satC_free hr E [q], ho]
                  refine exists_congr fun i => exists_congr fun s => forall_congr' fun y => ?_
                  simp only [c', assertedAxioms, List.map_cons, List.nil_append, List.mem_append,
                    List.mem_cons, List.not_mem_nil, or_false]
                  constructor
                  · intro h hy
                    rcases hy with hy | hy | hy
                    · exact h (.inr (.inl hy))
                    · exact h (.inl hy)
                    · exact h (.inr (.inr hy))
                  · intro h hy
                    rcases hy with hy | hy | hy
                    · exact h (.inr (.inl hy))
                    · exact h (.inl hy)
                    · exact h (.inr (.inr hy))
                let plus := (inc.assertFact 0 (.cls x a)).1
                match plus.clashProof with
                | some pf => if h : checkABoxProof B.axs ((0, .cls x a) :: fs) pf .clash = true then
                    some (.refuted ⟨.refuted, .yes ⟨hsat _, fun h' =>
                      el_unsat (c := c') hr rfl B hfs' (fun tf htf => by
                        rcases List.mem_cons.mp htf with rfl | htf
                        · exact hq
                        · exact hp tf htf) h _ ((hc' _).mpr h')⟩⟩ m pf)
                  else none
                | none =>
                  let m' := plus.extractModel [a]
                  if h : checkABoxModel B.axs ((0, .cls x a) :: fs) m' = true then
                    some (.independent ⟨.independent, .yes
                      ⟨(hc' _).mp (el_sat (c := c') hr rfl B hfs' h _), hne _⟩⟩ m m')
                  else none
              else none
    else none
  | _, _ => none

end EL

end Sabrina.CLI
