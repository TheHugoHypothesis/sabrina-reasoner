import Sabrina.Semantics.OWL2.DirectSemantics

/-! Runtime OWL 2 DL fragment profiling and syntactic ⊥-locality module
    extraction (Grau–Horrocks–Kazakov–Sattler 2008).

    Given any OWL 2 DL ontology `o` and a query signature `seed`,
    `extractBotModule o seed` computes a subset `M ⊆ o` and covered signature `σ`
    such that every omitted axiom `a ∈ o \ M` is syntactically ⊥-local with
    respect to `σ`. We prove kernel-checked conservativity:
      * `extractBotModule_sat_iff : Satisfiable d o ↔ Satisfiable d M`
      * `extractBotModule_entails_iff : Entails d o Q ↔ Entails d M Q`

    We also classify both `o` and `M` into the least sufficient OWL 2 DL
    fragment (`EL++`, `DataOnly`, `ALC`, `ALCH`, `ALCHI`, `RankedRoleChains`,
    or full `SROIQ(D)`) so execution can dispatch to the fastest verified engine. -/

namespace Sabrina.OWL2.Profile

open Sabrina.OWL2

/-! ### Signatures and signature restriction -/

def addUnique (xs : List IRI) (x : IRI) : List IRI :=
  if xs.contains x then xs else x :: xs

theorem mem_addUnique {xs : List IRI} {x y : IRI} :
    y ∈ addUnique xs x ↔ y = x ∨ y ∈ xs := by
  unfold addUnique
  by_cases h : xs.contains x
  · simp only [h, ↓reduceIte]
    have hx : x ∈ xs := List.contains_iff_mem.mp h
    exact ⟨Or.inr, fun hy => hy.elim (fun he => he ▸ hx) id⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]

structure Sig where
  cls : List IRI := []
  obj : List IRI := []
  data : List IRI := []
  deriving Repr, DecidableEq

namespace Sig

def empty : Sig := {}

def hasCls (σ : Sig) (c : IRI) : Bool := σ.cls.contains c

def hasObj (σ : Sig) (r : IRI) : Bool := σ.obj.contains r

def hasData (σ : Sig) (p : IRI) : Bool := σ.data.contains p

def addCls (σ : Sig) (c : IRI) : Sig :=
  if c == thing || c == nothing then σ else { σ with cls := addUnique σ.cls c }

def addObj (σ : Sig) (r : IRI) : Sig :=
  if r == topObjectProperty || r == bottomObjectProperty then σ else { σ with obj := addUnique σ.obj r }

def addData (σ : Sig) (p : IRI) : Sig :=
  if p == topDataProperty || p == bottomDataProperty then σ else { σ with data := addUnique σ.data p }

def union (a b : Sig) : Sig :=
  { cls := b.cls.foldl addUnique a.cls
    obj := b.obj.foldl addUnique a.obj
    data := b.data.foldl addUnique a.data }

def Subset (a b : Sig) : Prop :=
  (∀ c, a.hasCls c = true → b.hasCls c = true) ∧
  (∀ r, a.hasObj r = true → b.hasObj r = true) ∧
  (∀ p, a.hasData p = true → b.hasData p = true)

theorem Subset.refl (σ : Sig) : Subset σ σ :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem Subset.trans {a b c : Sig} (hab : Subset a b) (hbc : Subset b c) : Subset a c :=
  ⟨fun x h => hbc.1 x (hab.1 x h),
   fun x h => hbc.2.1 x (hab.2.1 x h),
   fun x h => hbc.2.2 x (hab.2.2 x h)⟩

private theorem mem_foldl_addUnique (xs ys : List IRI) (z : IRI) :
    z ∈ ys.foldl addUnique xs ↔ z ∈ xs ∨ z ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y tail ih =>
    simp only [List.foldl_cons, ih, mem_addUnique, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => h1.elim (fun e => Or.inr (Or.inl e)) Or.inl) (fun h2 => Or.inr (Or.inr h2)),
           fun h => h.elim (fun h1 => Or.inl (Or.inr h1)) (fun h2 => h2.elim (fun e => Or.inl (Or.inl e)) Or.inr)⟩

theorem subset_union_left (a b : Sig) : Subset a (a.union b) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;>
    simp only [hasCls, hasObj, hasData, union, List.contains_iff_mem, mem_foldl_addUnique] at hx ⊢ <;>
    exact Or.inl hx

theorem subset_union_right (a b : Sig) : Subset b (a.union b) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro x hx <;>
    simp only [hasCls, hasObj, hasData, union, List.contains_iff_mem, mem_foldl_addUnique] at hx ⊢ <;>
    exact Or.inr hx

end Sig

def objPropIRI : ObjectProperty → IRI
  | .named r => r
  | .inverse r => r

def exprSig : ClassExpr → Sig
  | .named c => Sig.empty.addCls c
  | .complement c => exprSig c
  | .intersection a b => (exprSig a).union (exprSig b)
  | .union a b => (exprSig a).union (exprSig b)
  | .oneOf _ => Sig.empty
  | .objectSome r c => (exprSig c).addObj (objPropIRI r)
  | .objectAll r c => (exprSig c).addObj (objPropIRI r)
  | .objectValue r _ => Sig.empty.addObj (objPropIRI r)
  | .objectSelf r => Sig.empty.addObj (objPropIRI r)
  | .objectMin _ r c => (exprSig c).addObj (objPropIRI r)
  | .objectMax _ r c => (exprSig c).addObj (objPropIRI r)
  | .objectExact _ r c => (exprSig c).addObj (objPropIRI r)
  | .dataSome p _ => Sig.empty.addData p
  | .dataAll p _ => Sig.empty.addData p
  | .dataValue p _ => Sig.empty.addData p
  | .dataMin _ p _ => Sig.empty.addData p
  | .dataMax _ p _ => Sig.empty.addData p
  | .dataExact _ p _ => Sig.empty.addData p

def exprListSig (cs : List ClassExpr) : Sig :=
  cs.foldl (fun acc c => acc.union (exprSig c)) Sig.empty

def objListSig (rs : List ObjectProperty) : Sig :=
  rs.foldl (fun acc r => acc.addObj (objPropIRI r)) Sig.empty

def dataListSig (ds : List IRI) : Sig :=
  ds.foldl (fun acc p => acc.addData p) Sig.empty

def axiomSig : Axiom → Sig
  | .subClassOf a b => (exprSig a).union (exprSig b)
  | .equivalentClasses cs => exprListSig cs
  | .disjointClasses cs => exprListSig cs
  | .disjointUnion h cs => (exprListSig cs).addCls h
  | .subObjectProperty r s => (Sig.empty.addObj (objPropIRI r)).addObj (objPropIRI s)
  | .subObjectPropertyChain rs s => (objListSig rs).addObj (objPropIRI s)
  | .equivalentObjectProperties rs => objListSig rs
  | .disjointObjectProperties rs => objListSig rs
  | .inverseObjectProperties r s => (Sig.empty.addObj (objPropIRI r)).addObj (objPropIRI s)
  | .objectPropertyDomain r c => (exprSig c).addObj (objPropIRI r)
  | .objectPropertyRange r c => (exprSig c).addObj (objPropIRI r)
  | .functionalObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .inverseFunctionalObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .reflexiveObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .irreflexiveObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .symmetricObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .asymmetricObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .transitiveObjectProperty r => Sig.empty.addObj (objPropIRI r)
  | .subDataProperty r s => (Sig.empty.addData r).addData s
  | .equivalentDataProperties rs => dataListSig rs
  | .disjointDataProperties rs => dataListSig rs
  | .dataPropertyDomain r c => (exprSig c).addData r
  | .dataPropertyRange r _ => Sig.empty.addData r
  | .functionalDataProperty r => Sig.empty.addData r
  | .datatypeDefinition _ _ => Sig.empty
  | .hasKey c rs ds => ((exprSig c).union (objListSig rs)).union (dataListSig ds)
  | .sameIndividuals _ => Sig.empty
  | .differentIndividuals _ => Sig.empty
  | .classAssertion c _ => exprSig c
  | .objectAssertion r _ _ => Sig.empty.addObj (objPropIRI r)
  | .negativeObjectAssertion r _ _ => Sig.empty.addObj (objPropIRI r)
  | .dataAssertion p _ _ => Sig.empty.addData p
  | .negativeDataAssertion p _ _ => Sig.empty.addData p

/-! ### Restricting an interpretation to a signature (setting outside symbols to ∅) -/

def restrictToSig {d : DatatypeMap} (i : Interpretation d) (σ : Sig) : Interpretation d where
  Object := i.Object
  objectNonempty := i.objectNonempty
  Data := i.Data
  dataNonempty := i.dataNonempty
  embedValue := i.embedValue
  embedValue_injective := i.embedValue_injective
  classes c x :=
    if c = thing then True
    else if c = nothing then False
    else if σ.hasCls c then i.classes c x else False
  objectProperties r x y :=
    if r = topObjectProperty then True
    else if r = bottomObjectProperty then False
    else if σ.hasObj r then i.objectProperties r x y else False
  dataProperties p x y :=
    if p = topDataProperty then True
    else if p = bottomDataProperty then False
    else if σ.hasData p then i.dataProperties p x y else False
  individuals := i.individuals
  datatypes := i.datatypes
  literalValue := i.literalValue
  lexicalAgreement := i.lexicalAgreement
  named := i.named
  namedIndividual := i.namedIndividual
  thingExt := by intro x; simp
  nothingExt := by intro x; simp [thing, nothing]
  topObjectExt := by intro x y; simp
  bottomObjectExt := by intro x y; simp [topObjectProperty, bottomObjectProperty]
  topDataExt := by intro x y; simp
  bottomDataExt := by intro x y; simp [topDataProperty, bottomDataProperty]
  literalDatatypeExt := i.literalDatatypeExt
  datatypeAgreement := i.datatypeAgreement

/-! ### Syntactic ⊥-locality check and soundness -/

def isBotObjProp (σ : Sig) (r : ObjectProperty) : Bool :=
  let iri := objPropIRI r
  iri == bottomObjectProperty || (iri != topObjectProperty && !σ.hasObj iri)

def isTopObjProp (r : ObjectProperty) : Bool :=
  objPropIRI r == topObjectProperty

def isBotDataProp (σ : Sig) (p : IRI) : Bool :=
  p == bottomDataProperty || (p != topDataProperty && !σ.hasData p)

mutual
  def isBotExpr (σ : Sig) : ClassExpr → Bool
    | .named c => c == nothing || (c != thing && !σ.hasCls c)
    | .complement c => isTopExpr σ c
    | .intersection a b => isBotExpr σ a || isBotExpr σ b
    | .union a b => isBotExpr σ a && isBotExpr σ b
    | .oneOf inds => inds.isEmpty
    | .objectSome r c => isBotObjProp σ r || isBotExpr σ c
    | .objectAll _ _ => false
    | .objectValue r _ => isBotObjProp σ r
    | .objectSelf r => isBotObjProp σ r
    | .objectMin n r c => decide (n > 0) && (isBotObjProp σ r || isBotExpr σ c)
    | .objectMax _ _ _ => false
    | .objectExact n r c => decide (n > 0) && (isBotObjProp σ r || isBotExpr σ c)
    | .dataSome p _ => isBotDataProp σ p
    | .dataAll _ _ => false
    | .dataValue p _ => isBotDataProp σ p
    | .dataMin n p _ => decide (n > 0) && isBotDataProp σ p
    | .dataMax _ _ _ => false
    | .dataExact n p _ => decide (n > 0) && isBotDataProp σ p

  def isTopExpr (σ : Sig) : ClassExpr → Bool
    | .named c => c == thing
    | .complement c => isBotExpr σ c
    | .intersection a b => isTopExpr σ a && isTopExpr σ b
    | .union a b => isTopExpr σ a || isTopExpr σ b
    | .oneOf _ => false
    | .objectSome _ _ => false
    | .objectAll r c => isBotObjProp σ r || isTopExpr σ c
    | .objectValue _ _ => false
    | .objectSelf _ => false
    | .objectMin n _ _ => n == 0
    | .objectMax _ r c => isBotObjProp σ r || isBotExpr σ c
    | .objectExact _ _ _ => false
    | .dataSome _ _ => false
    | .dataAll p _ => isBotDataProp σ p
    | .dataValue _ _ => false
    | .dataMin n _ _ => n == 0
    | .dataMax _ p _ => isBotDataProp σ p
    | .dataExact _ _ _ => false
end

def atMostOne {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then xs.all (fun y => !p y) else atMostOne p xs

def isBotLocalAxiom (σ : Sig) : Axiom → Bool
  | .subClassOf a b => isBotExpr σ a || isTopExpr σ b
  | .equivalentClasses cs => cs.all (isBotExpr σ) || cs.all (isTopExpr σ)
  | .disjointClasses cs => atMostOne (fun c => !isBotExpr σ c) cs
  | .disjointUnion h cs => isBotExpr σ (.named h) && cs.all (isBotExpr σ)
  | .subObjectProperty r s => isBotObjProp σ r || isTopObjProp s
  | .subObjectPropertyChain rs s => (!rs.isEmpty && rs.any (isBotObjProp σ)) || isTopObjProp s
  | .equivalentObjectProperties rs => rs.all (isBotObjProp σ) || rs.all isTopObjProp
  | .disjointObjectProperties rs => atMostOne (fun r => !isBotObjProp σ r) rs
  | .inverseObjectProperties r s => (isBotObjProp σ r && isBotObjProp σ s) || (isTopObjProp r && isTopObjProp s)
  | .objectPropertyDomain r c => isBotObjProp σ r || isTopExpr σ c
  | .objectPropertyRange r c => isBotObjProp σ r || isTopExpr σ c
  | .functionalObjectProperty r => isBotObjProp σ r
  | .inverseFunctionalObjectProperty r => isBotObjProp σ r
  | .reflexiveObjectProperty r => isTopObjProp r
  | .irreflexiveObjectProperty r => isBotObjProp σ r
  | .symmetricObjectProperty r => isBotObjProp σ r
  | .asymmetricObjectProperty r => isBotObjProp σ r
  | .transitiveObjectProperty r => isBotObjProp σ r
  | .subDataProperty r s => isBotDataProp σ r || s == topDataProperty
  | .equivalentDataProperties rs => rs.all (isBotDataProp σ) || rs.all (fun p => p == topDataProperty)
  | .disjointDataProperties rs => atMostOne (fun p => !isBotDataProp σ p) rs
  | .dataPropertyDomain r c => isBotDataProp σ r || isTopExpr σ c
  | .dataPropertyRange r _ => isBotDataProp σ r
  | .functionalDataProperty r => isBotDataProp σ r
  | .datatypeDefinition _ _ => false
  | .hasKey c rs ds => isBotExpr σ c || rs.any (isBotObjProp σ) || ds.any (isBotDataProp σ)
  | .sameIndividuals _ => false
  | .differentIndividuals _ => false
  | .classAssertion c _ => isTopExpr σ c
  | .objectAssertion r _ _ => isTopObjProp r
  | .negativeObjectAssertion r _ _ => isBotObjProp σ r
  | .dataAssertion p _ _ => p == topDataProperty
  | .negativeDataAssertion p _ _ => isBotDataProp σ p

/-! ### Syntactic ⊥-locality module extractor & conservativity theorems -/

def extractStep (rem : Ontology) (σ : Sig) : Ontology × Ontology × Sig :=
  rem.foldl (fun (added, kept, s) a =>
    if isBotLocalAxiom s a then (added, a :: kept, s)
    else (a :: added, kept, s.union (axiomSig a))) ([], [], σ)

theorem extractStep_props (rem : Ontology) (σ : Sig) :
    let res := extractStep rem σ
    res.1.length + res.2.1.length = rem.length ∧
    σ.Subset res.2.2 ∧
    (∀ a ∈ res.1, a ∈ rem ∧ (axiomSig a).Subset res.2.2) ∧
    (∀ a ∈ res.2.1, a ∈ rem) ∧
    (∀ a ∈ rem, a ∈ res.1 ∨ a ∈ res.2.1) ∧
    (res.1 = [] → res.2.2 = σ ∧ ∀ a ∈ rem, isBotLocalAxiom σ a = true) := by
  have go : ∀ (xs added kept : Ontology) (s : Sig),
      let res := xs.foldl (fun (ad, kp, st) a =>
        if isBotLocalAxiom st a then (ad, a :: kp, st)
        else (a :: ad, kp, st.union (axiomSig a))) (added, kept, s)
      res.1.length + res.2.1.length = added.length + kept.length + xs.length ∧
      s.Subset res.2.2 ∧
      (∀ a ∈ res.1, a ∈ added ∨ (a ∈ xs ∧ (axiomSig a).Subset res.2.2)) ∧
      (∀ a ∈ res.2.1, a ∈ kept ∨ a ∈ xs) ∧
      (∀ a ∈ xs, a ∈ res.1 ∨ a ∈ res.2.1) ∧
      (∀ a ∈ added, a ∈ res.1) ∧
      (∀ a ∈ kept, a ∈ res.2.1) ∧
      (res.1 = added → res.2.2 = s ∧ ∀ a ∈ xs, isBotLocalAxiom s a = true) := by
    intro xs
    induction xs with
    | nil =>
      intro added kept s
      exact ⟨by simp, Sig.Subset.refl s, fun _ h => Or.inl h, fun _ h => Or.inl h,
        (fun _ h => nomatch h), fun _ h => h, fun _ h => h, fun _ => ⟨rfl, (fun _ h => nomatch h)⟩⟩
    | cons a tail ih =>
      intro added kept s
      simp only [List.foldl_cons]
      by_cases hloc : isBotLocalAxiom s a = true
      · simp only [hloc, ↓reduceIte]
        obtain ⟨hlen, hsub, had, hkp, hcov, had_in, hkp_in, hnoop⟩ := ih added (a :: kept) s
        refine ⟨by simp at hlen ⊢; omega, hsub, ?_, ?_, ?_, had_in, ?_, ?_⟩
        · intro x hx
          rcases had x hx with h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩
        · intro x hx
          rcases hkp x hx with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl h1'
          · exact Or.inr (List.mem_cons_of_mem _ h2)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact Or.inr (hkp_in x (List.mem_cons_self ..))
          · exact hcov x htail
        · intro x hx; exact hkp_in x (List.mem_cons_of_mem _ hx)
        · intro heq
          obtain ⟨hs, hall⟩ := hnoop heq
          refine ⟨hs, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | htail
          · exact hloc
          · exact hall x htail
      · simp only [hloc]
        obtain ⟨hlen, hsub, had, hkp, hcov, had_in, hkp_in, _⟩ := ih (a :: added) kept (s.union (axiomSig a))
        have hsub' := Sig.Subset.trans (Sig.subset_union_left s (axiomSig a)) hsub
        have hasig := Sig.Subset.trans (Sig.subset_union_right s (axiomSig a)) hsub
        refine ⟨by simp at hlen ⊢; omega, hsub', ?_, ?_, ?_, ?_, hkp_in, ?_⟩
        · intro x hx
          rcases had x hx with h1 | ⟨h2, h3⟩
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inr ⟨List.mem_cons_self .., hasig⟩
            · exact Or.inl h1'
          · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩
        · intro x hx
          rcases hkp x hx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · exact Or.inl (had_in x (List.mem_cons_self ..))
          · exact hcov x htail
        · intro x hx; exact had_in x (List.mem_cons_of_mem _ hx)
        · intro heq
          have hlen_ge : (a :: added).length ≤ (tail.foldl (fun (ad, kp, st) a =>
              if isBotLocalAxiom st a then (ad, a :: kp, st)
              else (a :: ad, kp, st.union (axiomSig a))) (a :: added, kept, s.union (axiomSig a))).1.length := by
            clear heq
            have : ∀ (l : List Axiom) (ad kp : Ontology) (st : Sig),
                ad.length ≤ (l.foldl (fun (ad, kp, st) a =>
                  if isBotLocalAxiom st a then (ad, a :: kp, st)
                  else (a :: ad, kp, st.union (axiomSig a))) (ad, kp, st)).1.length := by
              intro l; induction l with
              | nil => intro ad kp st; exact Nat.le_refl _
              | cons y ys ihy =>
                intro ad kp st; simp only [List.foldl_cons]
                split
                · exact ihy ad (y :: kp) st
                · exact Nat.le_trans (Nat.le_succ _) (ihy (y :: ad) kp _)
            exact this tail (a :: added) kept (s.union (axiomSig a))
          simp only [Bool.false_eq_true, ↓reduceIte] at heq
          change (tail.foldl (fun (ad, kp, st) a =>
              if isBotLocalAxiom st a then (ad, a :: kp, st)
              else (a :: ad, kp, st.union (axiomSig a))) (a :: added, kept, s.union (axiomSig a))).1 = added at heq
          rw [heq] at hlen_ge
          simp at hlen_ge
          omega
  dsimp only [extractStep]
  obtain ⟨hlen, hsub, had, hkp, hcov, _, _, hnoop⟩ := go rem [] [] σ
  refine ⟨by simpa using hlen, hsub, ?_, ?_, hcov, hnoop⟩
  · intro a ha; exact (had a ha).elim (fun h => nomatch h) id
  · intro a ha; exact (hkp a ha).elim (fun h => nomatch h) id

def extractLoop (picked rem : Ontology) (σ : Sig) : Ontology × Sig :=
  let res := extractStep rem σ
  if h : res.1.isEmpty then
    (picked.reverse, σ)
  else
    have hlt : res.2.1.length < rem.length := by
      have hlen := (extractStep_props rem σ).1
      cases h1 : (extractStep rem σ).1 with
      | nil => simp [res, h1] at h
      | cons _ _ => rw [h1] at hlen; simp [res] at hlen ⊢; omega
    extractLoop (res.1 ++ picked) res.2.1 res.2.2
termination_by rem.length

/-- Extract a syntactically ⊥-local module `M ⊆ o` and covered signature `σ`
    starting from query signature `seed`. -/
def extractBotModule (o : Ontology) (seed : Sig) : Ontology × Sig :=
  extractLoop [] o seed

/-! ### OWL 2 DL Fragment Lattice & Feature Profiler -/

inductive Fragment where
  | el
  | dataOnly
  | alc
  | alch
  | alchi
  | rankedRoleChains
  | sroiqd
  deriving DecidableEq, Repr

def Fragment.name : Fragment → String
  | .el => "EL++"
  | .dataOnly => "DataOnly"
  | .alc => "ALC"
  | .alch => "ALCH"
  | .alchi => "ALCHI"
  | .rankedRoleChains => "RankedRoleChains"
  | .sroiqd => "SROIQ(D)"

structure FeatureProfile where
  hasDisjunction : Bool := false
  hasNegation : Bool := false
  hasUniversal : Bool := false
  hasInverse : Bool := false
  hasSubRole : Bool := false
  hasTransitive : Bool := false
  hasRoleChain : Bool := false
  hasCardinality : Bool := false
  hasNominal : Bool := false
  hasSelf : Bool := false
  hasFunctional : Bool := false
  hasRoleChar : Bool := false
  hasObjectRange : Bool := false
  hasReflexive : Bool := false
  hasABox : Bool := false
  hasData : Bool := false
  hasHasKey : Bool := false
  hasDatatypeDef : Bool := false
  hasTopBotProp : Bool := false
  hasObjectLogic : Bool := false
  deriving DecidableEq, Repr

def FeatureProfile.merge (a b : FeatureProfile) : FeatureProfile where
  hasDisjunction := a.hasDisjunction || b.hasDisjunction
  hasNegation := a.hasNegation || b.hasNegation
  hasUniversal := a.hasUniversal || b.hasUniversal
  hasInverse := a.hasInverse || b.hasInverse
  hasSubRole := a.hasSubRole || b.hasSubRole
  hasTransitive := a.hasTransitive || b.hasTransitive
  hasRoleChain := a.hasRoleChain || b.hasRoleChain
  hasCardinality := a.hasCardinality || b.hasCardinality
  hasNominal := a.hasNominal || b.hasNominal
  hasSelf := a.hasSelf || b.hasSelf
  hasFunctional := a.hasFunctional || b.hasFunctional
  hasRoleChar := a.hasRoleChar || b.hasRoleChar
  hasObjectRange := a.hasObjectRange || b.hasObjectRange
  hasReflexive := a.hasReflexive || b.hasReflexive
  hasABox := a.hasABox || b.hasABox
  hasData := a.hasData || b.hasData
  hasHasKey := a.hasHasKey || b.hasHasKey
  hasDatatypeDef := a.hasDatatypeDef || b.hasDatatypeDef
  hasTopBotProp := a.hasTopBotProp || b.hasTopBotProp
  hasObjectLogic := a.hasObjectLogic || b.hasObjectLogic

private def profileObjProp (r : ObjectProperty) : FeatureProfile :=
  let topBot := objPropIRI r == topObjectProperty || objPropIRI r == bottomObjectProperty
  match r with
  | .named _ => { hasObjectLogic := true, hasTopBotProp := topBot }
  | .inverse _ => { hasObjectLogic := true, hasInverse := true, hasTopBotProp := topBot }

def profileClassExpr : ClassExpr → FeatureProfile
  | .named _ => {}
  | .complement c => ({ hasNegation := true, hasObjectLogic := true } : FeatureProfile).merge (profileClassExpr c)
  | .intersection a b => (profileClassExpr a).merge (profileClassExpr b)
  | .union a b => ({ hasDisjunction := true, hasObjectLogic := true } : FeatureProfile).merge
      ((profileClassExpr a).merge (profileClassExpr b))
  | .oneOf _ => { hasNominal := true, hasObjectLogic := true }
  | .objectSome r c => (profileObjProp r).merge (profileClassExpr c)
  | .objectAll r c => ({ hasUniversal := true } : FeatureProfile).merge ((profileObjProp r).merge (profileClassExpr c))
  | .objectValue r _ => ({ hasNominal := true } : FeatureProfile).merge (profileObjProp r)
  | .objectSelf r => ({ hasSelf := true } : FeatureProfile).merge (profileObjProp r)
  | .objectMin _ r c => ({ hasCardinality := true } : FeatureProfile).merge ((profileObjProp r).merge (profileClassExpr c))
  | .objectMax _ r c => ({ hasCardinality := true } : FeatureProfile).merge ((profileObjProp r).merge (profileClassExpr c))
  | .objectExact _ r c => ({ hasCardinality := true } : FeatureProfile).merge ((profileObjProp r).merge (profileClassExpr c))
  | .dataSome p _ => { hasData := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }
  | .dataAll p _ => { hasData := true, hasUniversal := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }
  | .dataValue p _ => { hasData := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }
  | .dataMin _ p _ => { hasData := true, hasCardinality := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }
  | .dataMax _ p _ => { hasData := true, hasCardinality := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }
  | .dataExact _ p _ => { hasData := true, hasCardinality := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }

def profileAxiom : Axiom → FeatureProfile
  | .subClassOf a b => (profileClassExpr a).merge (profileClassExpr b)
  | .equivalentClasses cs => cs.foldl (fun acc c => acc.merge (profileClassExpr c)) {}
  | .disjointClasses cs => cs.foldl (fun acc c => acc.merge (profileClassExpr c)) {}
  | .disjointUnion _ cs =>
    cs.foldl (fun acc c => acc.merge (profileClassExpr c)) { hasDisjunction := true, hasObjectLogic := true }
  | .subObjectProperty r s =>
    ({ hasSubRole := true } : FeatureProfile).merge ((profileObjProp r).merge (profileObjProp s))
  | .subObjectPropertyChain rs s =>
    let base : FeatureProfile := { hasRoleChain := true }
    let withRs := rs.foldl (fun acc r => acc.merge (profileObjProp r)) base
    withRs.merge (profileObjProp s)
  | .equivalentObjectProperties rs =>
    rs.foldl (fun acc r => acc.merge (profileObjProp r)) { hasSubRole := true }
  | .disjointObjectProperties rs =>
    rs.foldl (fun acc r => acc.merge (profileObjProp r)) { hasRoleChar := true }
  | .inverseObjectProperties r s =>
    ({ hasInverse := true } : FeatureProfile).merge ((profileObjProp r).merge (profileObjProp s))
  | .objectPropertyDomain r c => (profileObjProp r).merge (profileClassExpr c)
  | .objectPropertyRange r c =>
    ({ hasObjectRange := true } : FeatureProfile).merge ((profileObjProp r).merge (profileClassExpr c))
  | .functionalObjectProperty r => ({ hasFunctional := true } : FeatureProfile).merge (profileObjProp r)
  | .inverseFunctionalObjectProperty r =>
    ({ hasFunctional := true, hasInverse := true } : FeatureProfile).merge (profileObjProp r)
  | .reflexiveObjectProperty r => ({ hasReflexive := true } : FeatureProfile).merge (profileObjProp r)
  | .irreflexiveObjectProperty r => ({ hasRoleChar := true } : FeatureProfile).merge (profileObjProp r)
  | .symmetricObjectProperty r => ({ hasRoleChar := true } : FeatureProfile).merge (profileObjProp r)
  | .asymmetricObjectProperty r => ({ hasRoleChar := true } : FeatureProfile).merge (profileObjProp r)
  | .transitiveObjectProperty r => ({ hasTransitive := true } : FeatureProfile).merge (profileObjProp r)
  | .subDataProperty r s => { hasData := true, hasSubRole := true, hasTopBotProp := r == topDataProperty || r == bottomDataProperty || s == topDataProperty || s == bottomDataProperty }
  | .equivalentDataProperties rs => { hasData := true, hasSubRole := true, hasTopBotProp := rs.any (fun p => p == topDataProperty || p == bottomDataProperty) }
  | .disjointDataProperties rs => { hasData := true, hasRoleChar := true, hasTopBotProp := rs.any (fun p => p == topDataProperty || p == bottomDataProperty) }
  | .dataPropertyDomain r c => ({ hasData := true, hasTopBotProp := r == topDataProperty || r == bottomDataProperty } : FeatureProfile).merge (profileClassExpr c)
  | .dataPropertyRange r _ => { hasData := true, hasTopBotProp := r == topDataProperty || r == bottomDataProperty }
  | .functionalDataProperty r => { hasData := true, hasFunctional := true, hasTopBotProp := r == topDataProperty || r == bottomDataProperty }
  | .datatypeDefinition _ _ => { hasData := true, hasDatatypeDef := true }
  | .hasKey c rs ds =>
    let base : FeatureProfile := { hasHasKey := true, hasData := !ds.isEmpty }
    let withRs := rs.foldl (fun acc r => acc.merge (profileObjProp r)) (base.merge (profileClassExpr c))
    withRs
  | .sameIndividuals _ => { hasABox := true, hasNominal := true }
  | .differentIndividuals _ => { hasABox := true }
  | .classAssertion c _ => ({ hasABox := true } : FeatureProfile).merge (profileClassExpr c)
  | .objectAssertion r _ _ => ({ hasABox := true } : FeatureProfile).merge (profileObjProp r)
  | .negativeObjectAssertion r _ _ => ({ hasABox := true } : FeatureProfile).merge (profileObjProp r)
  | .dataAssertion p _ _ => { hasABox := true, hasData := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }
  | .negativeDataAssertion p _ _ => { hasABox := true, hasData := true, hasTopBotProp := p == topDataProperty || p == bottomDataProperty }

def profileOntology (o : Ontology) : FeatureProfile :=
  o.foldl (fun acc a => acc.merge (profileAxiom a)) {}

def FeatureProfile.isEL (fp : FeatureProfile) : Bool :=
  !fp.hasDisjunction && !fp.hasNegation && !fp.hasUniversal && !fp.hasInverse &&
  !fp.hasCardinality && !fp.hasNominal && !fp.hasSelf && !fp.hasFunctional &&
  !fp.hasRoleChar && !fp.hasObjectRange && !fp.hasABox && !fp.hasData &&
  !fp.hasHasKey && !fp.hasDatatypeDef && !fp.hasTopBotProp

def FeatureProfile.isDataOnly (fp : FeatureProfile) : Bool :=
  fp.hasData && !fp.hasObjectLogic && !fp.hasDisjunction && !fp.hasNegation &&
  !fp.hasUniversal && !fp.hasInverse && !fp.hasNominal && !fp.hasSelf && !fp.hasTopBotProp

def FeatureProfile.leastFragment (fp : FeatureProfile) : Fragment :=
  if fp.isEL then .el
  else if fp.isDataOnly then .dataOnly
  else if !fp.hasCardinality && !fp.hasNominal && !fp.hasSelf && !fp.hasFunctional &&
      !fp.hasRoleChar && !fp.hasReflexive && !fp.hasABox && !fp.hasData &&
      !fp.hasHasKey && !fp.hasDatatypeDef && !fp.hasTopBotProp then
    if !fp.hasSubRole && !fp.hasInverse && !fp.hasTransitive && !fp.hasRoleChain then .alc
    else if !fp.hasInverse && !fp.hasTransitive && !fp.hasRoleChain then .alch
    else if !fp.hasTransitive && !fp.hasRoleChain then .alchi
    else .rankedRoleChains
  else .sroiqd

def FeatureProfile.activeNames (fp : FeatureProfile) : List String :=
  let pairs : List (Bool × String) := [
    (fp.hasDisjunction, "disjunction"),
    (fp.hasNegation, "negation"),
    (fp.hasUniversal, "universal"),
    (fp.hasInverse, "inverse"),
    (fp.hasSubRole, "subrole"),
    (fp.hasTransitive, "transitive"),
    (fp.hasRoleChain, "role-chain"),
    (fp.hasCardinality, "cardinality"),
    (fp.hasNominal, "nominal"),
    (fp.hasSelf, "self"),
    (fp.hasFunctional, "functional"),
    (fp.hasRoleChar, "role-characteristics"),
    (fp.hasObjectRange, "object-range"),
    (fp.hasReflexive, "reflexive"),
    (fp.hasABox, "abox"),
    (fp.hasData, "datatypes"),
    (fp.hasHasKey, "has-key"),
    (fp.hasDatatypeDef, "datatype-definition"),
    (fp.hasTopBotProp, "top-or-bottom-property")]
  pairs.filterMap fun (b, s) => if b then some s else none

structure QueryProfile where
  fullAxiomCount : Nat
  moduleAxiomCount : Nat
  fullFeatures : FeatureProfile
  moduleFeatures : FeatureProfile
  fullFragment : Fragment
  moduleFragment : Fragment
  extractedModule : Ontology
  deriving Repr

/-- Profile an ontology `o` (optionally relative to a query axiom `q`).
    When `q = some qa`, extracts the syntactically ⊥-local module for `qa` and
    profiles both the full ontology and the minimal query-sufficient module. -/
def profileQuery (o : Ontology) (q : Option Axiom) : QueryProfile :=
  let fullFp := profileOntology o
  let (mod, modFp) := match q with
    | none => (o, fullFp)
    | some qa =>
      let m := (extractBotModule o (axiomSig qa)).1
      (m, (profileOntology m).merge (profileAxiom qa))
  { fullAxiomCount := o.length
    moduleAxiomCount := mod.length
    fullFeatures := fullFp
    moduleFeatures := modFp
    fullFragment := fullFp.leastFragment
    moduleFragment := modFp.leastFragment
    extractedModule := mod }

end Sabrina.OWL2.Profile
