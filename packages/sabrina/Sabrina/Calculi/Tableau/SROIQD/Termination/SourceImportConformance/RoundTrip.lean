import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.Parser

namespace Sabrina.OWL2.SROIQD.Termination.SourceImport

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.WellFormed
open Sabrina.OWL2.SROIQD.Termination.WiderData
open Sabrina.OWL2.SROIQD.Termination.XMLLiteral

/-! ### 4. Canonical Functional-Style Rendering & Exact Text-Level Round-Trip -/

private def natDigitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

private theorem digitVal_natDigitChar {d : Nat} (hd : d < 10) :
    digitVal? (natDigitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem isIdentChar_natDigitChar (d : Nat) :
    isIdentChar (natDigitChar d) = true := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | _ + 9 => simp only [natDigitChar]; decide

def natToChars (n : Nat) : List Char :=
  if n < 10 then [natDigitChar n]
  else natToChars (n / 10) ++ [natDigitChar (n % 10)]
termination_by n

private theorem natToChars_ne_nil (n : Nat) : natToChars n ≠ [] := by
  unfold natToChars; split <;> simp

private theorem natToChars_all_ident (n : Nat) :
    ∀ c ∈ natToChars n, isIdentChar c = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToChars
    split
    · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact isIdentChar_natDigitChar n
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) c h1
      · simp only [List.mem_singleton] at h2; subst h2; exact isIdentChar_natDigitChar (n % 10)

private theorem natToChars_head_digit (n : Nat) :
    ∃ c rest, natToChars n = c :: rest ∧ '0' ≤ c ∧ c ≤ '9' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToChars
    split
    · refine ⟨natDigitChar n, [], rfl, ?_⟩
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
      | _ + 10 => omega
    · obtain ⟨c, rest, hEq, hlo, hhi⟩ := ih (n / 10) (Nat.div_lt_self (by omega) (by decide))
      exact ⟨c, rest ++ [natDigitChar (n % 10)], by rw [hEq, List.cons_append], hlo, hhi⟩

private theorem parseNatLoop_append (acc : Nat) (cs : List Char) (c : Char) :
    parseNatLoop acc (cs ++ [c]) =
      (parseNatLoop acc cs).bind fun m => (digitVal? c).map fun d => m * 10 + d := by
  induction cs generalizing acc with
  | nil =>
    simp only [List.nil_append, parseNatLoop, Option.bind_some]
    cases digitVal? c <;> rfl
  | cons a rest ih =>
    simp only [List.cons_append, parseNatLoop]
    cases digitVal? a with
    | none => rfl
    | some d => exact ih (acc * 10 + d)

theorem parseNatStr_natToChars (n : Nat) :
    parseNatStr (String.ofList (natToChars n)) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToChars
    split
    · rename_i hlt
      simp only [parseNatStr, String.toList_ofList, digitVal_natDigitChar hlt, parseNatLoop]
    · rename_i hge
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have ih' := ih (n / 10) hlt
      cases hcs : natToChars (n / 10) with
      | nil => exact absurd hcs (natToChars_ne_nil _)
      | cons a rest =>
        simp only [parseNatStr, String.toList_ofList, hcs] at ih'
        simp only [parseNatStr, String.toList_ofList, List.cons_append]
        cases hd : digitVal? a with
        | none => simp [hd] at ih'
        | some d =>
          simp [hd] at ih'
          simp only
          rw [parseNatLoop_append, ih']
          simp only [Option.bind_some, digitVal_natDigitChar (Nat.mod_lt n (by decide)),
            Option.map_some, Option.some.injEq]
          omega

def printSrcToken : SrcToken → String
  | .lparen => "("
  | .rparen => ")"
  | .eq => "="
  | .caret2 => "^^"
  | .atSign => "@"
  | .iri s => "<" ++ s ++ ">"
  | .str s => "\"" ++ s ++ "\""
  | .ident s => s

def printSrcTokens (ts : List SrcToken) : String :=
  ts.foldr (fun t acc => printSrcToken t ++ " " ++ acc) ""

def CleanIRI (s : IRI) : Prop := ∀ c ∈ s.toList, c ≠ '>'
def CleanLexical (s : String) : Prop := ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\'
def CleanLocalId (s : String) : Prop := ∀ c ∈ s.toList, isIdentChar c = true

def CleanIdent (s : String) : Prop :=
  ∃ c rest, s.toList = c :: rest ∧
    !c.isWhitespace ∧ c ≠ '#' ∧ c ≠ '(' ∧ c ≠ ')' ∧ c ≠ '=' ∧ c ≠ '@' ∧
    c ≠ '^' ∧ c ≠ '<' ∧ c ≠ '"' ∧ isIdentChar c = true ∧
    ∀ ch ∈ rest, isIdentChar ch = true

def CleanToken : SrcToken → Prop
  | .lparen | .rparen | .eq | .caret2 | .atSign => True
  | .iri s => CleanIRI s
  | .str s => CleanLexical s
  | .ident s => CleanIdent s

private theorem readUntilGT_append (xs rest acc : List Char) (hclean : ∀ c ∈ xs, c ≠ '>') :
    readUntilGT (xs ++ '>' :: rest) acc = some (String.ofList (acc.reverse ++ xs), rest) := by
  induction xs generalizing acc with
  | nil => simp [readUntilGT]
  | cons c tail ih =>
    have hne : c ≠ '>' := hclean c (List.mem_cons_self ..)
    have htail : ∀ ch ∈ tail, ch ≠ '>' := fun ch hch => hclean ch (List.mem_cons_of_mem _ hch)
    simp only [List.cons_append, readUntilGT, hne, ite_false]
    rw [ih (c :: acc) htail]
    simp [List.reverse_cons, List.append_assoc]

private theorem readStrLit_append (xs rest acc : List Char)
    (hclean : ∀ c ∈ xs, c ≠ '"' ∧ c ≠ '\\') :
    readStrLit (xs ++ '"' :: rest) acc = some (String.ofList (acc.reverse ++ xs), rest) := by
  induction xs generalizing acc with
  | nil => simp +decide [readStrLit]
  | cons c tail ih =>
    have hc := hclean c (List.mem_cons_self ..)
    have htail : ∀ ch ∈ tail, ch ≠ '"' ∧ ch ≠ '\\' := fun ch hch => hclean ch (List.mem_cons_of_mem _ hch)
    simp only [List.cons_append]
    rw [readStrLit, ite_eq_right hc.1, ite_eq_right hc.2]
    rw [ih (c :: acc) htail]
    simp [List.reverse_cons, List.append_assoc]

private theorem readIdent_append_space (xs rest acc : List Char)
    (hclean : ∀ c ∈ xs, isIdentChar c = true) :
    readIdent (xs ++ ' ' :: rest) acc = (String.ofList (acc.reverse ++ xs), ' ' :: rest) := by
  induction xs generalizing acc with
  | nil =>
    have hsp : isIdentChar ' ' = false := by decide
    simp [readIdent, hsp]
  | cons c tail ih =>
    have hc : isIdentChar c = true := hclean c (List.mem_cons_self ..)
    have htail : ∀ ch ∈ tail, isIdentChar ch = true := fun ch hch => hclean ch (List.mem_cons_of_mem _ hch)
    simp only [List.cons_append]
    unfold readIdent
    rw [ite_eq_left hc, ih (c :: acc) htail]
    simp [List.reverse_cons, List.append_assoc]

private theorem tokenizeChars_cons_space (rest : List Char) :
    tokenizeChars (' ' :: rest) = tokenizeChars rest := by
  conv => lhs; rw [tokenizeChars]
  simp +decide

private theorem tokenizeChars_printToken (t : SrcToken) (rest : List Char) (ht : CleanToken t) :
    tokenizeChars ((printSrcToken t ++ " ").toList ++ rest) =
      (tokenizeChars rest).map (t :: ·) := by
  cases t with
  | lparen =>
    have h : (printSrcToken .lparen ++ " ").toList ++ rest = '(' :: ' ' :: rest := rfl
    rw [h, tokenizeChars]; simp +decide [tokenizeChars_cons_space]
  | rparen =>
    have h : (printSrcToken .rparen ++ " ").toList ++ rest = ')' :: ' ' :: rest := rfl
    rw [h, tokenizeChars]; simp +decide [tokenizeChars_cons_space]
  | eq =>
    have h : (printSrcToken .eq ++ " ").toList ++ rest = '=' :: ' ' :: rest := rfl
    rw [h, tokenizeChars]; simp +decide [tokenizeChars_cons_space]
  | caret2 =>
    have h : (printSrcToken .caret2 ++ " ").toList ++ rest = '^' :: '^' :: ' ' :: rest := rfl
    rw [h, tokenizeChars]; simp +decide [tokenizeChars_cons_space]
  | atSign =>
    have h : (printSrcToken .atSign ++ " ").toList ++ rest = '@' :: ' ' :: rest := rfl
    rw [h, tokenizeChars]; simp +decide [tokenizeChars_cons_space]
  | iri s =>
    have hlist : (printSrcToken (.iri s) ++ " ").toList ++ rest =
        '<' :: (s.toList ++ '>' :: ' ' :: rest) := by
      simp [printSrcToken, String.toList_append, List.append_assoc]
    rw [hlist, tokenizeChars]
    have hgt := readUntilGT_append s.toList (' ' :: rest) [] ht
    simp only [List.reverse_nil, List.nil_append, String.ofList_toList] at hgt
    simp +decide
    split <;> simp_all [tokenizeChars_cons_space]
  | str s =>
    have hlist : (printSrcToken (.str s) ++ " ").toList ++ rest =
        '"' :: (s.toList ++ '"' :: ' ' :: rest) := by
      simp [printSrcToken, String.toList_append, List.append_assoc]
    rw [hlist, tokenizeChars]
    have hstr := readStrLit_append s.toList (' ' :: rest) [] ht
    simp only [List.reverse_nil, List.nil_append, String.ofList_toList] at hstr
    simp +decide
    split <;> simp_all [tokenizeChars_cons_space]
  | ident s =>
    rcases ht with ⟨c, tail, hcs, hws, h1, h2, h3, h4, h5, h6, h7, h8, hid, htail⟩
    have hws' : c.isWhitespace = false := by
      cases h : c.isWhitespace <;> simp_all
    have hlist : (printSrcToken (.ident s) ++ " ").toList ++ rest =
        c :: (tail ++ ' ' :: rest) := by
      simp [printSrcToken, String.toList_append, hcs, List.append_assoc]
    rw [hlist, tokenizeChars]
    have hrid := readIdent_append_space tail rest [c] htail
    have hstrEq : String.ofList (c :: tail) = s := by rw [← hcs, String.ofList_toList]
    simp only [hws', Bool.false_eq_true, ↓reduceIte, beq_iff_eq, h1, h2, h3, h4, h5, h6, h7, h8, hid]
    rw [hrid]
    simp only [List.reverse_singleton, List.singleton_append, hstrEq, tokenizeChars_cons_space]

theorem tokenizeTotal_printSrcTokens (ts : List SrcToken) (hclean : ∀ t ∈ ts, CleanToken t) :
    tokenizeTotal (printSrcTokens ts) = some ts := by
  unfold tokenizeTotal
  induction ts with
  | nil => simp [printSrcTokens, tokenizeChars]
  | cons t rest ih =>
    have ht : CleanToken t := hclean t (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, CleanToken u := fun u hu => hclean u (List.mem_cons_of_mem _ hu)
    have hlist : (printSrcTokens (t :: rest)).toList =
        (printSrcToken t ++ " ").toList ++ (printSrcTokens rest).toList := by
      simp [printSrcTokens, String.toList_append, List.append_assoc]
    rw [hlist, tokenizeChars_printToken t _ ht, ih hrest]
    rfl

/-! #### Token-level canonical encoder for the full OWL 2 DL AST -/

def renderIndividualTokens : Individual → List SrcToken
  | .named iri => [.iri iri]
  | .anonymous _ lid => [.ident ("_:" ++ lid)]

def renderObjectPropertyTokens : ObjectProperty → List SrcToken
  | .named iri => [.iri iri]
  | .inverse iri => [.ident "ObjectInverseOf", .lparen, .iri iri, .rparen]

def renderLiteralTokens (l : Literal) : List SrcToken :=
  [.str l.lexical, .caret2, .iri l.datatype]

def renderFacetTokens (f : Facet) : List SrcToken :=
  .iri f.name :: renderLiteralTokens f.bound

def renderDataRangeTokens : DataRange → List SrcToken
  | .datatype dt => [.iri dt]
  | .complement d => [.ident "DataComplementOf", .lparen] ++ renderDataRangeTokens d ++ [.rparen]
  | .intersection a b =>
    [.ident "DataIntersectionOf", .lparen] ++ renderDataRangeTokens a ++ renderDataRangeTokens b ++ [.rparen]
  | .union a b =>
    [.ident "DataUnionOf", .lparen] ++ renderDataRangeTokens a ++ renderDataRangeTokens b ++ [.rparen]
  | .oneOf ls =>
    [.ident "DataOneOf", .lparen] ++ ls.flatMap renderLiteralTokens ++ [.rparen]
  | .restriction dt fs =>
    [.ident "DatatypeRestriction", .lparen, .iri dt] ++ fs.flatMap renderFacetTokens ++ [.rparen]

def renderClassExprTokens : ClassExpr → List SrcToken
  | .named c => [.iri c]
  | .complement c => [.ident "ObjectComplementOf", .lparen] ++ renderClassExprTokens c ++ [.rparen]
  | .intersection a b =>
    [.ident "ObjectIntersectionOf", .lparen] ++ renderClassExprTokens a ++ renderClassExprTokens b ++ [.rparen]
  | .union a b =>
    [.ident "ObjectUnionOf", .lparen] ++ renderClassExprTokens a ++ renderClassExprTokens b ++ [.rparen]
  | .oneOf inds =>
    [.ident "ObjectOneOf", .lparen] ++ inds.flatMap renderIndividualTokens ++ [.rparen]
  | .objectSome r c =>
    [.ident "ObjectSomeValuesFrom", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectAll r c =>
    [.ident "ObjectAllValuesFrom", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectValue r a =>
    [.ident "ObjectHasValue", .lparen] ++ renderObjectPropertyTokens r ++ renderIndividualTokens a ++ [.rparen]
  | .objectSelf r =>
    [.ident "ObjectHasSelf", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .objectMin n r c =>
    [.ident "ObjectMinCardinality", .lparen, .ident (String.ofList (natToChars n))] ++
      renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectMax n r c =>
    [.ident "ObjectMaxCardinality", .lparen, .ident (String.ofList (natToChars n))] ++
      renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectExact n r c =>
    [.ident "ObjectExactCardinality", .lparen, .ident (String.ofList (natToChars n))] ++
      renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .dataSome dp d =>
    [.ident "DataSomeValuesFrom", .lparen, .iri dp] ++ renderDataRangeTokens d ++ [.rparen]
  | .dataAll dp d =>
    [.ident "DataAllValuesFrom", .lparen, .iri dp] ++ renderDataRangeTokens d ++ [.rparen]
  | .dataValue dp l =>
    [.ident "DataHasValue", .lparen, .iri dp] ++ renderLiteralTokens l ++ [.rparen]
  | .dataMin n dp d =>
    [.ident "DataMinCardinality", .lparen, .ident (String.ofList (natToChars n)), .iri dp] ++
      renderDataRangeTokens d ++ [.rparen]
  | .dataMax n dp d =>
    [.ident "DataMaxCardinality", .lparen, .ident (String.ofList (natToChars n)), .iri dp] ++
      renderDataRangeTokens d ++ [.rparen]
  | .dataExact n dp d =>
    [.ident "DataExactCardinality", .lparen, .ident (String.ofList (natToChars n)), .iri dp] ++
      renderDataRangeTokens d ++ [.rparen]

def renderAxiomTokens : Axiom → List SrcToken
  | .subClassOf a b =>
    [.ident "SubClassOf", .lparen] ++ renderClassExprTokens a ++ renderClassExprTokens b ++ [.rparen]
  | .equivalentClasses cs =>
    [.ident "EquivalentClasses", .lparen] ++ cs.flatMap renderClassExprTokens ++ [.rparen]
  | .disjointClasses cs =>
    [.ident "DisjointClasses", .lparen] ++ cs.flatMap renderClassExprTokens ++ [.rparen]
  | .disjointUnion h cs =>
    [.ident "DisjointUnion", .lparen, .iri h] ++ cs.flatMap renderClassExprTokens ++ [.rparen]
  | .subObjectProperty r s =>
    [.ident "SubObjectPropertyOf", .lparen] ++ renderObjectPropertyTokens r ++ renderObjectPropertyTokens s ++ [.rparen]
  | .subObjectPropertyChain rs s =>
    [.ident "SubObjectPropertyOf", .lparen, .ident "ObjectPropertyChain", .lparen] ++
      rs.flatMap renderObjectPropertyTokens ++ [.rparen] ++ renderObjectPropertyTokens s ++ [.rparen]
  | .equivalentObjectProperties rs =>
    [.ident "EquivalentObjectProperties", .lparen] ++ rs.flatMap renderObjectPropertyTokens ++ [.rparen]
  | .disjointObjectProperties rs =>
    [.ident "DisjointObjectProperties", .lparen] ++ rs.flatMap renderObjectPropertyTokens ++ [.rparen]
  | .inverseObjectProperties r s =>
    [.ident "InverseObjectProperties", .lparen] ++ renderObjectPropertyTokens r ++ renderObjectPropertyTokens s ++ [.rparen]
  | .objectPropertyDomain r c =>
    [.ident "ObjectPropertyDomain", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .objectPropertyRange r c =>
    [.ident "ObjectPropertyRange", .lparen] ++ renderObjectPropertyTokens r ++ renderClassExprTokens c ++ [.rparen]
  | .functionalObjectProperty r =>
    [.ident "FunctionalObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .inverseFunctionalObjectProperty r =>
    [.ident "InverseFunctionalObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .reflexiveObjectProperty r =>
    [.ident "ReflexiveObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .irreflexiveObjectProperty r =>
    [.ident "IrreflexiveObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .symmetricObjectProperty r =>
    [.ident "SymmetricObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .asymmetricObjectProperty r =>
    [.ident "AsymmetricObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .transitiveObjectProperty r =>
    [.ident "TransitiveObjectProperty", .lparen] ++ renderObjectPropertyTokens r ++ [.rparen]
  | .subDataProperty r s =>
    [.ident "SubDataPropertyOf", .lparen, .iri r, .iri s, .rparen]
  | .equivalentDataProperties ds =>
    [.ident "EquivalentDataProperties", .lparen] ++ ds.map .iri ++ [.rparen]
  | .disjointDataProperties ds =>
    [.ident "DisjointDataProperties", .lparen] ++ ds.map .iri ++ [.rparen]
  | .dataPropertyDomain dp c =>
    [.ident "DataPropertyDomain", .lparen, .iri dp] ++ renderClassExprTokens c ++ [.rparen]
  | .dataPropertyRange dp d =>
    [.ident "DataPropertyRange", .lparen, .iri dp] ++ renderDataRangeTokens d ++ [.rparen]
  | .functionalDataProperty dp =>
    [.ident "FunctionalDataProperty", .lparen, .iri dp, .rparen]
  | .datatypeDefinition dt d =>
    [.ident "DatatypeDefinition", .lparen, .iri dt] ++ renderDataRangeTokens d ++ [.rparen]
  | .hasKey c os ds =>
    [.ident "HasKey", .lparen] ++ renderClassExprTokens c ++ [.lparen] ++
      os.flatMap renderObjectPropertyTokens ++ [.rparen, .lparen] ++ ds.map .iri ++ [.rparen, .rparen]
  | .sameIndividuals inds =>
    [.ident "SameIndividual", .lparen] ++ inds.flatMap renderIndividualTokens ++ [.rparen]
  | .differentIndividuals inds =>
    [.ident "DifferentIndividuals", .lparen] ++ inds.flatMap renderIndividualTokens ++ [.rparen]
  | .classAssertion c a =>
    [.ident "ClassAssertion", .lparen] ++ renderClassExprTokens c ++ renderIndividualTokens a ++ [.rparen]
  | .objectAssertion r a b =>
    [.ident "ObjectPropertyAssertion", .lparen] ++ renderObjectPropertyTokens r ++
      renderIndividualTokens a ++ renderIndividualTokens b ++ [.rparen]
  | .negativeObjectAssertion r a b =>
    [.ident "NegativeObjectPropertyAssertion", .lparen] ++ renderObjectPropertyTokens r ++
      renderIndividualTokens a ++ renderIndividualTokens b ++ [.rparen]
  | .dataAssertion dp a l =>
    [.ident "DataPropertyAssertion", .lparen, .iri dp] ++
      renderIndividualTokens a ++ renderLiteralTokens l ++ [.rparen]
  | .negativeDataAssertion dp a l =>
    [.ident "NegativeDataPropertyAssertion", .lparen, .iri dp] ++
      renderIndividualTokens a ++ renderLiteralTokens l ++ [.rparen]

def renderOntologyTokens (ont : Ontology) (ontIRI : Option IRI := none)
    (verIRI : Option IRI := none) (imports : List IRI := []) : List SrcToken :=
  let header : List SrcToken :=
    match ontIRI, verIRI with
    | some o, some v => [.iri o, .iri v]
    | some o, none => [.iri o]
    | none, _ => []
  let impToks : List SrcToken := imports.flatMap fun imp => [.ident "Import", .lparen, .iri imp, .rparen]
  [.ident "Ontology", .lparen] ++ header ++ impToks ++ ont.flatMap renderAxiomTokens ++ [.rparen]

/-- Canonical W3C OWL 2 Functional-Style Syntax serializer with a kernel-checked
exact round-trip theorem (`parseSourceDocument_renderCanonicalOFN`). -/
def renderCanonicalOFN (ont : Ontology) (ontIRI : Option IRI := none)
    (verIRI : Option IRI := none) (imports : List IRI := []) : String :=
  printSrcTokens (renderOntologyTokens ont ontIRI verIRI imports)

/-! #### Token-level round-trip lemmas -/

private theorem renderDataRangeTokens_pos (d : DataRange) : 0 < (renderDataRangeTokens d).length := by
  cases d <;> simp [renderDataRangeTokens]

private theorem renderDataRangeTokens_head_ne_rparen (d : DataRange) (rest : List SrcToken) :
    ∀ tail, renderDataRangeTokens d ++ rest ≠ .rparen :: tail := by
  cases d <;> intro tail <;> simp [renderDataRangeTokens]

private theorem renderClassExprTokens_pos (c : ClassExpr) : 0 < (renderClassExprTokens c).length := by
  cases c <;> simp [renderClassExprTokens]

private theorem renderClassExprTokens_head_ne_rparen (c : ClassExpr) (rest : List SrcToken) :
    ∀ tail, renderClassExprTokens c ++ rest ≠ .rparen :: tail := by
  cases c <;> intro tail <;> simp [renderClassExprTokens]

private theorem renderAxiomTokens_pos (ax : Axiom) : 0 < (renderAxiomTokens ax).length := by
  cases ax <;> simp [renderAxiomTokens]

private theorem parseIndividualTotal_render (docId : String) (pfx : PrefixMap)
    (a : Individual) (rest : List SrcToken) (hscope : indInScope docId a = true) :
    parseIndividualTotal docId pfx (renderIndividualTokens a ++ rest) = some (a, rest) := by
  cases a with
  | named iri => rfl
  | anonymous d lid =>
    simp only [indInScope, beq_iff_eq] at hscope
    subst hscope
    simp [renderIndividualTokens, parseIndividualTotal, String.toList_append, String.ofList_toList]

private theorem parseObjPropTotal_render (pfx : PrefixMap)
    (r : ObjectProperty) (rest : List SrcToken) :
    parseObjPropTotal pfx (renderObjectPropertyTokens r ++ rest) = some (r, rest) := by
  cases r with
  | named iri => rfl
  | inverse iri => rfl

private theorem parseLiteralTotal_render (pfx : PrefixMap)
    (l : Literal) (rest : List SrcToken) :
    parseLiteralTotal pfx (renderLiteralTokens l ++ rest) = some (l, rest) := by
  cases l; rfl

private theorem parseFacetTotal_render (pfx : PrefixMap)
    (f : Facet) (rest : List SrcToken) :
    parseFacetTotal pfx (renderFacetTokens f ++ rest) = some (f, rest) := by
  cases f with
  | mk name bound =>
    simp [renderFacetTokens, parseFacetTotal, parseIRITotal, parseLiteralTotal_render]

private theorem parseManySimple_render {α : Type}
    (p : List SrcToken → Option (α × List SrcToken))
    (enc : α → List SrcToken) (P : α → Prop)
    (hpos : ∀ x, 0 < (enc x).length)
    (hne : ∀ x rest tail, enc x ++ rest ≠ .rparen :: tail)
    (hstep : ∀ x rest, P x → p (enc x ++ rest) = some (x, rest))
    (xs : List α) (hP : ∀ x ∈ xs, P x) (acc : List α) (rest : List SrcToken) (fuel : Nat)
    (hfuel : (xs.flatMap enc).length + 1 ≤ fuel) :
    parseManySimple p fuel (xs.flatMap enc ++ .rparen :: rest) acc =
      some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => simp [parseManySimple]
  | cons x tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.flatMap_cons, List.length_append] at hfuel
      have hxpos := hpos x
      have hPx : P x := hP x (List.mem_cons_self ..)
      have hPt : ∀ y ∈ tail, P y := fun y hy => hP y (List.mem_cons_of_mem _ hy)
      simp only [List.flatMap_cons, List.append_assoc]
      have hne' := hne x (tail.flatMap enc ++ .rparen :: rest)
      cases htoks : enc x ++ (tail.flatMap enc ++ .rparen :: rest) with
      | nil =>
        have : 0 = (enc x ++ (tail.flatMap enc ++ .rparen :: rest)).length := by rw [htoks]; rfl
        simp only [List.length_append] at this; omega
      | cons t r =>
        cases t with
        | rparen => exact absurd htoks (hne' r)
        | _ =>
          have hstep' := hstep x (tail.flatMap enc ++ .rparen :: rest) hPx
          rw [htoks] at hstep'
          simp only [parseManySimple, hstep', Option.bind_some]
          have hrem := ih hPt (x :: acc) f (by omega)
          simpa [List.reverse_cons, List.append_assoc] using hrem

private theorem parseDataRangeTotal_render (pfx : PrefixMap) (d : DataRange) :
    ∀ (rest : List SrcToken) (fuel : Nat),
      (renderDataRangeTokens d).length ≤ fuel →
      parseDataRangeTotal pfx fuel (renderDataRangeTokens d ++ rest) = some (d, rest) := by
  induction d with
  | datatype dt =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [renderDataRangeTokens] at hfuel
    | succ f => rfl
  | complement d ih =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [renderDataRangeTokens] at hfuel
    | succ f =>
      simp only [renderDataRangeTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderDataRangeTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseDataRangeTotal]
      rw [ih (.rparen :: rest) f (by omega)]
  | intersection a b iha ihb =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [renderDataRangeTokens] at hfuel
    | succ f =>
      simp only [renderDataRangeTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      have haPos := renderDataRangeTokens_pos a
      have hbPos := renderDataRangeTokens_pos b
      cases f with
      | zero => omega
      | succ f1 =>
        cases f1 with
        | zero => omega
        | succ f2 =>
          simp only [renderDataRangeTokens, List.cons_append, List.nil_append, List.append_assoc,
            parseDataRangeTotal]
          have hneA := renderDataRangeTokens_head_ne_rparen a (renderDataRangeTokens b ++ .rparen :: rest)
          have hneB := renderDataRangeTokens_head_ne_rparen b (.rparen :: rest)
          have hA := iha (renderDataRangeTokens b ++ .rparen :: rest) (f2 + 1) (by omega)
          have hB := ihb (.rparen :: rest) f2 (by omega)
          have hL1 : parseDataRangeList pfx (f2 + 2)
              (renderDataRangeTokens a ++ (renderDataRangeTokens b ++ .rparen :: rest)) [] =
              some ([a, b], rest) := by
            cases htA : renderDataRangeTokens a ++ (renderDataRangeTokens b ++ .rparen :: rest) with
            | nil =>
              have := congrArg List.length htA; simp only [List.length_append, List.length_nil] at this; omega
            | cons tA rA =>
              cases tA with
              | rparen => exact absurd htA (hneA rA)
              | _ =>
                rw [htA] at hA
                simp only [parseDataRangeList, hA, Option.bind_some]
                cases htB : renderDataRangeTokens b ++ .rparen :: rest with
                | nil =>
                  have := congrArg List.length htB; simp only [List.length_append, List.length_nil] at this; omega
                | cons tB rB =>
                  cases tB with
                  | rparen => exact absurd htB (hneB rB)
                  | _ =>
                    rw [htB] at hB
                    simp only [hB, Option.bind_some]
                    cases f2 with
                    | zero => omega
                    | succ f3 => simp [parseDataRangeList]
          rw [hL1]; rfl
  | union a b iha ihb =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [renderDataRangeTokens] at hfuel
    | succ f =>
      simp only [renderDataRangeTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      have haPos := renderDataRangeTokens_pos a
      have hbPos := renderDataRangeTokens_pos b
      cases f with
      | zero => omega
      | succ f1 =>
        cases f1 with
        | zero => omega
        | succ f2 =>
          simp only [renderDataRangeTokens, List.cons_append, List.nil_append, List.append_assoc,
            parseDataRangeTotal]
          have hneA := renderDataRangeTokens_head_ne_rparen a (renderDataRangeTokens b ++ .rparen :: rest)
          have hneB := renderDataRangeTokens_head_ne_rparen b (.rparen :: rest)
          have hA := iha (renderDataRangeTokens b ++ .rparen :: rest) (f2 + 1) (by omega)
          have hB := ihb (.rparen :: rest) f2 (by omega)
          have hL1 : parseDataRangeList pfx (f2 + 2)
              (renderDataRangeTokens a ++ (renderDataRangeTokens b ++ .rparen :: rest)) [] =
              some ([a, b], rest) := by
            cases htA : renderDataRangeTokens a ++ (renderDataRangeTokens b ++ .rparen :: rest) with
            | nil =>
              have := congrArg List.length htA; simp only [List.length_append, List.length_nil] at this; omega
            | cons tA rA =>
              cases tA with
              | rparen => exact absurd htA (hneA rA)
              | _ =>
                rw [htA] at hA
                simp only [parseDataRangeList, hA, Option.bind_some]
                cases htB : renderDataRangeTokens b ++ .rparen :: rest with
                | nil =>
                  have := congrArg List.length htB; simp only [List.length_append, List.length_nil] at this; omega
                | cons tB rB =>
                  cases tB with
                  | rparen => exact absurd htB (hneB rB)
                  | _ =>
                    rw [htB] at hB
                    simp only [hB, Option.bind_some]
                    cases f2 with
                    | zero => omega
                    | succ f3 => simp [parseDataRangeList]
          rw [hL1]; rfl
  | oneOf ls =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [renderDataRangeTokens] at hfuel
    | succ f =>
      simp only [renderDataRangeTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderDataRangeTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseDataRangeTotal]
      rw [parseManySimple_render (parseLiteralTotal pfx) renderLiteralTokens (fun _ => True)
        (fun l => by simp [renderLiteralTokens])
        (fun l r tail => by simp [renderLiteralTokens])
        (fun l r _ => parseLiteralTotal_render pfx l r)
        ls (fun _ _ => trivial) [] rest f (by omega)]
      rfl
  | restriction dt fs =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [renderDataRangeTokens] at hfuel
    | succ f =>
      simp only [renderDataRangeTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderDataRangeTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseDataRangeTotal, parseIRITotal, Option.bind_some]
      rw [parseManySimple_render (parseFacetTotal pfx) renderFacetTokens (fun _ => True)
        (fun fac => by simp [renderFacetTokens, renderLiteralTokens])
        (fun fac r tail => by simp [renderFacetTokens])
        (fun fac r _ => parseFacetTotal_render pfx fac r)
        fs (fun _ _ => trivial) [] rest f (by omega)]
      rfl

private theorem parseClassExprTotal_render (docId : String) (pfx : PrefixMap) (c : ClassExpr) :
    ∀ (rest : List SrcToken) (fuel : Nat),
      classInScope docId c = true →
      (renderClassExprTokens c).length ≤ fuel →
      parseClassExprTotal docId pfx fuel (renderClassExprTokens c ++ rest) = some (c, rest) := by
  induction c with
  | named iri =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f => rfl
  | complement c ih =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal]
      rw [ih (.rparen :: rest) f hsc (by omega)]
  | intersection a b iha ihb =>
    intro rest fuel hsc hfuel
    obtain ⟨hsa, hsb⟩ := Bool.and_eq_true_iff.mp hsc
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      have haPos := renderClassExprTokens_pos a
      have hbPos := renderClassExprTokens_pos b
      cases f with
      | zero => omega
      | succ f1 =>
        cases f1 with
        | zero => omega
        | succ f2 =>
          simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
            parseClassExprTotal]
          have hneA := renderClassExprTokens_head_ne_rparen a (renderClassExprTokens b ++ .rparen :: rest)
          have hneB := renderClassExprTokens_head_ne_rparen b (.rparen :: rest)
          have hA := iha (renderClassExprTokens b ++ .rparen :: rest) (f2 + 1) hsa (by omega)
          have hB := ihb (.rparen :: rest) f2 hsb (by omega)
          have hL1 : parseClassExprList docId pfx (f2 + 2)
              (renderClassExprTokens a ++ (renderClassExprTokens b ++ .rparen :: rest)) [] =
              some ([a, b], rest) := by
            cases htA : renderClassExprTokens a ++ (renderClassExprTokens b ++ .rparen :: rest) with
            | nil =>
              have := congrArg List.length htA; simp only [List.length_append, List.length_nil] at this; omega
            | cons tA rA =>
              cases tA with
              | rparen => exact absurd htA (hneA rA)
              | _ =>
                rw [htA] at hA
                simp only [parseClassExprList, hA, Option.bind_some]
                cases htB : renderClassExprTokens b ++ .rparen :: rest with
                | nil =>
                  have := congrArg List.length htB; simp only [List.length_append, List.length_nil] at this; omega
                | cons tB rB =>
                  cases tB with
                  | rparen => exact absurd htB (hneB rB)
                  | _ =>
                    rw [htB] at hB
                    simp only [hB, Option.bind_some]
                    cases f2 with
                    | zero => omega
                    | succ f3 => simp [parseClassExprList]
          rw [hL1]; rfl
  | union a b iha ihb =>
    intro rest fuel hsc hfuel
    obtain ⟨hsa, hsb⟩ := Bool.and_eq_true_iff.mp hsc
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      have haPos := renderClassExprTokens_pos a
      have hbPos := renderClassExprTokens_pos b
      cases f with
      | zero => omega
      | succ f1 =>
        cases f1 with
        | zero => omega
        | succ f2 =>
          simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
            parseClassExprTotal]
          have hneA := renderClassExprTokens_head_ne_rparen a (renderClassExprTokens b ++ .rparen :: rest)
          have hneB := renderClassExprTokens_head_ne_rparen b (.rparen :: rest)
          have hA := iha (renderClassExprTokens b ++ .rparen :: rest) (f2 + 1) hsa (by omega)
          have hB := ihb (.rparen :: rest) f2 hsb (by omega)
          have hL1 : parseClassExprList docId pfx (f2 + 2)
              (renderClassExprTokens a ++ (renderClassExprTokens b ++ .rparen :: rest)) [] =
              some ([a, b], rest) := by
            cases htA : renderClassExprTokens a ++ (renderClassExprTokens b ++ .rparen :: rest) with
            | nil =>
              have := congrArg List.length htA; simp only [List.length_append, List.length_nil] at this; omega
            | cons tA rA =>
              cases tA with
              | rparen => exact absurd htA (hneA rA)
              | _ =>
                rw [htA] at hA
                simp only [parseClassExprList, hA, Option.bind_some]
                cases htB : renderClassExprTokens b ++ .rparen :: rest with
                | nil =>
                  have := congrArg List.length htB; simp only [List.length_append, List.length_nil] at this; omega
                | cons tB rB =>
                  cases tB with
                  | rparen => exact absurd htB (hneB rB)
                  | _ =>
                    rw [htB] at hB
                    simp only [hB, Option.bind_some]
                    cases f2 with
                    | zero => omega
                    | succ f3 => simp [parseClassExprList]
          rw [hL1]; rfl
  | oneOf inds =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal]
      rw [parseManySimple_render (parseIndividualTotal docId pfx) renderIndividualTokens
        (fun a => indInScope docId a = true)
        (fun a => by cases a <;> simp [renderIndividualTokens])
        (fun a r tail => by cases a <;> simp [renderIndividualTokens])
        (fun a r ha => parseIndividualTotal_render docId pfx a r ha)
        inds (List.all_eq_true.mp hsc) [] rest f (by omega)]
      rfl
  | objectSome r c ih =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal]
      rw [parseObjPropTotal_render, Option.bind_some, ih (.rparen :: rest) f hsc (by omega)]
  | objectAll r c ih =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal]
      rw [parseObjPropTotal_render, Option.bind_some, ih (.rparen :: rest) f hsc (by omega)]
  | objectValue r a =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal]
      rw [parseObjPropTotal_render, Option.bind_some, parseIndividualTotal_render docId pfx a _ hsc]
  | objectSelf r =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal]
      rw [parseObjPropTotal_render]
  | objectMin n r c ih =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseNatTotal, parseNatStr_natToChars, Option.map_some, Option.bind_some]
      rw [parseObjPropTotal_render, Option.bind_some]
      have hne := renderClassExprTokens_head_ne_rparen c (.rparen :: rest)
      have hC := ih (.rparen :: rest) f hsc (by omega)
      cases ht : renderClassExprTokens c ++ .rparen :: rest with
      | nil =>
        have hlen := congrArg List.length ht; have := renderClassExprTokens_pos c
        simp only [List.length_append, List.length_nil] at hlen; omega
      | cons t r' =>
        cases t with
        | rparen => exact absurd ht (hne r')
        | _ => rw [ht] at hC; simp [hC]
  | objectMax n r c ih =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseNatTotal, parseNatStr_natToChars, Option.map_some, Option.bind_some]
      rw [parseObjPropTotal_render, Option.bind_some]
      have hne := renderClassExprTokens_head_ne_rparen c (.rparen :: rest)
      have hC := ih (.rparen :: rest) f hsc (by omega)
      cases ht : renderClassExprTokens c ++ .rparen :: rest with
      | nil =>
        have hlen := congrArg List.length ht; have := renderClassExprTokens_pos c
        simp only [List.length_append, List.length_nil] at hlen; omega
      | cons t r' =>
        cases t with
        | rparen => exact absurd ht (hne r')
        | _ => rw [ht] at hC; simp [hC]
  | objectExact n r c ih =>
    intro rest fuel hsc hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseNatTotal, parseNatStr_natToChars, Option.map_some, Option.bind_some]
      rw [parseObjPropTotal_render, Option.bind_some]
      have hne := renderClassExprTokens_head_ne_rparen c (.rparen :: rest)
      have hC := ih (.rparen :: rest) f hsc (by omega)
      cases ht : renderClassExprTokens c ++ .rparen :: rest with
      | nil =>
        have hlen := congrArg List.length ht; have := renderClassExprTokens_pos c
        simp only [List.length_append, List.length_nil] at hlen; omega
      | cons t r' =>
        cases t with
        | rparen => exact absurd ht (hne r')
        | _ => rw [ht] at hC; simp [hC]
  | dataSome dp d =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseIRITotal, Option.bind_some]
      rw [parseDataRangeTotal_render pfx d (.rparen :: rest) f (by omega)]
  | dataAll dp d =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseIRITotal, Option.bind_some]
      rw [parseDataRangeTotal_render pfx d (.rparen :: rest) f (by omega)]
  | dataValue dp l =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseIRITotal, Option.bind_some]
      rw [parseLiteralTotal_render pfx l]
  | dataMin n dp d =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseNatTotal, parseNatStr_natToChars, Option.map_some, Option.bind_some,
        parseIRITotal]
      have hne := renderDataRangeTokens_head_ne_rparen d (.rparen :: rest)
      have hD := parseDataRangeTotal_render pfx d (.rparen :: rest) f (by omega)
      cases ht : renderDataRangeTokens d ++ .rparen :: rest with
      | nil =>
        have hlen := congrArg List.length ht; have := renderDataRangeTokens_pos d
        simp only [List.length_append, List.length_nil] at hlen; omega
      | cons t r' =>
        cases t with
        | rparen => exact absurd ht (hne r')
        | _ => rw [ht] at hD; simp [hD]
  | dataMax n dp d =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseNatTotal, parseNatStr_natToChars, Option.map_some, Option.bind_some,
        parseIRITotal]
      have hne := renderDataRangeTokens_head_ne_rparen d (.rparen :: rest)
      have hD := parseDataRangeTotal_render pfx d (.rparen :: rest) f (by omega)
      cases ht : renderDataRangeTokens d ++ .rparen :: rest with
      | nil =>
        have hlen := congrArg List.length ht; have := renderDataRangeTokens_pos d
        simp only [List.length_append, List.length_nil] at hlen; omega
      | cons t r' =>
        cases t with
        | rparen => exact absurd ht (hne r')
        | _ => rw [ht] at hD; simp [hD]
  | dataExact n dp d =>
    intro rest fuel _ hfuel
    cases fuel with
    | zero => simp [renderClassExprTokens] at hfuel
    | succ f =>
      simp only [renderClassExprTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [renderClassExprTokens, List.cons_append, List.nil_append, List.append_assoc,
        parseClassExprTotal, parseNatTotal, parseNatStr_natToChars, Option.map_some, Option.bind_some,
        parseIRITotal]
      have hne := renderDataRangeTokens_head_ne_rparen d (.rparen :: rest)
      have hD := parseDataRangeTotal_render pfx d (.rparen :: rest) f (by omega)
      cases ht : renderDataRangeTokens d ++ .rparen :: rest with
      | nil =>
        have hlen := congrArg List.length ht; have := renderDataRangeTokens_pos d
        simp only [List.length_append, List.length_nil] at hlen; omega
      | cons t r' =>
        cases t with
        | rparen => exact absurd ht (hne r')
        | _ => rw [ht] at hD; simp [hD]

private theorem parseClassExprList_render (docId : String) (pfx : PrefixMap)
    (cs : List ClassExpr) (hsc : cs.all (classInScope docId) = true)
    (acc : List ClassExpr) (rest : List SrcToken) (fuel : Nat)
    (hfuel : (cs.flatMap renderClassExprTokens).length + 1 ≤ fuel) :
    parseClassExprList docId pfx fuel (cs.flatMap renderClassExprTokens ++ .rparen :: rest) acc =
      some (acc.reverse ++ cs, rest) := by
  induction cs generalizing acc fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => simp [parseClassExprList]
  | cons c tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.all_cons, Bool.and_eq_true] at hsc
      simp only [List.flatMap_cons, List.length_append] at hfuel
      have hcPos := renderClassExprTokens_pos c
      simp only [List.flatMap_cons, List.append_assoc]
      have hne := renderClassExprTokens_head_ne_rparen c (tail.flatMap renderClassExprTokens ++ .rparen :: rest)
      have hC := parseClassExprTotal_render docId pfx c
        (tail.flatMap renderClassExprTokens ++ .rparen :: rest) f hsc.1 (by omega)
      cases ht : renderClassExprTokens c ++ (tail.flatMap renderClassExprTokens ++ .rparen :: rest) with
      | nil =>
        have := congrArg List.length ht; simp only [List.length_append, List.length_nil] at this; omega
      | cons t r =>
        cases t with
        | rparen => exact absurd ht (hne r)
        | _ =>
          rw [ht] at hC
          simp only [parseClassExprList, hC, Option.bind_some]
          simpa [List.reverse_cons, List.append_assoc] using ih hsc.2 (c :: acc) f (by omega)

private theorem skipAnnotationsTotal_ne_annot (fuel : Nat) (toks : List SrcToken)
    (h : ∀ rest, toks ≠ .ident "Annotation" :: rest) :
    skipAnnotationsTotal fuel toks = some toks := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [skipAnnotationsTotal]
    split
    · cases toks with
      | nil => contradiction
      | cons t rest =>
        rename_i heq
        have ht : t = .ident "Annotation" := Option.some.inj heq
        subst t
        exact False.elim (h rest rfl)
    · rfl

private theorem renderClassExprTokens_ne_annot (c : ClassExpr) (rest : List SrcToken) :
    ∀ tail, renderClassExprTokens c ++ rest ≠ .ident "Annotation" :: tail := by
  cases c <;> intro tail <;> simp [renderClassExprTokens]

private theorem renderObjPropTokens_ne_annot (r : ObjectProperty) (rest : List SrcToken) :
    ∀ tail, renderObjectPropertyTokens r ++ rest ≠ .ident "Annotation" :: tail := by
  cases r <;> intro tail <;> simp [renderObjectPropertyTokens]

private theorem flatMap_ne_annot {α : Type} {enc : α → List SrcToken}
    (hne : ∀ x rest tail, enc x ++ rest ≠ .ident "Annotation" :: tail)
    (xs : List α) (rest : List SrcToken) :
    ∀ tail, xs.flatMap enc ++ .rparen :: rest ≠ .ident "Annotation" :: tail := by
  cases xs with
  | nil => intro tail; simp
  | cons x xs' =>
    intro tail
    simpa [List.flatMap_cons, List.append_assoc] using hne x (xs'.flatMap enc ++ .rparen :: rest) tail

private theorem map_iri_ne_annot (ds : List IRI) (rest : List SrcToken) :
    ∀ tail, ds.map .iri ++ .rparen :: rest ≠ .ident "Annotation" :: tail := by
  cases ds <;> intro tail <;> simp

private theorem map_iri_eq_flatMap (ds : List IRI) :
    ds.map SrcToken.iri = ds.flatMap (fun i => [SrcToken.iri i]) := by
  induction ds <;> simp [*]

private theorem parseAxiomTotal_render (docId : String) (pfx : PrefixMap) (ax : Axiom)
    (rest : List SrcToken) (fuel : Nat)
    (hsc : axiomInScope docId ax = true)
    (hfuel : (renderAxiomTokens ax).length ≤ fuel) :
    parseAxiomTotal docId pfx fuel (renderAxiomTokens ax ++ rest) = some (some ax, rest) := by
  cases ax with
  | subClassOf a b =>
    obtain ⟨hsa, hsb⟩ := Bool.and_eq_true_iff.mp hsc
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderClassExprTokens_ne_annot a _), Option.bind_some]
    rw [parseClassExprTotal_render docId pfx a _ fuel hsa (by omega), Option.bind_some]
    rw [parseClassExprTotal_render docId pfx b _ fuel hsb (by omega)]
  | equivalentClasses cs =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (flatMap_ne_annot renderClassExprTokens_ne_annot cs rest),
      Option.bind_some]
    rw [parseClassExprList_render docId pfx cs hsc [] rest fuel (by omega)]; rfl
  | disjointClasses cs =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (flatMap_ne_annot renderClassExprTokens_ne_annot cs rest),
      Option.bind_some]
    rw [parseClassExprList_render docId pfx cs hsc [] rest fuel (by omega)]; rfl
  | disjointUnion h cs =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    simp only [parseIRITotal, Option.bind_some]
    rw [parseClassExprList_render docId pfx cs hsc [] rest fuel (by omega)]; rfl
  | subObjectProperty r s =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some]
    cases r <;> cases s <;> rfl
  | subObjectPropertyChain rs s =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    change ((parseManySimple (parseObjPropTotal pfx) fuel
        (rs.flatMap renderObjectPropertyTokens ++ .rparen :: (renderObjectPropertyTokens s ++ .rparen :: rest))
        []).bind fun x =>
          match parseObjPropTotal pfx x.2 with
          | some (sup, .rparen :: rem) => some (some (Axiom.subObjectPropertyChain x.1 sup), rem)
          | _ => none) = _
    rw [parseManySimple_render (parseObjPropTotal pfx) renderObjectPropertyTokens (fun _ => True)
      (fun r => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem tail => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem _ => parseObjPropTotal_render pfx r rem)
      rs (fun _ _ => trivial) [] (renderObjectPropertyTokens s ++ .rparen :: rest) fuel (by omega)]
    simp only [List.reverse_nil, List.nil_append, Option.bind_some]
    rw [parseObjPropTotal_render]
  | equivalentObjectProperties rs =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (flatMap_ne_annot renderObjPropTokens_ne_annot rs rest),
      Option.bind_some]
    rw [parseManySimple_render (parseObjPropTotal pfx) renderObjectPropertyTokens (fun _ => True)
      (fun r => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem tail => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem _ => parseObjPropTotal_render pfx r rem)
      rs (fun _ _ => trivial) [] rest fuel (by omega)]; rfl
  | disjointObjectProperties rs =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (flatMap_ne_annot renderObjPropTokens_ne_annot rs rest),
      Option.bind_some]
    rw [parseManySimple_render (parseObjPropTotal pfx) renderObjectPropertyTokens (fun _ => True)
      (fun r => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem tail => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem _ => parseObjPropTotal_render pfx r rem)
      rs (fun _ _ => trivial) [] rest fuel (by omega)]; rfl
  | inverseObjectProperties r s =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some]
    rw [parseObjPropTotal_render, Option.bind_some, parseObjPropTotal_render]
  | objectPropertyDomain r c =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some]
    rw [parseObjPropTotal_render, Option.bind_some, parseClassExprTotal_render docId pfx c _ fuel hsc (by omega)]
  | objectPropertyRange r c =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some]
    rw [parseObjPropTotal_render, Option.bind_some, parseClassExprTotal_render docId pfx c _ fuel hsc (by omega)]
  | functionalObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | inverseFunctionalObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | reflexiveObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | irreflexiveObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | symmetricObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | asymmetricObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | transitiveObjectProperty r =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some,
      parseObjPropTotal_render]
  | subDataProperty r s =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, parseAxiomTotal]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp)]; rfl
  | equivalentDataProperties ds =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil, List.length_map] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (map_iri_ne_annot ds rest), Option.bind_some]
    have hmap := map_iri_eq_flatMap ds
    rw [hmap]
    rw [parseManySimple_render (parseIRITotal pfx) (fun i => [SrcToken.iri i]) (fun _ => True)
      (fun _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)
      ds (fun _ _ => trivial) [] rest fuel (by rw [← hmap, List.length_map]; omega)]; rfl
  | disjointDataProperties ds =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil, List.length_map] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (map_iri_ne_annot ds rest), Option.bind_some]
    have hmap := map_iri_eq_flatMap ds
    rw [hmap]
    rw [parseManySimple_render (parseIRITotal pfx) (fun i => [SrcToken.iri i]) (fun _ => True)
      (fun _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)
      ds (fun _ _ => trivial) [] rest fuel (by rw [← hmap, List.length_map]; omega)]; rfl
  | dataPropertyDomain dp c =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    simp only [parseIRITotal, Option.bind_some]
    rw [parseClassExprTotal_render docId pfx c _ fuel hsc (by omega)]
  | dataPropertyRange dp d =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    simp only [parseIRITotal, Option.bind_some]
    rw [parseDataRangeTotal_render pfx d _ fuel (by omega)]
  | functionalDataProperty dp =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, parseAxiomTotal]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp)]; rfl
  | datatypeDefinition dt d =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    simp only [parseIRITotal, Option.bind_some]
    rw [parseDataRangeTotal_render pfx d _ fuel (by omega)]
  | hasKey c os ds =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil, List.length_map] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderClassExprTokens_ne_annot c _), Option.bind_some]
    rw [parseClassExprTotal_render docId pfx c _ fuel hsc (by omega), Option.bind_some]
    dsimp only [Prod.fst, Prod.snd]
    rw [parseManySimple_render (parseObjPropTotal pfx) renderObjectPropertyTokens (fun _ => True)
      (fun r => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem tail => by cases r <;> simp [renderObjectPropertyTokens])
      (fun r rem _ => parseObjPropTotal_render pfx r rem)
      os (fun _ _ => trivial) [] (SrcToken.lparen :: (ds.map SrcToken.iri ++ .rparen :: .rparen :: rest)) fuel (by omega)]
    simp only [List.reverse_nil, List.nil_append, Option.bind_some]
    have hmap := map_iri_eq_flatMap ds
    rw [hmap]
    rw [parseManySimple_render (parseIRITotal pfx) (fun i => [SrcToken.iri i]) (fun _ => True)
      (fun _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)
      ds (fun _ _ => trivial) [] (.rparen :: rest) fuel (by rw [← hmap, List.length_map]; omega)]
    rfl
  | sameIndividuals inds =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (flatMap_ne_annot
      (fun a r tail => by
        cases a with
        | named _ => simp [renderIndividualTokens]
        | anonymous _ lid =>
          simp only [renderIndividualTokens, List.singleton_append, ne_eq, List.cons.injEq,
            SrcToken.ident.injEq, not_and]
          intro heq
          have := congrArg String.toList heq
          simp [String.toList_append] at this) inds rest), Option.bind_some]
    rw [parseManySimple_render (parseIndividualTotal docId pfx) renderIndividualTokens
      (fun a => indInScope docId a = true)
      (fun a => by cases a <;> simp [renderIndividualTokens])
      (fun a r tail => by cases a <;> simp [renderIndividualTokens])
      (fun a r ha => parseIndividualTotal_render docId pfx a r ha)
      inds (List.all_eq_true.mp hsc) [] rest fuel (by omega)]; rfl
  | differentIndividuals inds =>
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (flatMap_ne_annot
      (fun a r tail => by
        cases a with
        | named _ => simp [renderIndividualTokens]
        | anonymous _ lid =>
          simp only [renderIndividualTokens, List.singleton_append, ne_eq, List.cons.injEq,
            SrcToken.ident.injEq, not_and]
          intro heq
          have := congrArg String.toList heq
          simp [String.toList_append] at this) inds rest), Option.bind_some]
    rw [parseManySimple_render (parseIndividualTotal docId pfx) renderIndividualTokens
      (fun a => indInScope docId a = true)
      (fun a => by cases a <;> simp [renderIndividualTokens])
      (fun a r tail => by cases a <;> simp [renderIndividualTokens])
      (fun a r ha => parseIndividualTotal_render docId pfx a r ha)
      inds (List.all_eq_true.mp hsc) [] rest fuel (by omega)]; rfl
  | classAssertion c a =>
    obtain ⟨hscC, hscA⟩ := Bool.and_eq_true_iff.mp hsc
    simp only [renderAxiomTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderClassExprTokens_ne_annot c _), Option.bind_some]
    rw [parseClassExprTotal_render docId pfx c _ fuel hscC (by omega), Option.bind_some]
    rw [parseIndividualTotal_render docId pfx a _ hscA]
  | objectAssertion r a b =>
    obtain ⟨hscA, hscB⟩ := Bool.and_eq_true_iff.mp hsc
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some]
    rw [parseObjPropTotal_render, Option.bind_some]
    rw [parseIndividualTotal_render docId pfx a _ hscA, Option.bind_some]
    rw [parseIndividualTotal_render docId pfx b _ hscB]
  | negativeObjectAssertion r a b =>
    obtain ⟨hscA, hscB⟩ := Bool.and_eq_true_iff.mp hsc
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (renderObjPropTokens_ne_annot r _), Option.bind_some]
    rw [parseObjPropTotal_render, Option.bind_some]
    rw [parseIndividualTotal_render docId pfx a _ hscA, Option.bind_some]
    rw [parseIndividualTotal_render docId pfx b _ hscB]
  | dataAssertion dp a l =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    simp only [parseIRITotal, Option.bind_some]
    rw [parseIndividualTotal_render docId pfx a _ hsc, Option.bind_some]
    rw [parseLiteralTotal_render pfx l]
  | negativeDataAssertion dp a l =>
    simp only [renderAxiomTokens, List.cons_append, List.nil_append, List.append_assoc, parseAxiomTotal, readAxiomTag,
      parseAxiomArgs]
    rw [skipAnnotationsTotal_ne_annot fuel _ (fun _ => by simp), Option.bind_some]
    simp only [parseIRITotal, Option.bind_some]
    rw [parseIndividualTotal_render docId pfx a _ hsc, Option.bind_some]
    rw [parseLiteralTotal_render pfx l]

private theorem renderAxiomTokens_head_ne_rparen_import (ax : Axiom) (rest : List SrcToken) :
    (∀ t, renderAxiomTokens ax ++ rest ≠ .rparen :: t) ∧
    (∀ t, renderAxiomTokens ax ++ rest ≠ .ident "Import" :: t) := by
  cases ax <;> constructor <;> intro t <;> simp [renderAxiomTokens]

private theorem parseOntologyBodyTotal_renderAxioms (docId : String) (pfx : PrefixMap)
    (ont : Ontology) (hscope : docInScope docId ont = true)
    (impsAcc : List IRI) (axsAcc : Ontology) (fuel : Nat)
    (hfuel : (ont.flatMap renderAxiomTokens).length + 1 ≤ fuel) :
    parseOntologyBodyTotal docId pfx fuel (ont.flatMap renderAxiomTokens ++ [.rparen]) impsAcc axsAcc =
      some (impsAcc.reverse, axsAcc.reverse ++ ont, []) := by
  induction ont generalizing axsAcc fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f => simp [parseOntologyBodyTotal]
  | cons ax tail ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [docInScope, List.all_cons, Bool.and_eq_true] at hscope
      simp only [List.flatMap_cons, List.length_append] at hfuel
      have hpos := renderAxiomTokens_pos ax
      simp only [List.flatMap_cons, List.append_assoc]
      have ⟨hneR, hneI⟩ := renderAxiomTokens_head_ne_rparen_import ax (tail.flatMap renderAxiomTokens ++ [.rparen])
      have hAx := parseAxiomTotal_render docId pfx ax
        (tail.flatMap renderAxiomTokens ++ [.rparen]) f hscope.1 (by omega)
      cases ht : renderAxiomTokens ax ++ (tail.flatMap renderAxiomTokens ++ [.rparen]) with
      | nil =>
        have := congrArg List.length ht; simp only [List.length_append, List.length_nil] at this; omega
      | cons t r =>
        cases t with
        | rparen => exact absurd ht (hneR r)
        | ident s =>
          by_cases hs : s = "Import"
          · subst hs; exact absurd ht (hneI r)
          · rw [ht] at hAx
            rw [parseOntologyBodyTotal.eq_4 _ _ _ _ _ _ (by simp) (by simp [hs])]
            simp only [hAx, Option.bind_some]
            simpa [List.reverse_cons, List.append_assoc] using ih hscope.2 (ax :: axsAcc) f (by omega)
        | _ =>
          rw [ht] at hAx
          simp only [parseOntologyBodyTotal, hAx, Option.bind_some]
          simpa [List.reverse_cons, List.append_assoc] using ih hscope.2 (ax :: axsAcc) f (by omega)

private theorem parseOntologyBodyTotal_renderImports (docId : String) (pfx : PrefixMap)
    (imports : List IRI) (ont : Ontology) (hscope : docInScope docId ont = true)
    (impsAcc : List IRI) (fuel : Nat)
    (hfuel : (imports.flatMap fun imp => [SrcToken.ident "Import", .lparen, .iri imp, .rparen]).length +
      (ont.flatMap renderAxiomTokens).length + 1 ≤ fuel) :
    parseOntologyBodyTotal docId pfx fuel
      ((imports.flatMap fun imp => [.ident "Import", .lparen, .iri imp, .rparen]) ++
        ont.flatMap renderAxiomTokens ++ [.rparen]) impsAcc [] =
      some (impsAcc.reverse ++ imports, ont, []) := by
  induction imports generalizing impsAcc fuel with
  | nil =>
    simpa using parseOntologyBodyTotal_renderAxioms docId pfx ont hscope impsAcc [] fuel (by omega)
  | cons imp rest ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at hfuel
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        parseOntologyBodyTotal, parseIRITotal]
      have hrec := ih (imp :: impsAcc) f (by omega)
      simpa [List.reverse_cons, List.append_assoc] using hrec

private theorem head_body_not_iri (imports : List IRI) (ont : Ontology) :
    ∀ s r, (imports.flatMap fun imp => [SrcToken.ident "Import", .lparen, .iri imp, .rparen]) ++
      ont.flatMap renderAxiomTokens ++ [.rparen] ≠ .iri s :: r := by
  cases imports with
  | cons _ _ => intro s r; simp
  | nil =>
    cases ont with
    | nil => intro s r; simp
    | cons ax _ =>
      cases ax <;> intro s r <;> simp [renderAxiomTokens]

private theorem parseOntologyHeader_noIRI (body : List SrcToken)
    (h : ∀ s r, body ≠ .iri s :: r) :
    parseOntologyHeader body = (none, none, body) := by
  unfold parseOntologyHeader
  split
  · exfalso; exact h _ _ rfl
  · exfalso; exact h _ _ rfl
  · rfl

private theorem parseOntologyHeader_one (o : IRI) (body : List SrcToken)
    (h : ∀ s r, body ≠ .iri s :: r) :
    parseOntologyHeader (.iri o :: body) = (some o, none, body) := by
  cases body with
  | nil => rfl
  | cons t r =>
    cases t with
    | iri s => exact False.elim (h s r rfl)
    | _ => rfl

theorem parseDocumentTokens_renderOntologyTokens (docId : String) (ont : Ontology)
    (ontIRI verIRI : Option IRI) (imports : List IRI)
    (hver : ontIRI = none → verIRI = none)
    (hscope : docInScope docId ont = true) :
    parseDocumentTokens docId (renderOntologyTokens ont ontIRI verIRI imports) =
      some ⟨docId, defaultPrefixes, ontIRI, verIRI, imports, ont⟩ := by
  let body := (imports.flatMap fun imp => [SrcToken.ident "Import", .lparen, .iri imp, .rparen]) ++
    (ont.flatMap renderAxiomTokens ++ [.rparen])
  have hnot : ∀ i rest, body ≠ .iri i :: rest := by
    simpa [body, List.append_assoc] using head_body_not_iri imports ont
  let header := (ontIRI.toList ++ verIRI.toList).map SrcToken.iri
  have hr : renderOntologyTokens ont ontIRI verIRI imports =
      .ident "Ontology" :: .lparen :: (header ++ body) := by
    cases ontIRI with
    | none =>
      have hv := hver rfl
      subst verIRI
      simp [renderOntologyTokens, header, body, List.append_assoc]
    | some o =>
      cases verIRI <;> simp [renderOntologyTokens, header, body, List.append_assoc]
  have hh : parseOntologyHeader (header ++ body) = (ontIRI, verIRI, body) := by
    cases ontIRI with
    | none =>
      have hv := hver rfl
      subst verIRI
      exact parseOntologyHeader_noIRI body hnot
    | some o =>
      cases verIRI with
      | none => exact parseOntologyHeader_one o body hnot
      | some v => rfl
  rw [hr]
  let tokens := SrcToken.ident "Ontology" :: SrcToken.lparen :: (header ++ body)
  let fuel := tokens.length + 1
  change parseDocumentTokens docId tokens = _
  simp only [parseDocumentTokens]
  change (match parseOntologyBodyTotal docId defaultPrefixes fuel
          (parseOntologyHeader (header ++ body)).2.2 [] [] with
        | some (imps, ontology, []) =>
          some (SourceDocument.mk docId defaultPrefixes
            (parseOntologyHeader (header ++ body)).1 (parseOntologyHeader (header ++ body)).2.1 imps ontology)
        | _ => none) = _
  rw [hh]
  have hlen : (imports.flatMap fun imp => [SrcToken.ident "Import", .lparen, .iri imp, .rparen]).length +
      (ont.flatMap renderAxiomTokens).length + 1 ≤
      (SrcToken.ident "Ontology" :: SrcToken.lparen :: (header ++ body)).length + 1 := by
    simp [body, List.length_append] <;> omega
  have hbody := parseOntologyBodyTotal_renderImports docId defaultPrefixes imports ont hscope [] _ hlen
  have hb : parseOntologyBodyTotal docId defaultPrefixes fuel body [] [] =
      some (imports, ont, []) := by
    simpa only [body, List.append_assoc, List.reverse_nil, List.nil_append] using hbody
  rw [hb]

/-- Exact text-level round trip for the typed logical AST:
parsing `renderCanonicalOFN ont ontIRI verIRI imports` recovers the exact typed
ontology, header IRIs, and `Import(...)` declarations whenever every token in
`renderOntologyTokens` is lexically clean (no `'>'` in IRIs, no `'"'`/`'\\'` in
raw literals, identifier-safe anonymous local IDs) and anonymous individuals are
scoped to `docId`. -/
theorem parseSourceDocument_renderCanonicalOFN (docId : String) (ont : Ontology)
    (ontIRI verIRI : Option IRI) (imports : List IRI)
    (hver : ontIRI = none → verIRI = none)
    (hscope : docInScope docId ont = true)
    (hclean : ∀ t ∈ renderOntologyTokens ont ontIRI verIRI imports, CleanToken t) :
    parseSourceDocument docId (renderCanonicalOFN ont ontIRI verIRI imports) =
      some ⟨docId, defaultPrefixes, ontIRI, verIRI, imports, ont⟩ := by
  unfold parseSourceDocument renderCanonicalOFN
  rw [tokenizeTotal_printSrcTokens _ hclean, Option.bind_some]
  rw [parseDocumentTokens_renderOntologyTokens docId ont ontIRI verIRI imports hver hscope]
  simp [hscope]


end Sabrina.OWL2.SROIQD.Termination.SourceImport
