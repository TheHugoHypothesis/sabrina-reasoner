import Sabrina.Semantics.Data.Datatypes
import Proofs.Semantics.OWL2.DirectSemantics
import Proofs.Semantics.Data.Datatypes.Lexical
import Proofs.Semantics.Data.Datatypes.Extended

/-! Proofs about `Sabrina.Semantics.Data.Datatypes`. -/

namespace Sabrina.OWL2.Datatypes

theorem IntegerBounds.contains_intersect (a b : IntegerBounds) (z : Int) :
    (a.intersect b).contains z ↔ a.contains z ∧ b.contains z := by
  rcases a with ⟨al, au⟩
  rcases b with ⟨bl, bu⟩
  cases al <;> cases bl <;> cases au <;> cases bu <;>
    simp [IntegerBounds.intersect, IntegerBounds.contains] <;> omega

theorem compileCheckValue_eq (t : IRI) (v : Value) :
    compileCheckValue t v = checkValue t v := by
  unfold compileCheckValue checkValue
  cases findDatatype t <;> rfl

theorem checkValue_iff (t : IRI) (v : Value) :
    checkValue t v = true ↔ valueSpace t v := by
  cases ht : findDatatype t <;> simp [checkValue, valueSpace, ht]

private theorem findIte_some_of_ne {p : Prop} [Decidable p] {tail : Option Datatype}
    {d target : Datatype} (hd : d ≠ target) :
    (if p then some d else tail) = some target ↔ ¬ p ∧ tail = some target := by
  by_cases hp : p <;> simp [hp, hd]

theorem valueSpace_float_iff (t : IRI) (f : FloatVal) :
    valueSpace t (.float f) ↔ t = xsd "float" ∧ FloatFormat.binary32.contains f := by
  constructor
  · rintro ⟨d, hd, hf⟩
    cases d <;> try contradiction
    by_cases ht : t = xsd "float"
    · exact ⟨ht, hf⟩
    · unfold findDatatype at hd
      simp only [ht, ↓reduceIte] at hd
      repeat'
        rw [findIte_some_of_ne (by intro h; cases h)] at hd
        obtain ⟨_, hd⟩ := hd
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hd
      cases he
  · rintro ⟨rfl, hf⟩
    exact ⟨.float, rfl, hf⟩

theorem valueSpace_double_iff (t : IRI) (f : FloatVal) :
    valueSpace t (.double f) ↔ t = xsd "double" ∧ FloatFormat.binary64.contains f := by
  constructor
  · rintro ⟨d, hd, hf⟩
    cases d <;> try contradiction
    by_cases ht : t = xsd "double"
    · exact ⟨ht, hf⟩
    · unfold findDatatype at hd
      simp only [ht, ↓reduceIte] at hd
      repeat'
        rw [findIte_some_of_ne (by intro h; cases h)] at hd
        obtain ⟨_, hd⟩ := hd
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hd
      cases he
  · rintro ⟨rfl, hf⟩
    exact ⟨.double, rfl, hf⟩

theorem valueSpace_dateTime_iff (t : IRI) (dt : DateTimeVal) :
    valueSpace t (.dateTime dt) ↔ dt.valid ∧
      (t = xsd "dateTime" ∨ (t = xsd "dateTimeStamp" ∧ dt.hasTimezone = true)) := by
  constructor
  · rintro ⟨d, hd, hf⟩
    cases d <;> try contradiction
    case dateTime req =>
      refine ⟨hf.1, ?_⟩
      by_cases ht : t = xsd "dateTime"
      · exact .inl ht
      · by_cases hs : t = xsd "dateTimeStamp"
        · subst t
          have he : req = true := by cases hd; rfl
          subst req
          exact .inr ⟨rfl, hf.2.resolve_left (by decide)⟩
        · unfold findDatatype at hd
          simp only [ht, hs, ↓reduceIte] at hd
          repeat'
            rw [findIte_some_of_ne (by intro h; cases h)] at hd
            obtain ⟨_, hd⟩ := hd
          obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hd
          cases he
  · rintro ⟨hv, rfl | ⟨rfl, hz⟩⟩
    · exact ⟨.dateTime false, rfl, hv, .inl rfl⟩
    · exact ⟨.dateTime true, rfl, hv, .inr hz⟩

theorem valueSpace_plainLiteral_iri {t : IRI} {s lang : String}
    (h : valueSpace t (.plainLiteral s lang)) :
    t = rdf "PlainLiteral" ∨ t = xsd "string" ∨ t = xsd "normalizedString" ∨
      t = xsd "token" ∨ t = xsd "language" ∨ t = xsd "NMTOKEN" ∨
      t = xsd "Name" ∨ t = xsd "NCName" := by
  obtain ⟨d, hd, hcon⟩ := h
  cases d <;> try contradiction
  case str kind =>
    by_cases h1 : t = rdf "PlainLiteral"; · exact .inl h1
    by_cases h2 : t = xsd "string"; · exact .inr (.inl h2)
    by_cases h3 : t = xsd "normalizedString"; · exact .inr (.inr (.inl h3))
    by_cases h4 : t = xsd "token"; · exact .inr (.inr (.inr (.inl h4)))
    by_cases h5 : t = xsd "language"; · exact .inr (.inr (.inr (.inr (.inl h5))))
    by_cases h6 : t = xsd "NMTOKEN"; · exact .inr (.inr (.inr (.inr (.inr (.inl h6)))))
    by_cases h7 : t = xsd "Name"; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h7))))))
    by_cases h8 : t = xsd "NCName"; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h8))))))
    exfalso
    unfold findDatatype at hd
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hd
    repeat'
      rw [findIte_some_of_ne (by intro h; cases h)] at hd
      obtain ⟨_, hd⟩ := hd
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hd
    cases he

theorem valueSpace_anyURI_iff (t : IRI) (s : String) :
    valueSpace t (.anyURI s) ↔ t = xsd "anyURI" := by
  constructor
  · rintro ⟨d, hd, hcon⟩
    cases d <;> try contradiction
    by_cases ht : t = xsd "anyURI"
    · exact ht
    · exfalso
      unfold findDatatype at hd
      simp only [ht, ↓reduceIte] at hd
      repeat'
        rw [findIte_some_of_ne (by intro h; cases h)] at hd
        obtain ⟨_, hd⟩ := hd
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp hd
      cases he
  · rintro rfl
    exact ⟨.anyURI, rfl, trivial⟩

theorem valueSpace_integer_iff (v : Value) :
    valueSpace (xsd "integer") v ↔ ∃ z : Int, v = .integer z := by
  have hfind : findDatatype (xsd "integer") = some (.integer {}) := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | number q =>
      refine ⟨q.num, ?_⟩
      simp only [Value.integer]
      congr 1
      apply Rat.ext <;> simp [hcon.1]
    | _ => exact False.elim hcon
  · rintro ⟨z, rfl⟩
    exact ⟨.integer {}, hfind, by simp [Datatype.contains, IntegerBounds.contains]⟩

private theorem findDatatype_integer {t : IRI} {bounds : IntegerBounds}
    (h : integerBounds t = some bounds) : findDatatype t = some (.integer bounds) := by
  have ne {r : IRI} (hr : integerBounds r = none) : t ≠ r := by
    intro he
    rw [he, hr] at h
    cases h
  rw [findDatatype,
    ite_eq_right (ne (by decide : integerBounds (xsd "boolean") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "decimal") = none)),
    ite_eq_right (ne (by decide : integerBounds owlRational = none)),
    ite_eq_right (ne (by decide : integerBounds owlReal = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "float") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "double") = none)),
    ite_eq_right (ne (by decide : integerBounds (rdf "PlainLiteral") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "string") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "normalizedString") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "token") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "language") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "NMTOKEN") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "Name") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "NCName") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "anyURI") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "hexBinary") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "base64Binary") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "dateTime") = none)),
    ite_eq_right (ne (by decide : integerBounds (xsd "dateTimeStamp") = none)),
    ite_eq_right (ne (by decide : integerBounds (rdf "XMLLiteral") = none)), h]
  rfl

theorem integerBounds_supported {t : IRI} {bounds : IntegerBounds}
    (h : integerBounds t = some bounds) : supportedDatatype t = true := by
  simp [supportedDatatype, findDatatype_integer h]

theorem valueSpace_integerSubtype_iff {t : IRI} {bounds : IntegerBounds}
    (h : integerBounds t = some bounds) (v : Value) :
    valueSpace t v ↔ ∃ z : Int, bounds.contains z ∧ v = .integer z := by
  have hfind := findDatatype_integer h
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | number q =>
      refine ⟨q.num, hcon.2, ?_⟩
      simp only [Value.integer]
      congr 1
      apply Rat.ext <;> simp [hcon.1]
    | _ => exact False.elim hcon
  · rintro ⟨z, hz, rfl⟩
    exact ⟨.integer bounds, hfind, by simp [Datatype.contains, hz]⟩

theorem valueSpace_boolean_iff (v : Value) :
    valueSpace (xsd "boolean") v ↔ ∃ b : Bool, v = .boolean b := by
  have hfind : findDatatype (xsd "boolean") = some .boolean := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | boolean b => exact ⟨b, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨b, rfl⟩
    exact ⟨.boolean, hfind, trivial⟩

theorem valueSpace_decimal_iff (v : Value) :
    valueSpace (xsd "decimal") v ↔ ∃ q : Rat, DecimalValue q ∧ v = .number q := by
  have hfind : findDatatype (xsd "decimal") = some .decimal := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | number q => exact ⟨q, hcon, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.decimal, hfind, hq⟩

theorem valueSpace_rational_iff (v : Value) :
    valueSpace owlRational v ↔ ∃ q : Rat, v = .number q := by
  have hfind : findDatatype owlRational = some .rational := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | number q => exact ⟨q, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨q, rfl⟩
    exact ⟨.rational, hfind, trivial⟩

theorem valueSpace_real_iff (v : Value) :
    valueSpace owlReal v ↔ (∃ q, v = .number q) ∨
      (∃ q, DecimalValue q ∧ q.den ≠ 1 ∧ v = .irrational q) := by
  have hfind : findDatatype owlReal = some .real := rfl
  cases v <;> simp [valueSpace, hfind, Datatype.contains]

private theorem ite_eq_some_real {p : Prop} [Decidable p] {t : Option Datatype}
    {d : Datatype} (hd : d ≠ .real) :
    (if p then some d else t) = some .real ↔ ¬ p ∧ t = some .real := by
  by_cases hp : p <;> simp [hp, hd]

theorem valueSpace_irrational_iff (t : IRI) (q : Rat) :
    valueSpace t (.irrational q) ↔ t = owlReal ∧ DecimalValue q ∧ q.den ≠ 1 := by
  have hfind : ∀ dt : Datatype, dt.contains (.irrational q) → dt = .real := by
    intro dt h
    cases dt <;> first | rfl | contradiction
  constructor
  · rintro ⟨dt, he, hv⟩
    have eq := hfind dt hv
    subst dt
    by_cases ht : t = owlReal
    · exact ⟨ht, hv⟩
    · simp only [findDatatype, ht, ↓reduceIte] at he
      repeat'
        rw [ite_eq_some_real (by intro h; cases h)] at he
        obtain ⟨_, he⟩ := he
      obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp he
      contradiction
  · rintro ⟨rfl, h⟩
    exact ⟨.real, rfl, h⟩

theorem decodeLiteral_ne_irrational (l : Literal) (q : Rat) :
    decodeLiteral l ≠ some (.irrational q) := by
  intro h
  obtain ⟨dt, _, hl, _⟩ := (decodeLiteral_iff _ _).mp h
  cases dt <;> try exact hl
  case str k => cases k <;> exact hl

theorem valueSpace_string_iff (v : Value) :
    valueSpace (xsd "string") v ↔ ∃ s : String, v = .string s := by
  have hfind : findDatatype (xsd "string") = some (.str .string) := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | plainLiteral s lang =>
      have hl : lang = "" := by
        simp [Datatype.contains, StringKind.accepts] at hcon
        exact hcon
      subst hl
      exact ⟨s, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨s, rfl⟩
    exact ⟨.str .string, hfind, by simp [Datatype.contains, StringKind.accepts]⟩

theorem isStringSubtype_builtin {t : IRI} (ht : isStringSubtype t = true) :
    supportedDatatype t = true := by
  unfold isStringSubtype at ht
  split at ht
  all_goals first | contradiction | rename_i h; simp [supportedDatatype, h]

theorem valueSpace_string_of_subtype {t : IRI} {v : Value}
    (ht : isStringSubtype t = true) (hv : valueSpace t v) : valueSpace (xsd "string") v := by
  obtain ⟨dt, hdt, hvalue⟩ := hv
  rw [isStringSubtype, hdt] at ht
  cases dt with
  | str k =>
    cases k <;> try contradiction
    all_goals
      cases v <;> try contradiction
      simp only [Datatype.contains, StringKind.accepts, Bool.and_eq_true] at hvalue
      exact (valueSpace_string_iff _).mpr ⟨_, by rw [String.isEmpty_iff.mp hvalue.1]⟩
  | _ => contradiction

theorem valueSpace_xmlLiteral_iff (v : Value) :
    valueSpace (rdf "XMLLiteral") v ↔ ∃ s : String, checkCanonicalXMLLiteral s = true ∧ v = .xmlLiteral s := by
  have hfind : findDatatype (rdf "XMLLiteral") = some .xmlLiteral := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt
    cases hdt
    cases v with
    | xmlLiteral s => exact ⟨s, hcon, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨s, hs, rfl⟩
    exact ⟨.xmlLiteral, hfind, hs⟩

theorem valueSpace_hexBinary_iff (v : Value) :
    valueSpace (xsd "hexBinary") v ↔ ∃ bs : List UInt8, v = .hexBinary bs := by
  have hfind : findDatatype (xsd "hexBinary") = some .hexBinary := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt; cases hdt
    cases v with
    | hexBinary bs => exact ⟨bs, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨bs, rfl⟩
    exact ⟨.hexBinary, hfind, trivial⟩

theorem valueSpace_base64Binary_iff (v : Value) :
    valueSpace (xsd "base64Binary") v ↔ ∃ bs : List UInt8, v = .base64Binary bs := by
  have hfind : findDatatype (xsd "base64Binary") = some .base64Binary := rfl
  constructor
  · rintro ⟨dt, hdt, hcon⟩
    rw [hfind] at hdt; cases hdt
    cases v with
    | base64Binary bs => exact ⟨bs, rfl⟩
    | _ => exact False.elim hcon
  · rintro ⟨bs, rfl⟩
    exact ⟨.base64Binary, hfind, trivial⟩

theorem valueSpace_plainLiteral_is_plain {v : Value} (hv : valueSpace (rdf "PlainLiteral") v) :
    ∃ s lang : String, v = .plainLiteral s lang := by
  have hfind : findDatatype (rdf "PlainLiteral") = some (.str .plainLiteral) := rfl
  obtain ⟨dt, hdt, hcon⟩ := hv
  rw [hfind] at hdt; cases hdt
  cases v with
  | plainLiteral s lang => exact ⟨s, lang, rfl⟩
  | _ => exact False.elim hcon

theorem valueSpace_string_to_plainLiteral {v : Value} (hv : valueSpace (xsd "string") v) :
    valueSpace (rdf "PlainLiteral") v := by
  obtain ⟨s, rfl⟩ := (valueSpace_string_iff v).mp hv
  have hfind : findDatatype (rdf "PlainLiteral") = some (.str .plainLiteral) := rfl
  exact ⟨.str .plainLiteral, hfind, by simp [Datatype.contains, StringKind.accepts]⟩

theorem decodeXMLLiteral_iff (raw s : String) :
    decodeLiteral ⟨raw, rdf "XMLLiteral"⟩ = some (.xmlLiteral s) ↔
      raw = s ∧ checkCanonicalXMLLiteral raw = true := by
  rw [decodeLiteral_iff]
  have hfind : findDatatype (rdf "XMLLiteral") = some .xmlLiteral := rfl
  simp only [LiteralDenotes, hfind, Option.some.injEq, exists_eq_left', Datatype.lexical,
    Datatype.contains]
  exact ⟨And.left, fun ⟨rfl, h⟩ => ⟨⟨rfl, h⟩, h⟩⟩

theorem decodeXMLLiteral_eq (raw : String) :
    decodeLiteral ⟨raw, rdf "XMLLiteral"⟩ =
      if checkCanonicalXMLLiteral raw then some (.xmlLiteral raw) else none := by
  have hfind : findDatatype (rdf "XMLLiteral") = some .xmlLiteral := rfl
  simp only [decodeLiteral, hfind, Option.bind_eq_bind, Option.bind_some, Datatype.parse]
  cases h : checkCanonicalXMLLiteral raw <;> simp [h, Datatype.contains]

/-- The shared rational representation preserves integer decoding and subtype bounds. -/
theorem decodeInteger_iff {t : IRI} {bounds : IntegerBounds}
    (h : integerBounds t = some bounds) (raw : String) (n : Int) :
    decodeLiteral ⟨raw,t⟩ = some (.integer n) ↔ IntegerLexical raw n ∧ bounds.contains n := by
  have same (z : Int) : Rat.ofInt z = Rat.ofInt n ↔ z = n :=
    ⟨fun eq => congrArg Rat.num eq,congrArg Rat.ofInt⟩
  simp [decodeLiteral_iff, LiteralDenotes, findDatatype_integer h, Datatype.lexical,
    Datatype.contains, Value.integer, same]

theorem decimalLexical_value {raw : String} {q : Rat} (h : DecimalLexical raw q) :
    DecimalValue q := by
  rcases h with ⟨z,_,rfl⟩ | ⟨_,fraction,z,_,_,_,rfl⟩
  · refine ⟨z,0,?_⟩
    apply Rat.ext <;> simp [Rat.num_mkRat, Rat.den_mkRat]
  · exact ⟨z,fraction.length,rfl⟩

/-- For decimals the value-space check adds no extra lexical restriction. -/
theorem decodeDecimal_iff (raw : String) (q : Rat) :
    decodeLiteral ⟨raw,xsd "decimal"⟩ = some (.number q) ↔ DecimalLexical raw q := by
  rw [decodeLiteral_iff]
  have hfind : findDatatype (xsd "decimal") = some .decimal := rfl
  simp only [LiteralDenotes, hfind, Option.some.injEq, exists_eq_left', Datatype.lexical,
    Datatype.contains]
  exact ⟨And.left, fun h => ⟨h,decimalLexical_value h⟩⟩

theorem decodeRational_iff (raw : String) (q : Rat) :
    decodeLiteral ⟨raw,owlRational⟩ = some (.number q) ↔ RationalLexical raw q := by
  rw [decodeLiteral_iff]
  have hfind : findDatatype owlRational = some .rational := rfl
  simp only [LiteralDenotes, hfind, Option.some.injEq, exists_eq_left', Datatype.lexical,
    Datatype.contains, and_true]

theorem applicableFacet_str_cases {t f : IRI} {bound : Value}
    (ht : t = rdf "PlainLiteral" ∨ t = xsd "string" ∨ t = xsd "normalizedString" ∨
      t = xsd "token" ∨ t = xsd "language" ∨ t = xsd "NMTOKEN" ∨
      t = xsd "Name" ∨ t = xsd "NCName")
    (happ : applicableFacet t f bound) :
    (∃ q, bound = .number q ∧ q.den = 1 ∧ 0 ≤ q.num ∧ (lengthFacet f).isSome) ∨
    (∃ pat, bound = .plainLiteral pat "" ∧ (f = xsd "pattern" ∨ (t = rdf "PlainLiteral" ∧ f = rdf "langRange"))) := by
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases bound with
    | number q => exact .inl ⟨q, rfl, happ⟩
    | plainLiteral pat lang =>
      obtain ⟨rfl, ⟨h, _⟩ | h⟩ := happ
      · exact .inr ⟨pat, rfl, .inl h⟩
      · exact .inr ⟨pat, rfl, .inr ⟨rfl, h⟩⟩
    | _ => exact False.elim happ
  all_goals
    cases bound with
    | number q => exact .inl ⟨q, rfl, happ⟩
    | plainLiteral pat lang =>
      obtain ⟨rfl, h, _⟩ := happ
      exact .inr ⟨pat, rfl, .inl h⟩
    | _ => exact False.elim happ

theorem applicableFacet_anyURI_cases {f : IRI} {bound : Value}
    (happ : applicableFacet (xsd "anyURI") f bound) :
    (∃ q, bound = .number q ∧ q.den = 1 ∧ 0 ≤ q.num ∧ (lengthFacet f).isSome) ∨
    (∃ pat, bound = .plainLiteral pat "" ∧ f = xsd "pattern") := by
  cases bound with
  | number q => exact .inl ⟨q, rfl, happ⟩
  | plainLiteral pat lang =>
    obtain ⟨rfl, h, _⟩ := happ
    exact .inr ⟨pat, rfl, h⟩
  | _ => exact False.elim happ

theorem applicableFacet_pattern_eq {t : IRI} {bound : Value}
    (happ : applicableFacet t (xsd "pattern") bound) :
    ∃ pat, bound = .plainLiteral pat "" ∧ (parseCompleteRegex pat).isSome = true := by
  have hord : orderFacet (xsd "pattern") = none := by decide
  have hlen : lengthFacet (xsd "pattern") = none := by decide
  have hne : xsd "pattern" ≠ rdf "langRange" := by decide
  cases h : findDatatype t with
  | none => simp [applicableFacet, h] at happ
  | some dt =>
    cases dt with
    | str kind =>
      cases kind <;> cases bound <;>
        simp [applicableFacet, h, hlen, hne] at happ
      all_goals exact ⟨_, by rw [happ.1], happ.2⟩
    | _ =>
      cases bound <;> simp [applicableFacet, h, hord, hlen] at happ
      all_goals exact ⟨_, by rw [happ.1], happ.2⟩

theorem checkApplicableFacet_iff (t f : IRI) (bound : Value) :
    checkApplicableFacet t f bound = true ↔ applicableFacet t f bound := by
  cases h : findDatatype t with
  | none => simp [checkApplicableFacet, applicableFacet, h]
  | some dt =>
    cases dt with
    | str kind =>
      cases kind <;> cases bound <;> simp [checkApplicableFacet, applicableFacet, h, and_assoc]
    | _ =>
      cases bound <;> simp [checkApplicableFacet, applicableFacet, h, and_assoc]

theorem checkFacet_iff (t f : IRI) (b v : Value) :
    checkFacet t f b v = true ↔ facetSpace t f b v := by
  cases b <;> cases v <;> try rfl
  case number.number =>
    cases hf : orderFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff]
  case number.irrational =>
    cases hf : orderFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff]
  case float.float =>
    cases hf : orderFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff]
  case double.double =>
    cases hf : orderFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff]
  case dateTime.dateTime =>
    cases hf : orderFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff]
  case number.plainLiteral =>
    cases hf : lengthFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff, and_assoc]
  case number.anyURI =>
    cases hf : lengthFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff, and_assoc]
  case number.hexBinary =>
    cases hf : lengthFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff, and_assoc]
  case number.base64Binary =>
    cases hf : lengthFacet f <;> simp [checkFacet, facetSpace, hf, checkValue_iff, and_assoc]
  case plainLiteral.plainLiteral =>
    simp [checkFacet, facetSpace, checkValue_iff, and_assoc]
  case plainLiteral.anyURI =>
    simp [checkFacet, facetSpace, checkValue_iff, and_assoc]
  all_goals simp [checkFacet, facetSpace]

/-- The executable order check describes facet membership in any interpretation
    extending this datatype map. -/
theorem facetHolds_iff_check (i : Interpretation datatypeMap) (t : IRI) (f : Facet)
    (bound value : Value) (h : decodeLiteral f.bound = some bound) :
    facetHolds i t f (i.embedValue value) ↔ checkFacet t f.name bound value = true := by
  rw [checkFacet_iff]
  constructor
  · rintro ⟨b,v,hb,hf,hv⟩
    have he : b = bound := Option.some.inj (hb.symm.trans h)
    have hv' : v = value := i.embedValue_injective hv
    cases he
    cases hv'
    exact hf
  · intro hspace
    exact ⟨bound,value,h,hspace,rfl⟩

end Sabrina.OWL2.Datatypes
