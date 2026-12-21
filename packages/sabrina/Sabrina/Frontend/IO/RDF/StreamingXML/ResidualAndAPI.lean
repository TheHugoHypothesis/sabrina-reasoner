import Sabrina.Frontend.IO.RDF.StreamingXML.DirectDecoders
import Sabrina.Frontend.IO.FunctionalSyntaxFast
import Sabrina.Frontend.IO.RDF.TurtleParserFast

namespace Sabrina.OWL2.RDF.StreamingXML

open Sabrina.OWL2
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.StrictTyping
open Sabrina.OWL2.RDF
open Sabrina.OWL2.RDF.OWLMapping

/-! ### 14. Fast Indexed Residual Triple Mapper (Phase 2) -/

private structure ResState where
  docId : String
  keepAnnotations : Bool
  triples : Array RDFTriple
  consumed : Array Bool
  bySubject : Std.HashMap RDFTerm (Array Nat)
  declSets : DeclSets
  bnodeClassCache : Std.HashMap String ClassExpr := {}
  bnodeDataRangeCache : Std.HashMap String DataRange := {}
  bnodeObjPropCache : Std.HashMap String ObjectProperty := {}
  ontologyHeaderTerm : Option RDFTerm := none
  ontologyIRI : Option IRI := none
  versionIRI : Option IRI := none
  imports : Array IRI := #[]
  declarations : Array EntityDecl := #[]
  annotationAxioms : Array AnnotationAxiom := #[]
  axioms : Array Axiom := #[]
  swrlVars : Std.HashSet RDFTerm := {}
  rules : Array SWRL.SWRLRule := #[]

private abbrev ResM (α : Type) := StateT ResState (Except String) α

@[inline] private def rMarkConsumed (idx : Nat) : ResM Unit :=
  modify fun st => { st with consumed := st.consumed.set! idx true }

@[inline] private def rIsConsumed (idx : Nat) : ResM Bool := do
  return (← get).consumed.getD idx true

private def rFindActiveBySP (s : RDFTerm) (p : IRI) : ResM (List (Nat × RDFTerm)) := do
  let st ← get
  let idxs := st.bySubject.getD s #[]
  return idxs.foldr (fun i acc =>
    if !st.consumed.getD i true then
      if h : i < st.triples.size then
        let t := st.triples[i]
        if t.predicate == p then (i, t.object) :: acc else acc
      else acc
    else acc) []

private def rFindActiveByS (s : RDFTerm) : ResM (List (Nat × RDFTriple)) := do
  let st ← get
  let idxs := st.bySubject.getD s #[]
  return idxs.foldr (fun i acc =>
    if !st.consumed.getD i true then
      if h : i < st.triples.size then (i, st.triples[i]) :: acc else acc
    else acc) []

private def rHasType (s : RDFTerm) (ty : IRI) : ResM (Option Nat) := do
  let hits ← rFindActiveBySP s rdfType
  for (i, o) in hits do
    if o == .iri ty then return some i
  return none

@[inline] private def rIsObjProp (st : ResState) (iri : IRI) : Bool :=
  isBuiltInObjProp iri || st.declSets.objProps.contains iri

@[inline] private def rIsDataProp (st : ResState) (iri : IRI) : Bool :=
  isBuiltInDataProp iri || st.declSets.dataProps.contains iri

@[inline] private def rIsAnnotProp (st : ResState) (iri : IRI) : Bool :=
  isBuiltInAnnotProp iri || st.declSets.annotProps.contains iri

@[inline] private def rIsDatatype (st : ResState) (iri : IRI) : Bool :=
  isBuiltInDatatype iri || st.declSets.datatypes.contains iri

@[inline] private def rIsClass (st : ResState) (iri : IRI) : Bool :=
  isBuiltInClass iri || st.declSets.classes.contains iri

private def isKnownMetadataVocab (iri : IRI) : Bool :=
  iri.startsWith "http://purl.org/dc/terms/" ||
  iri.startsWith "http://purl.org/dc/elements/1.1/" ||
  iri.startsWith "http://www.w3.org/2004/02/skos/core#" ||
  iri.startsWith "http://purl.org/vocab/vann/" ||
  iri.startsWith "http://www.geneontology.org/formats/oboInOwl#" ||
  iri.startsWith "http://xmlns.com/foaf/0.1/"

private def rTermToInd (docId : String) : RDFTerm → Except String Individual
  | .iri i => .ok (.named i)
  | .bnode b => .ok (.anonymous docId b)
  | .literal _ _ _ => .error "expected IRI or blank node for individual, got literal"

private def rTermToAnnotSubj (docId : String) : RDFTerm → Except String AnnotationSubject
  | .iri i => .ok (.iri i)
  | .bnode b => .ok (.anonymous docId b)
  | .literal _ _ _ => .error "expected IRI or blank node for annotation subject, got literal"

private def rTermToAnnotVal (docId : String) : RDFTerm → Except String AnnotationValue
  | .iri i => .ok (.iri i)
  | .bnode b => .ok (.anonymous docId b)
  | t@(.literal _ _ _) =>
    match t.toOwlLiteral with
    | some l => .ok (.literal l)
    | none => .error "invalid literal in annotation value"

private def rParseNonNegInt (t : RDFTerm) : Except String Nat :=
  match t with
  | .literal lex _ _ =>
    match parseNonNegIntStr lex with
    | some n => .ok n
    | none => .error s!"expected non-negative integer literal, got '{lex}'"
  | _ => .error "expected non-negative integer literal for cardinality"

/-- No visited set needed: see `OWLMapping.consumeRDFListAux`. -/
private def rConsumeRDFListAux : Nat → RDFTerm → List RDFTerm → ResM (List RDFTerm)
  | 0, _, _ => throw "rdf:List exceeded graph size"
  | fuel + 1, cur, items => do
    if cur == .iri rdfNil then return items.reverse
    let firsts ← rFindActiveBySP cur rdfFirst
    let rests ← rFindActiveBySP cur rdfRest
    match firsts, rests with
    | [(i1, item)], [(i2, nextNode)] =>
      rMarkConsumed i1; rMarkConsumed i2
      if let some iTy ← rHasType cur (rdfNS ++ "List") then rMarkConsumed iTy
      if let some iTy2 ← rHasType cur swrlAtomList then rMarkConsumed iTy2
      rConsumeRDFListAux fuel nextNode (item :: items)
    | _, _ => throw s!"malformed or cyclic rdf:List cell at {repr cur}"

private def rConsumeRDFList (head : RDFTerm) : ResM (List RDFTerm) := do
  let maxSteps := (← get).triples.size + 1
  rConsumeRDFListAux maxSteps head []

private def rConsumeObjProp (term : RDFTerm) : ResM ObjectProperty := do
  match term with
  | .iri iri => return .named iri
  | .bnode bid =>
    let st0 ← get
    if let some cached := st0.bnodeObjPropCache[bid]? then return cached
    let invs ← rFindActiveBySP term owlInverseOf
    match invs with
    | [(i, .iri r)] =>
      rMarkConsumed i
      if let some iTy ← rHasType term owlObjectProperty then rMarkConsumed iTy
      let res := ObjectProperty.inverse r
      modify fun st => { st with bnodeObjPropCache := st.bnodeObjPropCache.insert bid res }
      return res
    | _ => throw s!"malformed anonymous object property expression {repr term}"
  | .literal _ _ _ => throw "expected object property expression, got literal"

private def rParseFacetCell (cell : RDFTerm) : ResM Facet := do
  let props ← rFindActiveByS cell
  match props with
  | [(i, t)] =>
    match t.object.toOwlLiteral with
    | some lit => rMarkConsumed i; return ⟨t.predicate, lit⟩
    | none => throw "expected literal value in owl:withRestrictions facet"
  | _ => throw s!"expected single facet triple on restriction cell {repr cell}"

private def rConsumeDataRange (fuel : Nat) (term : RDFTerm) : ResM DataRange := do
  match fuel with
  | 0 => throw "data range nesting depth exceeded"
  | fuel + 1 =>
    match term with
    | .iri iri => return .datatype iri
    | .literal _ _ _ => throw "expected data range, got literal"
    | .bnode bid =>
      let st0 ← get
      if let some cached := st0.bnodeDataRangeCache[bid]? then return cached
      let cacheRet (dr : DataRange) : ResM DataRange := do
        modify fun st => { st with bnodeDataRangeCache := st.bnodeDataRangeCache.insert bid dr }
        return dr
      if let some iTy ← rHasType term rdfsDatatype then rMarkConsumed iTy
      if let [(i, inner)] := ← rFindActiveBySP term owlDatatypeComplementOf then
        rMarkConsumed i
        return ← cacheRet (.complement (← rConsumeDataRange fuel inner))
      if let [(i, listHead)] := ← rFindActiveBySP term owlIntersectionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let drs ← items.mapM (rConsumeDataRange fuel)
        return ← cacheRet (DataRange.intersect drs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlUnionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let drs ← items.mapM (rConsumeDataRange fuel)
        return ← cacheRet (DataRange.unite drs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlOneOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let lits ← items.mapM fun x =>
          match x.toOwlLiteral with | some l => pure l | none => throw "expected literal in DataOneOf"
        return ← cacheRet (.oneOf lits)
      let onDts ← rFindActiveBySP term owlOnDatatype
      let withRs ← rFindActiveBySP term owlWithRestrictions
      match onDts, withRs with
      | [(i1, .iri dtIRI)], [(i2, listHead)] =>
        rMarkConsumed i1; rMarkConsumed i2
        let cells ← rConsumeRDFList listHead
        let facets ← cells.mapM rParseFacetCell
        return ← cacheRet (.restriction dtIRI facets)
      | _, _ => throw s!"unrecognized blank-node data range {repr term}"

private def rLooksLikeDataRange (term : RDFTerm) : ResM Bool := do
  let st ← get
  match term with
  | .iri iri => return rIsDatatype st iri && !rIsClass st iri
  | .literal _ _ _ => return false
  | .bnode bid =>
    if st.bnodeDataRangeCache.contains bid then return true
    if st.bnodeClassCache.contains bid then return false
    if (← rHasType term rdfsDatatype).isSome then return true
    if !(← rFindActiveBySP term owlDatatypeComplementOf).isEmpty then return true
    if !(← rFindActiveBySP term owlOnDatatype).isEmpty then return true
    if let [(_, listHead)] := ← rFindActiveBySP term owlOneOf then
      if let [(_, .literal _ _ _)] := ← rFindActiveBySP listHead rdfFirst then return true
    return false

private def rConsumeClassExpr (fuel : Nat) (term : RDFTerm) : ResM ClassExpr := do
  match fuel with
  | 0 => throw "class expression nesting depth exceeded"
  | fuel + 1 =>
    match term with
    | .iri iri => return .named iri
    | .literal _ _ _ => throw "expected class expression, got literal"
    | .bnode bid =>
      let st0 ← get
      if let some cached := st0.bnodeClassCache[bid]? then return cached
      let cacheRet (ce : ClassExpr) : ResM ClassExpr := do
        modify fun st => { st with bnodeClassCache := st.bnodeClassCache.insert bid ce }
        return ce
      let docId := st0.docId
      if let some iTy ← rHasType term owlClass then rMarkConsumed iTy
      if let [(iOnProp, propTerm)] := ← rFindActiveBySP term owlOnProperty then
        if let some iRestr ← rHasType term owlRestriction then rMarkConsumed iRestr
        rMarkConsumed iOnProp
        let st ← get
        let isDataProp := match propTerm with | .iri p => rIsDataProp st p | _ => false
        let isObjProp := match propTerm with | .iri p => rIsObjProp st p | .bnode _ => true | _ => false
        if let [(i, filler)] := ← rFindActiveBySP term owlSomeValuesFrom then
          rMarkConsumed i
          let fillerIsData ← rLooksLikeDataRange filler
          if isDataProp || (!isObjProp && fillerIsData) then
            let .iri dp := propTerm | throw "data restriction requires named data property"
            return ← cacheRet (.dataSome dp (← rConsumeDataRange fuel filler))
          else
            return ← cacheRet (.objectSome (← rConsumeObjProp propTerm) (← rConsumeClassExpr fuel filler))
        if let [(i, filler)] := ← rFindActiveBySP term owlAllValuesFrom then
          rMarkConsumed i
          let fillerIsData ← rLooksLikeDataRange filler
          if isDataProp || (!isObjProp && fillerIsData) then
            let .iri dp := propTerm | throw "data restriction requires named data property"
            return ← cacheRet (.dataAll dp (← rConsumeDataRange fuel filler))
          else
            return ← cacheRet (.objectAll (← rConsumeObjProp propTerm) (← rConsumeClassExpr fuel filler))
        if let [(i, val)] := ← rFindActiveBySP term owlHasValue then
          rMarkConsumed i
          match val with
          | .literal _ _ _ =>
            let .iri dp := propTerm | throw "DataHasValue requires named data property"
            match val.toOwlLiteral with
            | some lit => return ← cacheRet (.dataValue dp lit)
            | none => throw "invalid literal in DataHasValue"
          | _ =>
            return ← cacheRet (.objectValue (← rConsumeObjProp propTerm) (← match rTermToInd docId val with | .ok x => pure x | .error e => throw e))
        if let [(i, val)] := ← rFindActiveBySP term owlHasSelf then
          rMarkConsumed i
          match val with
          | .literal "true" _ _ => return ← cacheRet (.objectSelf (← rConsumeObjProp propTerm))
          | _ => throw "owl:hasSelf requires literal \"true\"^^xsd:boolean"
        for (cardPred, mkObj, mkData) in [
          (owlMinQualifiedCardinality, ClassExpr.objectMin, ClassExpr.dataMin),
          (owlMaxQualifiedCardinality, ClassExpr.objectMax, ClassExpr.dataMax),
          (owlQualifiedCardinality, ClassExpr.objectExact, ClassExpr.dataExact)
        ] do
          if let [(iCard, numTerm)] := ← rFindActiveBySP term cardPred then
            rMarkConsumed iCard
            let n ← match rParseNonNegInt numTerm with | .ok k => pure k | .error e => throw e
            if let [(iOnC, cTerm)] := ← rFindActiveBySP term owlOnClass then
              rMarkConsumed iOnC
              return ← cacheRet (mkObj n (← rConsumeObjProp propTerm) (← rConsumeClassExpr fuel cTerm))
            else if let [(iOnD, dTerm)] := ← rFindActiveBySP term owlOnDataRange then
              rMarkConsumed iOnD
              let .iri dp := propTerm | throw "qualified data cardinality requires named data property"
              return ← cacheRet (mkData n dp (← rConsumeDataRange fuel dTerm))
            else throw s!"qualified cardinality {cardPred} missing owl:onClass or owl:onDataRange"
        for (cardPred, mkObj, mkData) in [
          (owlMinCardinality, ClassExpr.objectMin, ClassExpr.dataMin),
          (owlMaxCardinality, ClassExpr.objectMax, ClassExpr.dataMax),
          (owlCardinality, ClassExpr.objectExact, ClassExpr.dataExact)
        ] do
          if let [(iCard, numTerm)] := ← rFindActiveBySP term cardPred then
            rMarkConsumed iCard
            let n ← match rParseNonNegInt numTerm with | .ok k => pure k | .error e => throw e
            if isDataProp then
              let .iri dp := propTerm | throw "data cardinality requires named data property"
              return ← cacheRet (mkData n dp (.datatype literalDatatype))
            else
              return ← cacheRet (mkObj n (← rConsumeObjProp propTerm) (.named thing))
        throw s!"unrecognized owl:Restriction on {repr propTerm}"
      if let [(i, inner)] := ← rFindActiveBySP term owlComplementOf then
        rMarkConsumed i
        return ← cacheRet (.complement (← rConsumeClassExpr fuel inner))
      if let [(i, listHead)] := ← rFindActiveBySP term owlIntersectionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let cs ← items.mapM (rConsumeClassExpr fuel)
        return ← cacheRet (ClassExpr.intersect cs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlUnionOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let cs ← items.mapM (rConsumeClassExpr fuel)
        return ← cacheRet (ClassExpr.unite cs)
      if let [(i, listHead)] := ← rFindActiveBySP term owlOneOf then
        rMarkConsumed i
        let items ← rConsumeRDFList listHead
        let inds ← items.mapM fun x => match rTermToInd docId x with | .ok a => pure a | .error e => throw e
        return ← cacheRet (.oneOf inds)
      throw s!"unrecognized blank-node class expression {repr term}"

private def rAddAxiom (ax : Axiom) : ResM Unit :=
  modify fun st => { st with axioms := st.axioms.push ax }

private def rAddAnnot (a : AnnotationAxiom) : ResM Unit :=
  modify fun st =>
    if st.keepAnnotations then { st with annotationAxioms := st.annotationAxioms.push a }
    else st

private def rAddDecl (kind : EntityKind) (iri : IRI) : ResM Unit :=
  modify fun st =>
    let { docId, keepAnnotations, triples, consumed, bySubject, declSets, bnodeClassCache,
          bnodeDataRangeCache, bnodeObjPropCache, ontologyHeaderTerm, ontologyIRI, versionIRI,
          imports, declarations, annotationAxioms, axioms, swrlVars, rules } := st
    let (declSets, declarations) := declSets.insertDecl kind iri declarations
    { docId, keepAnnotations, triples, consumed, bySubject, declSets, bnodeClassCache,
      bnodeDataRangeCache, bnodeObjPropCache, ontologyHeaderTerm, ontologyIRI, versionIRI,
      imports, declarations, annotationAxioms, axioms, swrlVars, rules }

private def rDecodeSWRLIArg (term : RDFTerm) : ResM SWRL.IArg := do
  let st ← get
  if st.swrlVars.contains term then
    match term with
    | .iri u => return .var u
    | .bnode b => return .var s!"urn:swrl:bnode:{st.docId}:{b}"
    | .literal _ _ _ => throw "SWRL variable cannot be a literal"
  else
    match term with
    | .iri u => if u.startsWith "urn:swrl" then return .var u else return .ind (.named u)
    | .bnode b => return .ind (.anonymous st.docId b)
    | .literal _ _ _ => throw "expected individual or SWRL variable, got literal"

private def rDecodeSWRLDArg (term : RDFTerm) : ResM SWRL.DArg := do
  let st ← get
  if st.swrlVars.contains term then
    match term with
    | .iri u => return .var u
    | .bnode b => return .var s!"urn:swrl:bnode:{st.docId}:{b}"
    | .literal _ _ _ => throw "SWRL variable cannot be a literal"
  else
    match term with
    | .iri u => return .var u
    | .bnode b => return .var s!"urn:swrl:bnode:{st.docId}:{b}"
    | .literal _ _ _ =>
      match term.toOwlLiteral with
      | some l => return .lit l
      | none => throw "invalid literal in SWRL data argument"

private def rConsumeSWRLAtom (fuel : Nat) (atomNode : RDFTerm) : ResM SWRL.SWRLAtom := do
  if let some iTy ← rHasType atomNode swrlClassAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlClassPredicate, ← rFindActiveBySP atomNode swrlArgument1 with
    | [(i1, clsTerm)], [(i2, a1Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .classAtom (← rConsumeClassExpr fuel clsTerm) (← rDecodeSWRLIArg a1Term)
    | _, _ => throw "malformed swrl:ClassAtom (requires swrl:classPredicate and swrl:argument1)"
  else if let some iTy ← rHasType atomNode swrlDataRangeAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlDataRange, ← rFindActiveBySP atomNode swrlArgument1 with
    | [(i1, drTerm)], [(i2, a1Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .dataRangeAtom (← rConsumeDataRange fuel drTerm) (← rDecodeSWRLDArg a1Term)
    | _, _ => throw "malformed swrl:DataRangeAtom (requires swrl:dataRange and swrl:argument1)"
  else if let some iTy ← rHasType atomNode swrlIndividualPropertyAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlPropertyPredicate, ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, pTerm)], [(i2, a1Term)], [(i3, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
      return .objectPropertyAtom (← rConsumeObjProp pTerm) (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLIArg a2Term)
    | _, _, _ => throw "malformed swrl:IndividualPropertyAtom"
  else if let some iTy ← rHasType atomNode swrlDatavaluedPropertyAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlPropertyPredicate, ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, .iri pIRI)], [(i2, a1Term)], [(i3, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
      return .dataPropertyAtom pIRI (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLDArg a2Term)
    | _, _, _ => throw "malformed swrl:DatavaluedPropertyAtom"
  else if let some iTy ← rHasType atomNode swrlSameIndividualAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, a1Term)], [(i2, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .sameIndividualAtom (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLIArg a2Term)
    | _, _ => throw "malformed swrl:SameIndividualAtom"
  else if let some iTy ← rHasType atomNode swrlDifferentIndividualsAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlArgument1, ← rFindActiveBySP atomNode swrlArgument2 with
    | [(i1, a1Term)], [(i2, a2Term)] =>
      rMarkConsumed i1; rMarkConsumed i2
      return .differentIndividualsAtom (← rDecodeSWRLIArg a1Term) (← rDecodeSWRLIArg a2Term)
    | _, _ => throw "malformed swrl:DifferentIndividualsAtom"
  else if let some iTy ← rHasType atomNode swrlBuiltinAtom then
    rMarkConsumed iTy
    match ← rFindActiveBySP atomNode swrlBuiltin, ← rFindActiveBySP atomNode swrlArguments with
    | [(i1, .iri bIRI)], [(i2, listHead)] =>
      rMarkConsumed i1; rMarkConsumed i2
      let items ← rConsumeRDFList listHead
      return .builtinAtom bIRI (← items.mapM rDecodeSWRLDArg)
    | _, _ => throw "malformed swrl:BuiltinAtom"
  else throw s!"unrecognized SWRL atom node {repr atomNode}"

private def isStructuralBNodeType (o : RDFTerm) : Bool :=
  o == .iri owlClass || o == .iri owlRestriction || o == .iri rdfsDatatype ||
  o == .iri owlObjectProperty || o == .iri owlDatatypeProperty || o == .iri (rdfNS ++ "List")

private def buildSubjectIndexFast (triples : Array RDFTriple) : Std.HashMap RDFTerm (Array Nat) := Id.run do
  let mut m : Std.HashMap RDFTerm (Array Nat) := Std.HashMap.emptyWithCapacity (triples.size / 2 + 1)
  for h : i in [0:triples.size] do
    let s := triples[i].subject
    m := m.alter s fun
      | some arr => some (arr.push i)
      | none => some #[i]
  return m

private def runResidualMapper (st0 : ResState) (strictUnconsumed : Bool) : Except String ResState := do
  let n := st0.triples.size
  let fuel := n + 32
  let action : ResM Unit := do
    -- Pass 1: Reification wrappers & any residual owl:Ontology headers
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType && (t.object == .iri owlAxiom || t.object == .iri owlAnnotation) then
        rMarkConsumed i
        for (j, _) in ← rFindActiveByS t.subject do rMarkConsumed j
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType && t.object == .iri owlOntology then
        let st ← get
        -- A referenced ontology (`owl:priorVersion` …) with no triples of its own is metadata.
        let refd := st.triples.any fun t' =>
          ontologyReferencePredicates.contains t'.predicate && t'.object == t.subject
        if refd && (← rFindActiveByS t.subject).all (·.2.predicate == rdfType) then
          rMarkConsumed i
          continue
        if st.ontologyHeaderTerm.isSome && st.ontologyHeaderTerm != some t.subject then
          -- A further header: merged as in `mapRDFGraph` (imports kept, annotations dropped).
          rMarkConsumed i
          for (j, obj) in ← rFindActiveBySP t.subject owlImports do
            let .iri impIRI := obj | throw "owl:imports must be an IRI"
            rMarkConsumed j
            modify fun s => { s with imports := s.imports.push impIRI }
          for (j, t') in ← rFindActiveByS t.subject do
            if t'.predicate != rdfType then rMarkConsumed j
          continue
        rMarkConsumed i
        modify fun s => { s with
          ontologyHeaderTerm := some t.subject
          ontologyIRI := match t.subject with | .iri u => some u | _ => s.ontologyIRI
        }
        for (j, obj) in ← rFindActiveBySP t.subject owlVersionIRI do
          let .iri vIRI := obj | throw "owl:versionIRI must be an IRI"
          rMarkConsumed j
          modify fun s => { s with versionIRI := some vIRI }
        for (j, obj) in ← rFindActiveBySP t.subject owlImports do
          let .iri impIRI := obj | throw "owl:imports must be an IRI"
          rMarkConsumed j
          modify fun s => { s with imports := s.imports.push impIRI }
    -- Pass 2: Residual explicit declarations & SWRL vars & header annotations
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType then
        if t.object == .iri swrlVariable then
          rMarkConsumed i
          modify fun s => { s with swrlVars := s.swrlVars.insert t.subject }
        else if let .iri iri := t.subject then
          if t.object == .iri owlClass then rMarkConsumed i; rAddDecl .cls iri
          else if t.object == .iri rdfsDatatype then rMarkConsumed i; rAddDecl .datatype iri
          else if t.object == .iri owlObjectProperty then rMarkConsumed i; rAddDecl .objectProperty iri
          else if t.object == .iri owlDatatypeProperty then rMarkConsumed i; rAddDecl .dataProperty iri
          else if t.object == .iri owlAnnotationProperty then rMarkConsumed i; rAddDecl .annotationProperty iri
          else if t.object == .iri owlNamedIndividual then rMarkConsumed i; rAddDecl .namedIndividual iri
    if let some hdrTerm := (← get).ontologyHeaderTerm then
      for (i, t) in ← rFindActiveByS hdrTerm do
        if t.predicate != rdfType then rMarkConsumed i
    -- Pass 2.5: SWRL rules
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate != rdfType || t.object != .iri swrlImp then continue
      rMarkConsumed i
      let impNode := t.subject
      match ← rFindActiveBySP impNode swrlBody, ← rFindActiveBySP impNode swrlHead with
      | [(ib, bodyHead)], [(ih, headHead)] =>
        rMarkConsumed ib; rMarkConsumed ih
        let st ← get
        for (ia, ta) in ← rFindActiveByS impNode do
          if rIsAnnotProp st ta.predicate || ta.predicate.startsWith swrlaNS ||
              isKnownMetadataVocab ta.predicate then
            rMarkConsumed ia
        let bodyTerms ← rConsumeRDFList bodyHead
        let headTerms ← rConsumeRDFList headHead
        let bodyAtoms ← bodyTerms.mapM (rConsumeSWRLAtom fuel)
        let headAtoms ← headTerms.mapM (rConsumeSWRLAtom fuel)
        modify fun s => { s with rules := s.rules.push { body := bodyAtoms, head := headAtoms } }
      | _, _ => throw "malformed swrl:Imp (requires swrl:body and swrl:head)"
    -- Pass 3: Compound blank-node axioms
    let docId := (← get).docId
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate != rdfType then continue
      if t.object == .iri owlAllDisjointClasses then
        rMarkConsumed i
        match ← rFindActiveBySP t.subject owlMembers with
        | [(im, head)] =>
          rMarkConsumed im
          let items ← rConsumeRDFList head
          rAddAxiom (.disjointClasses (← items.mapM (rConsumeClassExpr fuel)))
        | _ => throw "owl:AllDisjointClasses missing owl:members list"
      else if t.object == .iri owlAllDisjointProperties then
        rMarkConsumed i
        match ← rFindActiveBySP t.subject owlMembers with
        | [(im, head)] =>
          rMarkConsumed im
          let items ← rConsumeRDFList head
          let st ← get
          let isData := items.any fun x => match x with | .iri p => rIsDataProp st p | _ => false
          if isData then
            let ds ← items.mapM fun x => match x with | .iri p => pure p | _ => throw "expected data property IRI in AllDisjointProperties"
            rAddAxiom (.disjointDataProperties ds)
          else
            rAddAxiom (.disjointObjectProperties (← items.mapM rConsumeObjProp))
        | _ => throw "owl:AllDisjointProperties missing owl:members list"
      else if t.object == .iri owlAllDifferent then
        rMarkConsumed i
        let (im, head) ← match ← rFindActiveBySP t.subject owlMembers, ← rFindActiveBySP t.subject owlDistinctMembers with
          | [(im, h)], [] => pure (im, h)
          | [], [(im, h)] => pure (im, h)
          | _, _ => throw "owl:AllDifferent requires owl:members or owl:distinctMembers list"
        rMarkConsumed im
        let items ← rConsumeRDFList head
        let inds ← items.mapM fun x => match rTermToInd docId x with | .ok a => pure a | .error e => throw e
        rAddAxiom (.differentIndividuals inds)
      else if t.object == .iri owlNegativePropertyAssertion then
        rMarkConsumed i
        match ← rFindActiveBySP t.subject owlSourceIndividual,
              ← rFindActiveBySP t.subject owlAssertionProperty,
              ← rFindActiveBySP t.subject owlTargetIndividual,
              ← rFindActiveBySP t.subject owlTargetValue with
        | [(i1, sTerm)], [(i2, pTerm)], [(i3, oTerm)], [] =>
          rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
          let sInd ← match rTermToInd docId sTerm with | .ok a => pure a | .error e => throw e
          let oInd ← match rTermToInd docId oTerm with | .ok a => pure a | .error e => throw e
          rAddAxiom (.negativeObjectAssertion (← rConsumeObjProp pTerm) sInd oInd)
        | [(i1, sTerm)], [(i2, .iri dp)], [], [(i3, vTerm)] =>
          rMarkConsumed i1; rMarkConsumed i2; rMarkConsumed i3
          let sInd ← match rTermToInd docId sTerm with | .ok a => pure a | .error e => throw e
          let lit ← match vTerm.toOwlLiteral with | some l => pure l | none => throw "expected literal in owl:targetValue"
          rAddAxiom (.negativeDataAssertion dp sInd lit)
        | _, _, _, _ => throw "malformed owl:NegativePropertyAssertion"
    -- Pass 4: Single-triple TBox/RBox axioms
    let keepAnn := (← get).keepAnnotations
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == rdfType then
        if t.object == .iri owlFunctionalProperty then
          rMarkConsumed i
          match t.subject with
          | .iri p =>
            if rIsDataProp (← get) p then rAddAxiom (.functionalDataProperty p)
            else rAddAxiom (.functionalObjectProperty (.named p))
          | _ => rAddAxiom (.functionalObjectProperty (← rConsumeObjProp t.subject))
          continue
        else if t.object == .iri owlInverseFunctionalProperty then
          rMarkConsumed i; rAddAxiom (.inverseFunctionalObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlReflexiveProperty then
          rMarkConsumed i; rAddAxiom (.reflexiveObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlIrreflexiveProperty then
          rMarkConsumed i; rAddAxiom (.irreflexiveObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlSymmetricProperty then
          rMarkConsumed i; rAddAxiom (.symmetricObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlAsymmetricProperty then
          rMarkConsumed i; rAddAxiom (.asymmetricObjectProperty (← rConsumeObjProp t.subject)); continue
        else if t.object == .iri owlTransitiveProperty then
          rMarkConsumed i; rAddAxiom (.transitiveObjectProperty (← rConsumeObjProp t.subject)); continue
      if t.predicate == rdfsSubClassOf then
        rMarkConsumed i
        rAddAxiom (.subClassOf (← rConsumeClassExpr fuel t.subject) (← rConsumeClassExpr fuel t.object))
      else if t.predicate == owlEquivalentClass then
        rMarkConsumed i
        match t.subject with
        | .iri dtIRI =>
          if rIsDatatype (← get) dtIRI && !rIsClass (← get) dtIRI then
            rAddAxiom (.datatypeDefinition dtIRI (← rConsumeDataRange fuel t.object))
          else
            rAddAxiom (.equivalentClasses [.named dtIRI, ← rConsumeClassExpr fuel t.object])
        | _ =>
          rAddAxiom (.equivalentClasses [← rConsumeClassExpr fuel t.subject, ← rConsumeClassExpr fuel t.object])
      else if t.predicate == owlDisjointWith then
        rMarkConsumed i
        rAddAxiom (.disjointClasses [← rConsumeClassExpr fuel t.subject, ← rConsumeClassExpr fuel t.object])
      else if t.predicate == owlDisjointUnionOf then
        let .iri hIRI := t.subject | throw "owl:disjointUnionOf subject must be a named class IRI"
        rMarkConsumed i
        let items ← rConsumeRDFList t.object
        rAddAxiom (.disjointUnion hIRI (← items.mapM (rConsumeClassExpr fuel)))
      else if t.predicate == owlPropertyChainAxiom then
        rMarkConsumed i
        let sup ← rConsumeObjProp t.subject
        let items ← rConsumeRDFList t.object
        rAddAxiom (.subObjectPropertyChain (← items.mapM rConsumeObjProp) sup)
      else if t.predicate == rdfsSubPropertyOf then
        rMarkConsumed i
        match t.subject, t.object with
        | .iri p, .iri q =>
          if rIsAnnotProp (← get) p || rIsAnnotProp (← get) q then rAddAnnot (.subProperty p q)
          else if rIsDataProp (← get) p || rIsDataProp (← get) q then rAddAxiom (.subDataProperty p q)
          else rAddAxiom (.subObjectProperty (.named p) (.named q))
        | _, _ => rAddAxiom (.subObjectProperty (← rConsumeObjProp t.subject) (← rConsumeObjProp t.object))
      else if t.predicate == owlEquivalentProperty then
        rMarkConsumed i
        match t.subject, t.object with
        | .iri p, .iri q =>
          if rIsDataProp (← get) p || rIsDataProp (← get) q then rAddAxiom (.equivalentDataProperties [p, q])
          else rAddAxiom (.equivalentObjectProperties [.named p, .named q])
        | _, _ => rAddAxiom (.equivalentObjectProperties [← rConsumeObjProp t.subject, ← rConsumeObjProp t.object])
      else if t.predicate == owlPropertyDisjointWith then
        rMarkConsumed i
        match t.subject, t.object with
        | .iri p, .iri q =>
          if rIsDataProp (← get) p || rIsDataProp (← get) q then rAddAxiom (.disjointDataProperties [p, q])
          else rAddAxiom (.disjointObjectProperties [.named p, .named q])
        | _, _ => rAddAxiom (.disjointObjectProperties [← rConsumeObjProp t.subject, ← rConsumeObjProp t.object])
      else if t.predicate == owlInverseOf then
        if let .iri r := t.subject then
          rMarkConsumed i
          rAddAxiom (.inverseObjectProperties (.named r) (← rConsumeObjProp t.object))
        else
          -- Two `owl:inverseOf` triples on one blank node: an inverse expression and the
          -- axiom it is the first argument of (as in `OWLMapping.mapRDFGraph`).
          let invs ← rFindActiveBySP t.subject owlInverseOf
          if invs.length == 2 then
            match invs.find? (fun (_, o) => o matches .iri _) with
            | some (ie, .iri p) =>
              match invs.find? (fun (j, _) => j != ie) with
              | some (ia, o) =>
                rMarkConsumed ie
                rMarkConsumed ia
                if let some iTy ← rHasType t.subject owlObjectProperty then rMarkConsumed iTy
                rAddAxiom (.inverseObjectProperties (.inverse p) (← rConsumeObjProp o))
              | none => pure ()
            | _ => pure ()
      else if t.predicate == rdfsDomain then
        rMarkConsumed i
        match t.subject with
        | .iri p =>
          if rIsAnnotProp (← get) p then
            let .iri dom := t.object | throw "AnnotationPropertyDomain requires an IRI"
            rAddAnnot (.domain p dom)
          else if rIsDataProp (← get) p then
            rAddAxiom (.dataPropertyDomain p (← rConsumeClassExpr fuel t.object))
          else
            rAddAxiom (.objectPropertyDomain (.named p) (← rConsumeClassExpr fuel t.object))
        | _ => rAddAxiom (.objectPropertyDomain (← rConsumeObjProp t.subject) (← rConsumeClassExpr fuel t.object))
      else if t.predicate == rdfsRange then
        rMarkConsumed i
        match t.subject with
        | .iri p =>
          if rIsAnnotProp (← get) p then
            let .iri rng := t.object | throw "AnnotationPropertyRange requires an IRI"
            rAddAnnot (.range p rng)
          else if rIsDataProp (← get) p then
            rAddAxiom (.dataPropertyRange p (← rConsumeDataRange fuel t.object))
          else
            let objIsData ← rLooksLikeDataRange t.object
            if !rIsObjProp (← get) p && objIsData then
              rAddAxiom (.dataPropertyRange p (← rConsumeDataRange fuel t.object))
            else
              rAddAxiom (.objectPropertyRange (.named p) (← rConsumeClassExpr fuel t.object))
        | _ => rAddAxiom (.objectPropertyRange (← rConsumeObjProp t.subject) (← rConsumeClassExpr fuel t.object))
      else if t.predicate == owlIntersectionOf || t.predicate == owlUnionOf ||
          t.predicate == owlComplementOf || t.predicate == owlOneOf then
        -- A boolean or enumeration on a named class defines it (OWL 1 RDF syntax), as in
        -- `OWLMapping.consumeNamedClassBody`.
        if let .iri c := t.subject then
          if !(rIsDatatype (← get) c && !rIsClass (← get) c) then
            rMarkConsumed i
            let body ← if t.predicate == owlComplementOf then
                pure (ClassExpr.complement (← rConsumeClassExpr fuel t.object))
              else do
                let items ← rConsumeRDFList t.object
                if t.predicate == owlIntersectionOf then
                  pure (ClassExpr.intersect (← items.mapM (rConsumeClassExpr fuel)))
                else if t.predicate == owlUnionOf then
                  pure (ClassExpr.unite (← items.mapM (rConsumeClassExpr fuel)))
                else
                  pure (ClassExpr.oneOf (← items.mapM fun x =>
                    match rTermToInd docId x with | .ok a => pure a | .error e => throw e))
            rAddAxiom (.equivalentClasses [.named c, body])
      else if t.predicate == owlHasKey then
        rMarkConsumed i
        let dom ← rConsumeClassExpr fuel t.subject
        let items ← rConsumeRDFList t.object
        let mut os : List ObjectProperty := []
        let mut ds : List IRI := []
        for item in items do
          match item with
          | .iri p => if rIsDataProp (← get) p then ds := p :: ds else os := .named p :: os
          | _ => os := (← rConsumeObjProp item) :: os
        rAddAxiom (.hasKey dom os.reverse ds.reverse)
    -- Pass 5: ABox & Annotation assertions
    for i in [0:n] do
      if ← rIsConsumed i then continue
      let t := (← get).triples[i]!
      if t.predicate == owlSameAs then
        rMarkConsumed i
        let a ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        let b ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
        rAddAxiom (.sameIndividuals [a, b])
      else if t.predicate == owlDifferentFrom then
        rMarkConsumed i
        let a ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        let b ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
        rAddAxiom (.differentIndividuals [a, b])
      else if t.predicate == rdfType then
        match t.subject with
        | .bnode _ => if isStructuralBNodeType t.object then continue
        | _ => pure ()
        rMarkConsumed i
        let ind ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        rAddAxiom (.classAssertion (← rConsumeClassExpr fuel t.object) ind)
      else if rIsAnnotProp (← get) t.predicate then
        rMarkConsumed i
        if keepAnn then
          let subj ← match rTermToAnnotSubj docId t.subject with | .ok x => pure x | .error e => throw e
          let val ← match rTermToAnnotVal docId t.object with | .ok x => pure x | .error e => throw e
          rAddAnnot (.assertion t.predicate subj val)
      else if rIsDataProp (← get) t.predicate then
        rMarkConsumed i
        let ind ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        match t.object with
        | .literal _ _ _ =>
          let lit ← match t.object.toOwlLiteral with
            | some l => pure l
            | none => throw s!"data property assertion '{t.predicate}' requires literal object"
          rAddAxiom (.dataAssertion t.predicate ind lit)
        | _ =>
          -- A declared data property used with an IRI/blank-node value (e.g. `qudt:dbpediaMatch`) is
          -- read as an object property assertion on the same IRI (sound punning: separate maps).
          let oInd ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
          rAddAxiom (.objectAssertion (.named t.predicate) ind oInd)
      else if rIsObjProp (← get) t.predicate then
        rMarkConsumed i
        let sInd ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        match t.object with
        | .literal _ _ _ =>
          -- Lax mode: a declared object property used with a literal value (e.g. `qudt:value`)
          -- is read as a data property assertion on the same IRI, as the OWL API does. Object
          -- and data property names are interpreted by separate maps, so this punning is sound.
          if strictUnconsumed then
            throw s!"object property '{t.predicate}' used with a literal object"
          let lit ← match t.object.toOwlLiteral with | some l => pure l | none => throw "invalid literal"
          rAddAxiom (.dataAssertion t.predicate sInd lit)
        | _ =>
          let oInd ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
          rAddAxiom (.objectAssertion (.named t.predicate) sInd oInd)
      else if isKnownMetadataVocab t.predicate then
        rMarkConsumed i
        if keepAnn then
          let subj ← match rTermToAnnotSubj docId t.subject with | .ok x => pure x | .error e => throw e
          let val ← match rTermToAnnotVal docId t.object with | .ok x => pure x | .error e => throw e
          rAddAnnot (.assertion t.predicate subj val)
      else if !WellFormed.isReservedPrefix t.predicate then
        rMarkConsumed i
        let sInd ← match rTermToInd docId t.subject with | .ok x => pure x | .error e => throw e
        match t.object with
        | .literal _ _ _ =>
          let lit ← match t.object.toOwlLiteral with | some l => pure l | none => throw "invalid literal"
          rAddAxiom (.dataAssertion t.predicate sInd lit)
        | _ =>
          let oInd ← match rTermToInd docId t.object with | .ok x => pure x | .error e => throw e
          rAddAxiom (.objectAssertion (.named t.predicate) sInd oInd)
    if strictUnconsumed then
      let st ← get
      for i in [0:n] do
        if !st.consumed.getD i true then
          let t := st.triples[i]!
          throw s!"unconsumed RDF triple in OWL 2 DL mapping: ({repr t.subject}, {t.predicate}, {repr t.object})"
  let ((), stFinal) ← action.run st0
  return stFinal

/-! ### 15. Public Streaming Entry Points & Import-Closure Resolver -/

private structure StreamedRDFDoc where
  docId : String
  rawInput : String
  keepAnnotations : Bool
  prefixes : PrefixMap
  ontologyHeaderTerm : Option RDFTerm
  ontologyIRI : Option IRI
  versionIRI : Option IRI
  imports : List IRI
  declarations : Array EntityDecl
  declSets : DeclSets
  usedAsObjProp : Std.HashSet IRI
  directAxioms : Array Axiom
  directAnnots : Array AnnotationAxiom
  residualTriples : Array RDFTriple
  needsFallback : Bool

/-- Fast, exact depth-0 byte scanner over `<rdf:RDF>` children. Returns
    `(splitPositions, bodyEnd)` where every position in `splitPositions` sits strictly
    between top-level child elements (immediately after `/>` or `</tag>` at `depth == 0`),
    and `bodyEnd` is the start of `</rdf:RDF>`. Returns `none` on any malformed markup. -/
private partial def scanRDFXMLBoundaries (s : String) (bodyStart chunkBytes : Nat) :
    Option (Array Nat × Nat) :=
  let len := s.utf8ByteSize
  let hlen : len ≤ s.utf8ByteSize := Nat.le_refl _
  let bAt (p : Nat) (hp : p < len) : UInt8 :=
    s.getUTF8Byte ⟨p⟩ (Nat.lt_of_lt_of_le hp hlen)
  let rec skipQuoted (q : UInt8) (p : Nat) : Option Nat :=
    if hp : p < len then
      if bAt p hp == q then some (p + 1)
      else skipQuoted q (p + 1)
    else none
  let rec skipTag (p : Nat) : Option (Nat × Bool) :=
    if hp : p < len then
      let b := bAt p hp
      if b == 0x3E then -- '>'
        some (p + 1, false)
      else if b == 0x2F then -- '/'
        if hp1 : p + 1 < len then
          if bAt (p + 1) hp1 == 0x3E then some (p + 2, true)
          else skipTag (p + 1)
        else none
      else if b == 0x22 || b == 0x27 then
        match skipQuoted b (p + 1) with
        | some p' => skipTag p'
        | none => none
      else skipTag (p + 1)
    else none
  let rec skipComment (p : Nat) : Option Nat :=
    if hp : p + 2 < len then
      if bAt p (by omega) == 0x2D && bAt (p + 1) (by omega) == 0x2D && bAt (p + 2) hp == 0x3E then
        some (p + 3)
      else skipComment (p + 1)
    else none
  let rec skipPI (p : Nat) : Option Nat :=
    if hp : p + 1 < len then
      if bAt p (by omega) == 0x3F && bAt (p + 1) hp == 0x3E then
        some (p + 2)
      else skipPI (p + 1)
    else none
  let rec skipCDATA (p : Nat) : Option Nat :=
    if hp : p + 2 < len then
      if bAt p (by omega) == 0x5D && bAt (p + 1) (by omega) == 0x5D && bAt (p + 2) hp == 0x3E then
        some (p + 3)
      else skipCDATA (p + 1)
    else none
  let rec skipToNextLt (p : Nat) : Nat :=
    if hp : p < len then
      if bAt p hp == 0x3C then p else skipToNextLt (p + 1)
    else p
  let rec go (p depth nextTarget : Nat) (splits : Array Nat) : Option (Array Nat × Nat) :=
    let p := skipToNextLt p
    if _hp : p < len then
      if hp1 : p + 1 < len then
        let b1 := bAt (p + 1) hp1
        if b1 == 0x2F then -- '</'
          match skipTag (p + 2) with
          | none => none
          | some (p', _) =>
            if depth == 0 then
              some (splits, p)
            else
              let d' := depth - 1
              if d' == 0 && p' >= nextTarget then
                go p' d' (p' + chunkBytes) (splits.push p')
              else
                go p' d' nextTarget splits
        else if b1 == 0x21 then -- '<!'
          if hp3 : p + 3 < len then
            if bAt (p + 2) (by omega) == 0x2D && bAt (p + 3) hp3 == 0x2D then
              match skipComment (p + 4) with
              | some p' => go p' depth nextTarget splits
              | none => none
            else if p + 9 <= len && bytesEqLit s p "<![CDATA[" then
              match skipCDATA (p + 9) with
              | some p' => go p' depth nextTarget splits
              | none => none
            else none
          else none
        else if b1 == 0x3F then -- '<?'
          match skipPI (p + 2) with
          | some p' => go p' depth nextTarget splits
          | none => none
        else
          match skipTag (p + 1) with
          | none => none
          | some (p', selfClose) =>
            let d' := if selfClose then depth else depth + 1
            if d' == 0 && p' >= nextTarget then
              go p' d' (p' + chunkBytes) (splits.push p')
            else
              go p' d' nextTarget splits
      else none
    else none
  go bodyStart 0 (bodyStart + chunkBytes) #[]

/-- Parse a top-level slice `[lo, hi)` of `<rdf:RDF>` children into a strictly thread-local
    `StreamState` (private extracted `chunkSrc` and fresh declaration/cache maps so zero
    multi-threaded refcount ping-pong happens inside `StreamM`). -/
private def parseRDFXMLBodyChunk (input docId : String) (totalLen : Nat) (keepAnnotations : Bool)
    (rootScope : NsScope) (seedDeclList : Array EntityDecl) (seedUsedObjList : Array IRI)
    (chunkIdx lo hi : Nat) : Except String StreamState :=
  let stride : Nat := 1000000000
  let baseBNode := chunkIdx * stride
  let bnodeLimit := (chunkIdx + 1) * stride
  let chunkSrc := String.Pos.Raw.extract input ⟨lo⟩ ⟨hi⟩
  let chunkLen := chunkSrc.utf8ByteSize
  let localDecls : DeclSets := Id.run do
    let mut ds : DeclSets := {}
    for d in seedDeclList do
      ds := match d.kind with
        | .cls => { ds with classes := ds.classes.insert d.iri }
        | .datatype => { ds with datatypes := ds.datatypes.insert d.iri }
        | .objectProperty => { ds with objProps := ds.objProps.insert d.iri }
        | .dataProperty => { ds with dataProps := ds.dataProps.insert d.iri }
        | .annotationProperty => { ds with annotProps := ds.annotProps.insert d.iri }
        | .namedIndividual => { ds with namedInds := ds.namedInds.insert d.iri }
    return ds
  let localUsedObj : Std.HashSet IRI := Id.run do
    let mut uo : Std.HashSet IRI := {}
    for r in seedUsedObjList do
      uo := uo.insert r
    return uo
  -- Clone rootScope's tiny nsMap so every worker has strictly RC = 1 maps.
  let localRootScope : NsScope := {
    nsMap := rootScope.nsMap.fold (init := {}) fun m k v => m.insert k v
    defaultNS := rootScope.defaultNS
    base := rootScope.base
    lang := rootScope.lang
  }
  let initSt : StreamState := {
    src := chunkSrc
    len := chunkLen
    pos := 0
    docId := docId
    keepAnnotations := keepAnnotations
    entityBudget := entityExpansionBudget totalLen
    iriBudget := iriExpansionBudget totalLen
    declSets := localDecls
    usedAsObjProp := localUsedObj
    nextBNode := baseBNode
  }
  let action : StreamM Unit := do
    while true do
      skipWS
      let st ← get
      if st.pos >= chunkLen then break
      if byteAt chunkSrc st.pos != 0x3C then
        throw "unexpected text between RDF/XML top-level elements"
      if bytesEqLit chunkSrc st.pos "<!--" then
        skipComment
      else if bytesEqLit chunkSrc st.pos "<?" then
        skipPI
      else if bytesEqLit chunkSrc st.pos "</" then
        break
      else
        streamTopLevelNode localRootScope
        let st' ← get
        if st'.nextBNode ≥ bnodeLimit then
          throw "blank node stride exceeded"
  match action.run initSt with
  | .ok ((), st) => .ok st
  | .error e => .error e

private def streamRDFXMLDocSeq (rootScope : NsScope) (ts te : Nat) (initSt : StreamState) :
    Except String StreamState := do
  let action : StreamM Unit := do
    while true do
      if ← skipToNextTagOrClose ts te then break
      streamTopLevelNode rootScope
    skipProlog
  let ((), st) ← action.run initSt
  return st

private def streamRDFXMLDoc (docId : String) (input : String) (keepAnnotations : Bool)
    (numWorkers : Nat := 4) : Except String StreamedRDFDoc := do
  let len := input.utf8ByteSize
  let startPos :=
    if len >= 3 && byteAt input 0 == 0xEF && byteAt input 1 == 0xBB && byteAt input 2 == 0xBF then 3
    else 0
  let initSt : StreamState := {
    src := input
    len := len
    pos := startPos
    docId := docId
    keepAnnotations := keepAnnotations
    entityBudget := entityExpansionBudget len
    iriBudget := iriExpansionBudget len
  }
  let hdrAction : StreamM (NsScope × Nat × Nat × Bool × Bool) := do
    skipProlog
    let st1 ← get
    let rootStart := st1.pos
    if rootStart >= len || byteAt input rootStart != 0x3C then
      throw "RDF/XML root must be an XML element"
    set { st1 with pos := rootStart + 1 }
    let (ts, te) ← scanNameRange
    let (rawAttrs, selfClose) ← scanAttrs
    let (rootScope, _) ← updateScope defaultNsScope rawAttrs
    let (_, rootKind) ← resolveElemTag rootScope ts te
    if rootKind == .rdfRDF then
      return (rootScope, ts, te, selfClose, true)
    else
      modify fun s => { s with pos := rootStart, elemCache := {}, attrCache := {} }
      return (defaultNsScope, ts, te, selfClose, false)
  let ((rootScope, ts, te, selfClose, isRdfRoot), stHdr) ← hdrAction.run initSt
  let st : StreamState ←
    if !isRdfRoot then
      let act : StreamM Unit := do
        streamTopLevelNode defaultNsScope
        skipProlog
      let ((), stEnd) ← act.run stHdr
      pure stEnd
    else if selfClose then
      let act : StreamM Unit := skipProlog
      let ((), stEnd) ← act.run stHdr
      pure stEnd
    else if numWorkers ≤ 1 || len < 512000 || !stHdr.entities.isEmpty then
      streamRDFXMLDocSeq rootScope ts te stHdr
    else
      -- Pre-parse the leading declaration preamble sequentially (typically ~10–64 KB)
      -- so parallel chunks inherit header/property declarations and avoid residual triples.
      let preambleEnd := min len (stHdr.pos + 65536)
      let preAct : StreamM Bool := do
        while true do
          if ← skipToNextTagOrClose ts te then return true
          let stp ← get
          if stp.pos >= preambleEnd then return false
          if stp.sawNonHeaderNode && bytesEqLit input stp.pos "<owl:Class " then
            return false
          streamTopLevelNode rootScope
        return false
      let (reachedEnd, stPre) ← preAct.run stHdr
      if reachedEnd then
        let act : StreamM Unit := skipProlog
        let ((), stEnd) ← act.run stPre
        pure stEnd
      else if stPre.needsFallback || stPre.pos + 256000 ≥ len then
        streamRDFXMLDocSeq rootScope ts te stPre
      else
        let workers := min numWorkers 16
        let remain := len - stPre.pos
        let chunkBytes := max 262144 ((remain + workers - 1) / workers)
        match scanRDFXMLBoundaries input stPre.pos chunkBytes with
        | none =>
          streamRDFXMLDocSeq rootScope ts te stPre
        | some (splits, bodyEnd) =>
          if splits.isEmpty then
            streamRDFXMLDocSeq rootScope ts te stPre
          else
            let bounds := #[stPre.pos] ++ splits ++ #[bodyEnd]
            let nChunks := bounds.size - 1
            let seedDeclList := stPre.declarations
            let seedUsedObjList := stPre.usedAsObjProp.toArray
            let tasks : Array (Task (Except String StreamState)) :=
              (Array.range nChunks).map fun ci =>
                let lo := bounds[ci]!
                let hi := bounds[ci + 1]!
                Task.spawn fun () =>
                  parseRDFXMLBodyChunk input docId len keepAnnotations rootScope
                    seedDeclList seedUsedObjList (ci + 1) lo hi
            let mut merged := stPre
            let mut ok := true
            let mut usedIDs := stPre.usedIDs
            let mut usedEntityBudget := entityExpansionBudget len - stPre.entityBudget
            let mut usedIRIBudget := iriExpansionBudget len - stPre.iriBudget
            let maxEntityBudget := entityExpansionBudget len
            let maxIRIBudget := iriExpansionBudget len
            for t in tasks do
              match t.get with
              | .error _ =>
                ok := false
              | .ok cst =>
                usedEntityBudget := usedEntityBudget + (maxEntityBudget - cst.entityBudget)
                usedIRIBudget := usedIRIBudget + (maxIRIBudget - cst.iriBudget)
                if cst.headerCount > 0 || cst.needsFallback ||
                   usedEntityBudget > maxEntityBudget || usedIRIBudget > maxIRIBudget then
                  merged := { merged with needsFallback := true }
                for (idIri, idPos) in cst.usedIDs do
                  if usedIDs.contains idIri then
                    ok := false
                  else
                    usedIDs := usedIDs.insert idIri idPos
                if !cst.prefixes.isEmpty then
                  merged := { merged with prefixes := merged.prefixes ++ cst.prefixes }
                if !cst.declarations.isEmpty then
                  let mut ds := merged.declSets
                  let mut decls := merged.declarations
                  for d in cst.declarations do
                    let (ds', decls') := ds.insertDecl d.kind d.iri decls
                    ds := ds'; decls := decls'
                  merged := { merged with declSets := ds, declarations := decls }
                if !cst.usedAsObjProp.isEmpty then
                  let mut uo := merged.usedAsObjProp
                  for r in cst.usedAsObjProp do
                    uo := uo.insert r
                  merged := { merged with usedAsObjProp := uo }
                if !cst.directAxioms.isEmpty then
                  merged := { merged with directAxioms := merged.directAxioms ++ cst.directAxioms }
                if !cst.directAnnots.isEmpty then
                  merged := { merged with directAnnots := merged.directAnnots ++ cst.directAnnots }
                if !cst.residualTriples.isEmpty then
                  merged := { merged with residualTriples := merged.residualTriples ++ cst.residualTriples }
            if !ok then
              -- Fall back to exact sequential parse to preserve error messages & §7.2.21 semantics.
              streamRDFXMLDocSeq rootScope ts te stPre
            else
              let tailAct : StreamM Unit := do
                set { merged with pos := bodyEnd, usedIDs := usedIDs }
                expectCloseTag ts te
                skipProlog
              let ((), stEnd) ← tailAct.run merged
              pure stEnd
  -- Also scan residualTriples for any header/decl info needed for Phase 1 AllDecl(G)
  let { prefixes, ontologyHeaderTerm, ontologyIRI, versionIRI, imports, declarations,
        declSets, usedAsObjProp, directAxioms, directAnnots, residualTriples, needsFallback, .. } := st
  let mut hdrTerm := ontologyHeaderTerm
  let mut ontIRI := ontologyIRI
  let mut verIRI := versionIRI
  let mut imps := imports
  let mut decls := declarations
  let mut ds := declSets
  if !residualTriples.isEmpty then
    let referenced : Std.HashSet RDFTerm := residualTriples.foldl (init := {}) fun acc t =>
      if ontologyReferencePredicates.contains t.predicate then acc.insert t.object else acc
    for t in residualTriples do
      if t.predicate == rdfType then
        if t.object == .iri owlOntology then
          -- A referenced ontology (`owl:priorVersion` …) does not name this document.
          if !referenced.contains t.subject || hdrTerm.isNone then
            hdrTerm := some t.subject
            if let .iri i := t.subject then ontIRI := some i
        else if let .iri i := t.subject then
          let dk? : Option EntityKind :=
            if t.object == .iri owlClass then some .cls
            else if t.object == .iri rdfsDatatype then some .datatype
            else if t.object == .iri owlObjectProperty then some .objectProperty
            else if t.object == .iri owlDatatypeProperty then some .dataProperty
            else if t.object == .iri owlAnnotationProperty then some .annotationProperty
            else if t.object == .iri owlNamedIndividual then some .namedIndividual
            else none
          if let some dk := dk? then
            let (ds', decls') := ds.insertDecl dk i decls
            ds := ds'
            decls := decls'
    if let some ht := hdrTerm then
      for t in residualTriples do
        if t.subject == ht then
          if t.predicate == owlVersionIRI then
            if let .iri v := t.object then verIRI := some v
          else if t.predicate == owlImports then
            if let .iri imp := t.object then imps := imps.push imp
  return {
    docId := docId
    rawInput := input
    keepAnnotations := keepAnnotations
    prefixes := prefixes.toList ++ [
      ("owl", owlNS), ("rdf", rdfNS), ("rdfs", rdfsNS), ("xsd", xsdNS)
    ]
    ontologyHeaderTerm := hdrTerm
    ontologyIRI := ontIRI
    versionIRI := verIRI
    imports := imps.toList
    declarations := decls
    declSets := ds
    usedAsObjProp := usedAsObjProp
    directAxioms := directAxioms
    directAnnots := directAnnots
    residualTriples := residualTriples
    needsFallback := needsFallback
  }

private def finalizeStreamedDoc (doc : StreamedRDFDoc) (strictRDF : Bool)
    (closureDecls : List EntityDecl) : Except String ParsedDocument := do
  -- Check if any imported DataProperty collides with an ObjectProperty used directly
  let mut needFb := doc.needsFallback
  if !needFb && !doc.usedAsObjProp.isEmpty then
    for d in closureDecls do
      if d.kind == .dataProperty && doc.usedAsObjProp.contains d.iri then
        needFb := true; break
  if needFb then
    let g ← XML.parseRDFXML doc.rawInput
    return ← mapRDFGraph doc.docId g strictRDF closureDecls
  if doc.residualTriples.isEmpty then
    return {
      prefixes := doc.prefixes
      ontologyIRI := doc.ontologyIRI
      versionIRI := doc.versionIRI
      imports := doc.imports
      declarations := doc.declarations.toList
      annotationAxioms := doc.directAnnots.toList
      ontology := doc.directAxioms.toList
      rules := []
    }
  -- Seed DeclSets with closureDecls (without adding imported decls to this doc's declarations list)
  let mut ds := doc.declSets
  for d in closureDecls do
    ds := match d.kind with
      | .cls => { ds with classes := ds.classes.insert d.iri }
      | .datatype => { ds with datatypes := ds.datatypes.insert d.iri }
      | .objectProperty => { ds with objProps := ds.objProps.insert d.iri }
      | .dataProperty => { ds with dataProps := ds.dataProps.insert d.iri }
      | .annotationProperty => { ds with annotProps := ds.annotProps.insert d.iri }
      | .namedIndividual => { ds with namedInds := ds.namedInds.insert d.iri }
  let resInit : ResState := {
    docId := doc.docId
    keepAnnotations := doc.keepAnnotations
    triples := doc.residualTriples
    consumed := Array.replicate doc.residualTriples.size false
    bySubject := buildSubjectIndexFast doc.residualTriples
    declSets := ds
    ontologyHeaderTerm := doc.ontologyHeaderTerm
    ontologyIRI := doc.ontologyIRI
    versionIRI := doc.versionIRI
    imports := doc.imports.toArray
    declarations := doc.declarations
    annotationAxioms := doc.directAnnots
    axioms := doc.directAxioms
  }
  let res ← runResidualMapper resInit strictRDF
  return {
    prefixes := doc.prefixes
    ontologyIRI := res.ontologyIRI
    versionIRI := res.versionIRI
    imports := res.imports.toList
    declarations := res.declarations.toList
    annotationAxioms := res.annotationAxioms.toList
    ontology := res.axioms.toList
    rules := res.rules.toList
    unmappedTriples := res.consumed.foldl (fun n c => if c then n else n + 1) 0
  }

/-- Stream-parse a single W3C RDF/XML document directly to `ParsedDocument`. -/
def parseRDFXMLStreaming (docId : String) (input : String)
    (strictRDF : Bool := true) (keepAnnotations : Bool := true)
    (importedDecls : List EntityDecl := []) : Except String ParsedDocument := do
  let streamed ← streamRDFXMLDoc docId input keepAnnotations
  finalizeStreamedDoc streamed strictRDF importedDecls

/-- Auto-detect and fast-parse a single OWL 2 document (FSS, RDF/XML, or Turtle). -/
def parseDocumentAutoFastWithId (docId : String) (input : String)
    (strictRDF : Bool := true) (keepAnnotations : Bool := true) :
    Except String ParsedDocument := do
  match detectSyntaxFast input with
  | .fss => FunctionalSyntaxFast.parseDocumentWithId docId input
  | .rdfxml => parseRDFXMLStreaming docId input strictRDF keepAnnotations
  | .turtle =>
    let g ← TurtleFast.parseTurtle input
    mapRDFGraph docId g strictRDF

def parseDocumentAutoFast (input : String) (strictRDF : Bool := true)
    (keepAnnotations : Bool := true) : Except String ParsedDocument :=
  parseDocumentAutoFastWithId "doc:0" input strictRDF keepAnnotations

private inductive FastRawDoc where
  | fss (doc : ParsedDocument)
  | rdfxml (doc : StreamedRDFDoc)
  | turtle (docId : String) (g : RDFGraph)
      (ontologyIRI : Option IRI) (versionIRI : Option IRI)
      (imports : List IRI) (decls : List EntityDecl)

private def scanTurtleHeaderAndDecls (g : RDFGraph) :
    Option IRI × Option IRI × List IRI × List EntityDecl := Id.run do
  let mut hdrTerm : Option RDFTerm := none
  let mut ontIRI : Option IRI := none
  let mut verIRI : Option IRI := none
  let mut imps : List IRI := []
  let mut decls : List EntityDecl := []
  for t in g.triples do
    if t.predicate == rdfType then
      if t.object == .iri owlOntology then
        hdrTerm := some t.subject
        if let .iri i := t.subject then ontIRI := some i
      else if let .iri i := t.subject then
        if t.object == .iri owlClass then decls := ⟨.cls, i⟩ :: decls
        else if t.object == .iri rdfsDatatype then decls := ⟨.datatype, i⟩ :: decls
        else if t.object == .iri owlObjectProperty then decls := ⟨.objectProperty, i⟩ :: decls
        else if t.object == .iri owlDatatypeProperty then decls := ⟨.dataProperty, i⟩ :: decls
        else if t.object == .iri owlAnnotationProperty then decls := ⟨.annotationProperty, i⟩ :: decls
        else if t.object == .iri owlNamedIndividual then decls := ⟨.namedIndividual, i⟩ :: decls
  if let some ht := hdrTerm then
    for t in g.triples do
      if t.subject == ht then
        if t.predicate == owlVersionIRI then
          if let .iri v := t.object then verIRI := some v
        else if t.predicate == owlImports then
          if let .iri imp := t.object then imps := imp :: imps
  return (ontIRI, verIRI, imps.reverse, decls.reverse)

private def parseFastRawWithId (docId : String) (input : String) (keepAnnotations : Bool)
    (numWorkers : Nat := 4) : Except String FastRawDoc := do
  match detectSyntaxFast input with
  | .fss => return .fss (← FunctionalSyntaxFast.parseDocumentWithId docId input numWorkers)
  | .rdfxml => return .rdfxml (← streamRDFXMLDoc docId input keepAnnotations numWorkers)
  | .turtle =>
    let g ← TurtleFast.parseTurtle input
    let (oi, vi, imps, ds) := scanTurtleHeaderAndDecls g
    return .turtle docId g oi vi imps ds

private def FastRawDoc.ontologyIRI : FastRawDoc → Option IRI
  | .fss d => d.ontologyIRI
  | .rdfxml d => d.ontologyIRI
  | .turtle _ _ oi _ _ _ => oi

private def FastRawDoc.versionIRI : FastRawDoc → Option IRI
  | .fss d => d.versionIRI
  | .rdfxml d => d.versionIRI
  | .turtle _ _ _ vi _ _ => vi

private def FastRawDoc.imports : FastRawDoc → List IRI
  | .fss d => d.imports
  | .rdfxml d => d.imports
  | .turtle _ _ _ _ imps _ => imps

private def FastRawDoc.decls : FastRawDoc → List EntityDecl
  | .fss d => d.declarations
  | .rdfxml d => d.declarations.toList
  | .turtle _ _ _ _ _ ds => ds

private def FastRawDoc.finalize (strictRDF : Bool) (closureDecls : List EntityDecl) :
    FastRawDoc → Except String ParsedDocument
  | .fss d => .ok d
  | .rdfxml d => finalizeStreamedDoc d strictRDF closureDecls
  | .turtle docId g _ _ _ _ => mapRDFGraph docId g strictRDF closureDecls

/-- Streaming drop-in replacement for `OWLMapping.resolveImportClosureAuto`,
    preserving exact W3C §3.1.2 Table 5 `AllDecl(G)` multi-document declaration
    sharing and `strictRDF` validation while avoiding `XMLNode` / `RDFGraph`
    materialization for RDF/XML inputs. Set `keepAnnotations := false` when the
    caller does not inspect `annotationAxioms` (e.g. non-strict classification /
    saturation / query). -/
def resolveImportClosureAutoFast (rootText : String) (library : List (IRI × String))
    (strictRDF : Bool := true) (keepAnnotations : Bool := strictRDF) (numWorkers : Nat := 4) :
    Except String ResolvedOFNClosure := do
  let keepAnn := keepAnnotations || strictRDF
  let rootRaw ← parseFastRawWithId "doc:0" rootText keepAnn numWorkers
  -- Fast path: single-document closure with no imports (avoids building closureDecls copy!)
  if rootRaw.imports.isEmpty then
    let doc ← rootRaw.finalize strictRDF []
    return {
      prefixes := doc.prefixes
      declarations := doc.declarations
      annotationAxioms := doc.annotationAxioms
      ontology := doc.ontology
      ontologyIRI := doc.ontologyIRI
      versionIRI := doc.versionIRI
      rules := doc.rules
      unmappedTriples := doc.unmappedTriples
    }
  let mut parsedLib : List (IRI × FastRawDoc) := []
  let mut idx := 1
  for (key, text) in library do
    let raw ← parseFastRawWithId s!"doc:{idx}" text keepAnn numWorkers
    parsedLib := (key, raw) :: parsedLib
    idx := idx + 1
  parsedLib := parsedLib.reverse
  let findRaw (target : IRI) : Option FastRawDoc :=
    match parsedLib.find? (fun (k, _) => k == target) with
    | some (_, d) => some d
    | none =>
      match parsedLib.find? (fun (_, d) => d.versionIRI == some target) with
      | some (_, d) => some d
      | none =>
        match parsedLib.find? (fun (_, d) => d.ontologyIRI == some target) with
        | some (_, d) => some d
        | none => none
  let mut visited : List IRI := []
  if let some iri := rootRaw.ontologyIRI then visited := iri :: visited
  if let some iri := rootRaw.versionIRI then visited := iri :: visited
  let mut queue : List IRI := rootRaw.imports
  let mut reachable : List FastRawDoc := [rootRaw]
  let mut closureDecls : List EntityDecl := rootRaw.decls
  let mut fuel := (parsedLib.length + 1) * (parsedLib.length + 2) + 64
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match queue with
    | [] => break
    | imp :: rest =>
      queue := rest
      if visited.contains imp then continue
      match findRaw imp with
      | none => throw s!"missing imported ontology: {imp}"
      | some raw =>
        visited := imp :: visited
        if let some iri := raw.ontologyIRI then visited := iri :: visited
        if let some iri := raw.versionIRI then visited := iri :: visited
        reachable := raw :: reachable
        closureDecls := closureDecls ++ raw.decls
        queue := queue ++ raw.imports
  let reachableOrd := reachable.reverse
  let mut rootDoc? : Option ParsedDocument := none
  let mut allDecls : Array EntityDecl := #[]
  let mut allAnnots : Array AnnotationAxiom := #[]
  let mut allAxioms : Array Axiom := #[]
  let mut allRules : Array SWRL.SWRLRule := #[]
  let mut unmapped := 0
  for raw in reachableOrd do
    let doc ← raw.finalize strictRDF closureDecls
    unmapped := unmapped + doc.unmappedTriples
    if rootDoc?.isNone then rootDoc? := some doc
    allDecls := allDecls ++ doc.declarations.toArray
    allAnnots := allAnnots ++ doc.annotationAxioms.toArray
    allAxioms := allAxioms ++ doc.ontology.toArray
    allRules := allRules ++ doc.rules.toArray
  let rootDoc := rootDoc?.getD { prefixes := [], ontology := [] }
  return {
    prefixes := rootDoc.prefixes
    declarations := allDecls.toList
    annotationAxioms := allAnnots.toList
    ontology := allAxioms.toList
    ontologyIRI := rootDoc.ontologyIRI
    versionIRI := rootDoc.versionIRI
    rules := allRules.toList
    unmappedTriples := unmapped
  }


end Sabrina.OWL2.RDF.StreamingXML
