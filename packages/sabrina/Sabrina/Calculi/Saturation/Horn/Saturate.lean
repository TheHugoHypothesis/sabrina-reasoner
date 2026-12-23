import Sabrina.Calculi.Saturation.Horn.Worklist.Rules

/-! # Horn-$\mathcal{SHIQ}$ consequence-based saturation

`saturateHornSHI` derives, for a set of contexts `⋀ H`, the classes above each and the links between them,
and records a justification for every fact. `runHornCB` checks these with the verified `checkCBSound`, so
nothing here has to be trusted. -/

namespace Sabrina.OWL2.HornCB

open Sabrina.OWL2

/-- Saturate the normalized Horn axioms. The caps on contexts, on their size, and on links bound the run on
cyclic ontologies; what is derived within them is still correct.

The queues have an order: labels, then links, then existentials one at a time, then universals over links,
then role chains one link at a time. Strengthening a link target late avoids contexts for universals that
the target turns out to have anyway. -/
def saturateHornSHI (norm : NormResult)
    (maxContexts : Nat := 4096) (maxCtxSize : Nat := 10) (maxLinks : Nat := 32768) : CBCert := Id.run do
  let ix := HornIndex.build norm maxContexts maxCtxSize maxLinks
  let mut st : HornState := {}
  for (_, id) in norm.namedClassIds do
    if id != 1 then st := (st.context ix #[id]).2
  let mut busy := true
  while busy do
    while st.subHead < st.subQueue.size do
      let sf := st.subQueue[st.subHead]!
      st := { st with subHead := st.subHead + 1 }.applyLabel ix sf
    if st.linkHead ≥ st.linkQueue.size && st.exHead < st.exQueue.size then
      let sf := st.exQueue[st.exHead]!
      st := { st with exHead := st.exHead + 1 }.applyExistentials ix sf
    while st.linkHead < st.linkQueue.size do
      let l := st.linkQueue[st.linkHead]!
      st := { st with linkHead := st.linkHead + 1 }.applyLink ix l
    if st.subHead < st.subQueue.size || st.exHead < st.exQueue.size then continue
    if !st.pendingAllLinks.isEmpty || !st.allPropQueue.isEmpty || !st.lazyWakeQueue.isEmpty then
      st := st.strengthenLinks ix
      if st.subHead < st.subQueue.size || st.linkHead < st.linkQueue.size || st.exHead < st.exQueue.size then
        continue
    if st.chainHead < st.linkFacts.size then
      let l := st.chainHead
      st := { st with chainHead := l + 1 }.applyChains ix l
    else busy := false
  return { contexts := st.contexts, roleFacts := ix.roleFacts, subFacts := st.subFacts, linkFacts := st.linkFacts }

/-! ### Certified Named-Class Extraction & Public Entry Point -/

/-- Certified lower-bound output of Horn-$\mathcal{SHI}$ saturation. -/
structure HornCBResult where
  subs : List (IRI × IRI)
  unsats : List IRI
  isPureHornSHIQ : Bool
  verified : Bool
  deriving Repr, Inhabited

/-- Extract all named-class subsumptions `(a, b)` from singleton contexts in `cert.subFacts`. -/
def extractNamedSubs (norm : NormResult) (cert : CBCert) : List (IRI × IRI) :=
  cert.subFacts.toList.filterMap fun sf =>
    match cert.contexts[sf.h]? with
    | some ctx =>
      if ctx.size == 1 then
        match (ctx[0]? : Option Nat) with
        | some idA =>
          match norm.table.classes[idA]?, norm.table.classes[sf.c]? with
          | some (ClassExpr.named a), some (ClassExpr.named b) => some (a, b)
          | _, _ => none
        | none => none
      else none
    | none => none

/-- Extract all named classes `a` whose singleton context entails `owl:Nothing` (`c = 1`). -/
def extractNamedUnsats (norm : NormResult) (cert : CBCert) : List IRI :=
  cert.subFacts.toList.filterMap fun sf =>
    if sf.c == 1 then
      match cert.contexts[sf.h]? with
      | some ctx =>
        if ctx.size == 1 then
          match (ctx[0]? : Option Nat) with
          | some idA =>
            match norm.table.classes[idA]? with
            | some (ClassExpr.named a) => some a
            | _ => none
          | none => none
        else none
      | none => none
    else none

/-- Run Horn-$\mathcal{SHIQ}$ extraction, Horn-$\mathcal{SHI}$ saturation, and parallel
    kernel-verified soundness checking on `o`. Only returns facts if `checkCBSound` passes.
    Automatically scales context and link budgets so all named-class singleton contexts
    are always covered even on 10k–50k class non-Horn ontologies. -/
def runHornCB (o : Ontology) (numWorkers : Nat := 8)
    (maxContexts : Nat := 4096) (maxCtxSize : Nat := 10) (maxLinks : Nat := 32768) : HornCBResult :=
  let norm := extractHornSHIQ o
  let effMaxContexts := max maxContexts (norm.namedClassIds.size + 4096)
  let effMaxLinks := max maxLinks (norm.namedClassIds.size * 8)
  let cert := saturateHornSHI norm effMaxContexts maxCtxSize effMaxLinks
  if checkCBSound norm cert numWorkers then
    { subs := extractNamedSubs norm cert
      unsats := extractNamedUnsats norm cert
      isPureHornSHIQ := norm.isPureHornSHIQ
      verified := true }
  else
    { subs := [], unsats := [], isPureHornSHIQ := false, verified := false }

end Sabrina.OWL2.HornCB
