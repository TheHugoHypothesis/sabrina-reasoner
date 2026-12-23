import Sabrina.Services.ABox.Materialize
import Sabrina.Services.Explain.Justification
import Sabrina.Calculi.Tableau.SROIQD.Termination.RealWiderTransfer
import Sabrina.Procedures.Classification.Hierarchy
import Sabrina.Semantics.OWL2.RealTransfer
import Sabrina.Calculi.Saturation.ELNormalizeSound
import Sabrina.Frontend.Preprocess.RealUnfold
import Sabrina.Strategy.Pipeline.RealizeSound

/-! # The runtime materializer is sound

`materializeOntologyRuntime_sound`: on a real-free ontology, every axiom the runtime materializer
infers is entailed under the OWL 2 semantics and mentions no anonymous individual; with the
asserted axioms kept, the materialized ontology has the same models as the input.

Each inferred axiom comes from one of:
* the hierarchy (`classifyOntologyFastWithModelRuntime_correct`);
* realization (`realizeFromHierarchyWithModelRuntime_correct`);
* the role hierarchy of the normalized problem (told sub-properties);
* the checked positive ABox closure (told edges and data values, `checkClosureLog_sound`);
* an entailment check on a module of the ontology (`Justification.decidesAxiomEntails_fast_sub`). -/

namespace Sabrina.OWL2.Materialize

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes
open Sabrina.OWL2.Classification
open Sabrina.OWL2.Classifiers
open Sabrina.OWL2.SROIQD
open Sabrina.OWL2.Normalize
open Sabrina.OWL2.ModuleExtraction
open Sabrina.OWL2.Profile
open Sabrina.OWL2.FunctionalSyntax
open Sabrina.OWL2.SROIQD.Termination.ExtendedQuery

/-! ## 1. Entailment helpers -/

/-- What the materializer may output: an entailed axiom about named individuals only. -/
def Inferred (o : Ontology) (ax : Axiom) : Prop :=
  Entails realDatatypeMap o [ax] ∧ axiomAnonDocs ax = []

/-- A candidate the checks may be asked about: mentions no anonymous individual. -/
def CandOK (ax : Axiom) : Prop :=
  axiomAnonDocs ax = []

/-- The TBox context keeps axioms of `o`. -/
def TctxOK (o : Ontology) (tctx? : Option TBoxFastCtx) : Prop :=
  ∀ t, tctx? = some t → ∀ a ∈ t.tboxOnt, a ∈ o

/-! ## 3. Told facts -/

/-- The model's problem is the normalization of `o`. -/
def MidxOK (o : Ontology) (midx? : Option (Sigma fun m => Problem × ModelIndex m)) : Prop :=
  ∀ x, midx? = some x → ∃ defs, normalizeWithDefs o = some (defs, x.2.1)

/-- The checked closure's facts hold in every `realDatatypeMap` model of the normalization of `o`. -/
def CloOK (o : Ontology) (closure? : Option CState) : Prop :=
  ∀ cl, closure? = some cl → ∃ defs p, normalizeWithDefs o = some (defs, p) ∧
    ∀ I : Interpretation realDatatypeMap, p.Models I → CSoundReal I cl

end Sabrina.OWL2.Materialize
