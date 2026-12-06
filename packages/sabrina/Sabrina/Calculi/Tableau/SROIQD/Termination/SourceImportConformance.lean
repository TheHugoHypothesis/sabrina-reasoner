import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.Parser
import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.RoundTrip
import Sabrina.Calculi.Tableau.SROIQD.Termination.SourceImportConformance.ImportsAndDecide

/-! Total verified OWL 2 FSS parser, canonical round-trip, and `owl:imports` conformance adapter.

Umbrella module re-exporting:
- `Parser`: total tokenizer, recursive-descent FSS parser, and document-scope invariant.
- `RoundTrip`: canonical FSS rendering, token-level encoder, and round-trip proofs.
- `ImportsAndDecide`: multi-document `owl:imports` closure resolver, decision adapters, and `#guard` regressions.
-/
