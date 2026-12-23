import Sabrina.Semantics.OWL2.ConclusionEntailment
import Sabrina.Semantics.Rules.SWRL
import Proofs.Semantics.OWL2.ConclusionEntailment
import Proofs.Semantics.Rules.SWRL

/-! # Entailment of a conclusion ontology from an ontology with SWRL rules

    The rule versions of `ConclusionEntailment.entails_iff_groups` and `rollUpGroup?_entails`.
    DL-safe rules apply to the named individuals `N`, so every group must be decided over the same
    individuals: those of the ontology, the rules and the whole conclusion. -/

namespace Sabrina.OWL2.ConclusionEntailment

open Sabrina.OWL2
open Sabrina.OWL2.SWRL

variable {dm : DatatypeMap} {bSem : BuiltinSemantics dm} {N : List IRI} {o : Ontology}
  {rules : List SWRLRule}

/-- **Conclusion split with rules.** -/
theorem entailsWithRules_iff_groups {q : Ontology} {gs : List Ontology}
    (h : splitChecked q gs = true) :
    EntailsWithRules dm bSem N o rules q ↔ ∀ g ∈ gs, EntailsWithRules dm bSem N o rules g :=
  ⟨fun e g hg i hi => (models_iff_groups i q gs h).mp (e i hi) g hg,
   fun e i hi => (models_iff_groups i q gs h).mpr fun g hg => e g hg i hi⟩

/-- **Roll-up with rules.** -/
theorem rollUpGroup?_entailsWithRules {g : Ontology} {ax : Axiom} (h : rollUpGroup? g = some ax) :
    EntailsWithRules dm bSem N o rules g ↔ EntailsWithRules dm bSem N o rules [ax] :=
  forall_congr' fun i => imp_congr Iff.rfl (rollUpGroup?_models i h)

end Sabrina.OWL2.ConclusionEntailment
