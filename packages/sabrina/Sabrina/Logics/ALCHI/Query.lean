import Sabrina.Logics.ALC.Query

namespace Sabrina.ALCHI

open Sabrina.ALC

def Consistent (rules : RoleTheory) (tbox : TBox) : Prop :=
  ∃ i : Interpretation, modelsRoles i rules ∧ models i tbox

def Subsumes (rules : RoleTheory) (tbox : TBox) (q : Inclusion) : Prop :=
  ∀ i : Interpretation, modelsRoles i rules → models i tbox →
    ∀ x, holds i x q.sub → holds i x q.sup

def EntailsNegatedInclusion (rules : RoleTheory) (tbox : TBox) (q : Inclusion) : Prop :=
  ∀ i : Interpretation, modelsRoles i rules → models i tbox →
    ¬ (∀ x, holds i x q.sub → holds i x q.sup)

/-- An inverse declaration equates the named relation with the converse of another. -/
def inverseRules (r s : String) : RoleTheory :=
  [((r,false), (s,true)), ((s,true), (r,false))]

def counterRoot (q : Inclusion) : Concept := .conj q.sub (.neg q.sup)

def searchInclusion (rules : RoleTheory) (tbox : TBox) (q : Inclusion) : InclusionEvidence :=
  ⟨searchUnder rules tbox (counterRoot q), searchUnder rules (q :: tbox) .top⟩

def checkInclusion (rules : RoleTheory) (tbox : TBox) (q : Inclusion) (e : InclusionEvidence) : Bool :=
  checkCertificateUnder rules tbox (counterRoot q) e.counterexample &&
  checkCertificateUnder rules (q :: tbox) .top e.inclusion

def verdictClaim (rules : RoleTheory) (tbox : TBox) (q : Inclusion) : InclusionVerdict → Prop
  | .entailed => Subsumes rules tbox q ∧ Consistent rules tbox
  | .refuted => EntailsNegatedInclusion rules tbox q ∧ Consistent rules tbox
  | .independent => ¬ Subsumes rules tbox q ∧ ¬ EntailsNegatedInclusion rules tbox q
  | .inconsistent => ¬ Consistent rules tbox

end Sabrina.ALCHI
