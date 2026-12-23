import Sabrina.Logics.ALC.Search

namespace Sabrina.ALC

/-- Evidence for satisfiability of the counterexample and inclusion problems. -/
structure InclusionEvidence where
  counterexample : Certificate
  inclusion : Certificate

def searchInclusion (tbox : TBox) (q : Inclusion) : InclusionEvidence :=
  ⟨search tbox (.conj q.sub (.neg q.sup)), search (q :: tbox) .top⟩

def checkInclusion (tbox : TBox) (q : Inclusion) (e : InclusionEvidence) : Bool :=
  checkCertificate tbox (.conj q.sub (.neg q.sup)) e.counterexample &&
  checkCertificate (q :: tbox) .top e.inclusion

inductive InclusionVerdict where
  | entailed
  | refuted
  | independent
  | inconsistent
  deriving DecidableEq

def InclusionEvidence.verdict (e : InclusionEvidence) : InclusionVerdict :=
  match e.counterexample, e.inclusion with
  | .refutation _, .model _ => .entailed
  | .model _, .refutation _ => .refuted
  | .model _, .model _ => .independent
  | .refutation _, .refutation _ => .inconsistent

def InclusionVerdict.claim (tbox : TBox) (q : Inclusion) : InclusionVerdict → Prop
  | .entailed => Subsumes tbox q.sub q.sup ∧ Consistent tbox
  | .refuted => EntailsNegatedInclusion tbox q.sub q.sup ∧ Consistent tbox
  | .independent => ¬ Subsumes tbox q.sub q.sup ∧ ¬ EntailsNegatedInclusion tbox q.sub q.sup
  | .inconsistent => ¬ Consistent tbox

end Sabrina.ALC
