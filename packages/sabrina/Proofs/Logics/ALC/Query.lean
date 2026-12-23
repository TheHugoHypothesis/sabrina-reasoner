import Sabrina.Logics.ALC.Query
import Proofs.Logics.ALC.Search

/-! Proofs about `Sabrina.Logics.ALC.Query`. -/

namespace Sabrina.ALC

theorem searchInclusion_checked (tbox : TBox) (q : Inclusion) :
    checkInclusion tbox q (searchInclusion tbox q) = true := by
  simp [checkInclusion, searchInclusion, search_checked]

theorem checkInclusion_sound {tbox : TBox} {q : Inclusion} {e : InclusionEvidence}
    (h : checkInclusion tbox q e = true) : e.verdict.claim tbox q := by
  rcases e with ⟨counter, inclusion⟩
  simp only [checkInclusion, Bool.and_eq_true] at h
  have hc := checkCertificate_sound h.1
  have hi := checkCertificate_sound h.2
  cases counter <;> cases inclusion <;>
    simp only [certificateClaim] at hc hi <;>
    simp only [InclusionEvidence.verdict, InclusionVerdict.claim]
  · exact ⟨fun hs => (subsumes_iff tbox q.sub q.sup).mp hs hc,
      fun hn => (entailsNegatedInclusion_iff tbox q.sub q.sup).mp hn hi⟩
  · obtain ⟨i, hm, _⟩ := hc
    exact ⟨(entailsNegatedInclusion_iff tbox q.sub q.sup).mpr hi, ⟨i, hm⟩⟩
  · obtain ⟨i, hm, _⟩ := hi
    exact ⟨(subsumes_iff tbox q.sub q.sup).mpr hc, ⟨i, ((models_cons i q tbox).mp hm).2⟩⟩
  · intro hconsistent
    obtain ⟨i, hm, x, hx⟩ := (consistent_iff tbox).mp hconsistent
    have hs := (subsumes_iff tbox q.sub q.sup).mpr hc
    exact hi ⟨i, (models_cons i q tbox).mpr ⟨hs i hm, hm⟩, x, hx⟩

end Sabrina.ALC
