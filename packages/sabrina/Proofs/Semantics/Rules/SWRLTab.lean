import Sabrina.Semantics.Rules.SWRLTab
import Proofs.Semantics.Rules.SWRL

/-! Proofs about `Sabrina.Semantics.Rules.SWRLTab`. -/

namespace Sabrina.OWL2.SWRL.SWRLTab

open Sabrina.OWL2

theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Rules without meta built-ins mean exactly what they mean under DL-safe semantics. -/
theorem instantiate_of_no_meta (θ : IRI → IRI) (r : SWRLRule)
    (h : ∀ a ∈ r.body, ∀ b args, a = .builtinAtom b args → isMetaBuiltin b = false) :
    instantiate θ r = r := by
  cases r with
  | mk body head =>
    simp only [instantiate, SWRLRule.mk.injEq, and_true]
    conv => rhs; rw [← List.filterMap_some (l := body)]
    apply filterMap_congr
    intro a ha
    cases a with
    | builtinAtom b args =>
      have hb := h _ ha b args rfl
      simp only [isMetaBuiltin, Bool.or_eq_false_iff] at hb
      simp [instAtom, hb.1.1, hb.1.2, hb.2]
    | _ => rfl

end Sabrina.OWL2.SWRL.SWRLTab
