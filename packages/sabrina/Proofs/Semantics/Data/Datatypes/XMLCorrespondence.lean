import Sabrina.Semantics.Data.Datatypes.XMLCorrespondence
import Proofs.Semantics.Data.Datatypes.XMLLiteral

/-! Proofs about `Sabrina.Semantics.Data.Datatypes.XMLCorrespondence`. -/

namespace Sabrina.OWL2.Datatypes.XMLCorrespondence

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ### 2. Kernel-Checked Correspondence Proofs Against W3C Exc-C14N -/

private theorem escTextChar_of_simple {c : Char} (hc : isSimpleCanonTextChar c = true) :
    escapeCanonTextChar c = [c] := by
  simp only [isSimpleCanonTextChar, Bool.and_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨_, hlt⟩, hgt⟩, hamp⟩, hcr⟩, _⟩ := hc
  unfold escapeCanonTextChar
  split <;> first | rfl | exact (hamp rfl).elim | exact (hlt rfl).elim | exact (hgt rfl).elim | exact (hcr rfl).elim

private theorem flatMap_escTextChar_simple (cs : List Char)
    (h : ∀ c ∈ cs, isSimpleCanonTextChar c = true) :
    cs.flatMap escapeCanonTextChar = cs := by
  induction cs with
  | nil => rfl
  | cons c tail ih =>
    rw [List.flatMap_cons, escTextChar_of_simple (h c (List.mem_cons_self ..)),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- Pure text node with simple XML 1.0 characters renders to a canonical fixed point
in SABRINA's `datatypeMap` for all inputs. -/
theorem renderExcC14N_simpleText_canonical (s : String)
    (hs : s.toList.all isSimpleCanonTextChar = true) :
    renderExcC14N [.text s] = s ∧
    checkCanonicalXMLLiteral (renderExcC14N [.text s]) = true ∧
    decodeLiteral ⟨renderExcC14N [.text s], rdf "XMLLiteral"⟩ = some (.xmlLiteral s) := by
  have hesc : escText s = s := by
    unfold escText
    rw [flatMap_escTextChar_simple s.toList (List.all_eq_true.mp hs), String.ofList_toList]
  have hout : renderExcC14N [.text s] = s := by
    simp [renderExcC14N, renderExcC14NList, renderExcC14NList.renderExcC14NNode, hesc]
  have hcanon : checkCanonicalXMLLiteral s = true := by
    simp [checkCanonicalXMLLiteral, canonicalizeXMLPass, hs]
  have hdec : decodeLiteral ⟨s, rdf "XMLLiteral"⟩ = some (.xmlLiteral s) :=
    (decodeXMLLiteral_iff s s).mpr ⟨rfl, hcanon⟩
  exact ⟨hout, hout.symm ▸ hcanon, hout.symm ▸ hdec⟩

theorem excC14N_empty_and_attr_sort :
    canonicalizeXMLLiteral "<a b='2' a='1'/>" =
      some (renderExcC14N [.elem "a" [] [("b", "2"), ("a", "1")] []]) := by decide

theorem excC14N_visibly_utilized_ns_drop :
    canonicalizeXMLLiteral "<p:e xmlns:unused=\"http://unused.example\" xmlns:p=\"http://p.example\"/>" =
      some (renderExcC14N [.elem "p:e" [("unused", "http://unused.example"), ("p", "http://p.example")] [] []]) := by decide

theorem excC14N_ns_inheritance_and_undecl :
    canonicalizeXMLLiteral "<e xmlns=\"http://d.example\"><c xmlns=\"http://d.example\"><u xmlns=\"\"/></c></e>" =
      some (renderExcC14N [.elem "e" [("", "http://d.example")] []
        [.elem "c" [("", "http://d.example")] [] [.elem "u" [("", "")] [] []]]]) := by decide

theorem excC14N_cdata_and_escaping :
    canonicalizeXMLLiteral "<a><![CDATA[x < y & z > 0]]></a>" =
      some (renderExcC14N [.elem "a" [] [] [.text "x < y & z > 0"]]) := by decide

theorem excC14N_attr_whitespace_and_entities :
    canonicalizeXMLLiteral "<a k='x&#x9;y&#xA;\"z\"'/>" =
      some (renderExcC14N [.elem "a" [] [("k", "x\ty\n\"z\"")] []]) := by decide

theorem excC14N_comments_and_pi :
    canonicalizeXMLLiteral "<!-- note --><?app   val?><a/>" =
      some (renderExcC14N [.comment " note ", .pi "app" "val", .elem "a" [] [] []]) := by decide

theorem excC14N_normative_rejections :
    canonicalizeXMLLiteral "<e xmlns=\"relative/uri\"></e>" = none ∧
    canonicalizeXMLLiteral "<!-- bad -- comment -->" = none ∧
    canonicalizeXMLLiteral "<a>]]></a>" = none ∧
    canonicalizeXMLLiteral "<?xml version=\"1.0\"?><a/>" = none := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Combined normative W3C Exc-C14N correspondence suite. -/
theorem excC14N_normative_correspondence :
    canonicalizeXMLLiteral "<a b='2' a='1'/>" =
      some (renderExcC14N [.elem "a" [] [("b", "2"), ("a", "1")] []]) ∧
    canonicalizeXMLLiteral "<e xmlns:z=\"http://a.example\" xmlns:a=\"http://z.example\" a:k=\"1\" z:k=\"2\"/>" =
      some (renderExcC14N [.elem "e" [("z", "http://a.example"), ("a", "http://z.example")] [("a:k", "1"), ("z:k", "2")] []]) ∧
    canonicalizeXMLLiteral "<p:e xmlns:unused=\"http://unused.example\" xmlns:p=\"http://p.example\"/>" =
      some (renderExcC14N [.elem "p:e" [("unused", "http://unused.example"), ("p", "http://p.example")] [] []]) ∧
    canonicalizeXMLLiteral "<e xmlns=\"http://d.example\"><c xmlns=\"http://d.example\"><u xmlns=\"\"/></c></e>" =
      some (renderExcC14N [.elem "e" [("", "http://d.example")] []
        [.elem "c" [("", "http://d.example")] [] [.elem "u" [("", "")] [] []]]]) ∧
    canonicalizeXMLLiteral "<a><![CDATA[x < y & z > 0]]></a>" =
      some (renderExcC14N [.elem "a" [] [] [.text "x < y & z > 0"]]) ∧
    canonicalizeXMLLiteral "<a k='x&#x9;y&#xA;\"z\"'/>" =
      some (renderExcC14N [.elem "a" [] [("k", "x\ty\n\"z\"")] []]) ∧
    canonicalizeXMLLiteral "<!-- note --><?app   val?><a/>" =
      some (renderExcC14N [.comment " note ", .pi "app" "val", .elem "a" [] [] []]) ∧
    canonicalizeXMLLiteral "<e xmlns=\"relative/uri\"></e>" = none ∧
    canonicalizeXMLLiteral "<!-- bad -- comment -->" = none ∧
    canonicalizeXMLLiteral "<a>]]></a>" = none ∧
    canonicalizeXMLLiteral "<?xml version=\"1.0\"?><a/>" = none :=
  ⟨excC14N_empty_and_attr_sort, excC14N_prefixed_attr_uri_sort,
   excC14N_visibly_utilized_ns_drop, excC14N_ns_inheritance_and_undecl,
   excC14N_cdata_and_escaping, excC14N_attr_whitespace_and_entities,
   excC14N_comments_and_pi, excC14N_normative_rejections.1,
   excC14N_normative_rejections.2.1, excC14N_normative_rejections.2.2.1,
   excC14N_normative_rejections.2.2.2⟩

#print axioms renderExcC14N_simpleText_canonical

#print axioms excC14N_normative_correspondence

end Sabrina.OWL2.Datatypes.XMLCorrespondence
