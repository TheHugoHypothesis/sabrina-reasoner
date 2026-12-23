import Sabrina.Semantics.Data.Datatypes.XMLLiteral

/-! Independent W3C XML 1.0 + Namespaces in XML 1.0 + Exclusive XML Canonicalization
    (Exc-C14N, https://www.w3.org/TR/xml-exc-c14n/) specification and correspondence
    theorems for SABRINA's `rdf:XMLLiteral` datatype. -/

namespace Sabrina.OWL2.Datatypes.XMLCorrespondence

open Sabrina.OWL2
open Sabrina.OWL2.Datatypes

/-! ### 1. Independent W3C XML 1.0 + Exc-C14N Model -/

/-- Independent declarative XML 1.0 content node AST. -/
inductive XMLNode where
  | text (s : String)
  | elem (qname : String) (nsDecls : List (String × String)) (attrs : List (String × String)) (children : List XMLNode)
  | comment (body : String)
  | pi (target : String) (body : String)
  deriving Repr

def escTextChar : Char → List Char
  | '&' => ['&', 'a', 'm', 'p', ';']
  | '<' => ['&', 'l', 't', ';']
  | '>' => ['&', 'g', 't', ';']
  | '\r' => ['&', '#', 'x', 'D', ';']
  | c => [c]

def escText (s : String) : String :=
  String.ofList (s.toList.flatMap escTextChar)

private def escAttr (s : String) : String :=
  String.ofList <| s.toList.flatMap fun
    | '&' => ['&', 'a', 'm', 'p', ';']
    | '<' => ['&', 'l', 't', ';']
    | '"' => ['&', 'q', 'u', 'o', 't', ';']
    | '\t' => ['&', '#', 'x', '9', ';']
    | '\n' => ['&', '#', 'x', 'A', ';']
    | '\r' => ['&', '#', 'x', 'D', ';']
    | c => [c]

private def strLt (a b : String) : Bool :=
  a.toList.map Char.toNat < b.toList.map Char.toNat

private def sortByKey {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    let rec ins (a : α) : List α → List α
      | [] => [a]
      | y :: ys => if le a y then a :: y :: ys else y :: ins a ys
    ins x (sortByKey le xs)

/-- Independent W3C Exc-C14N §3 serialization of a balanced XML node list under
    current namespace scope `nsScope` and rendered ancestor scope `rendered`. -/
def renderExcC14NList (nsScope rendered : List (String × String)) : List XMLNode → String
  | [] => ""
  | n :: ns => renderExcC14NNode nsScope rendered n ++ renderExcC14NList nsScope rendered ns
where
  renderExcC14NNode (nsScope rendered : List (String × String)) : XMLNode → String
    | .text s => escText s
    | .comment body => "<!--" ++ body ++ "-->"
    | .pi target body =>
      if body.isEmpty then "<?" ++ target ++ "?>"
      else "<?" ++ target ++ " " ++ body ++ "?>"
    | .elem qname nsDecls attrs children =>
      let nsScope' := nsDecls ++ nsScope
      let elemPfx := match splitXMLQName qname with
        | some (some p, _) => p
        | _ => ""
      let attrEntries := attrs.map fun (aname, aval) =>
        match splitXMLQName aname with
        | some (some p, loc) => (aname, some p, (nsScope'.lookup p).getD "", loc, aval)
        | some (none, loc) => (aname, none, "", loc, aval)
        | none => (aname, none, "", aname, aval)
      let rawVis := (elemPfx :: attrEntries.filterMap fun (_, p?, _, _, _) => p?).eraseDups.filter (· != "xml")
      let toEmit := rawVis.filterMap fun p =>
        let uri := (nsScope'.lookup p).getD ""
        let prev := (rendered.lookup p).getD ""
        if p.isEmpty then
          if uri != prev then some ("", uri) else none
        else
          if rendered.lookup p != some uri then some (p, uri) else none
      let sortedNs := sortByKey (fun (p1, _) (p2, _) =>
        if p1.isEmpty then true
        else if p2.isEmpty then false
        else !strLt p2 p1) toEmit
      let rendered' := sortedNs ++ rendered
      let sortedAttrs := sortByKey (fun (_, _, u1, l1, _) (_, _, u2, l2, _) =>
        match u1.isEmpty, u2.isEmpty with
        | true, false => true
        | false, true => false
        | true, true => !strLt l2 l1
        | false, false => if u1 == u2 then !strLt l2 l1 else !strLt u2 u1) attrEntries
      let nsStr := String.join <| sortedNs.map fun (p, u) =>
        let nm := if p.isEmpty then "xmlns" else "xmlns:" ++ p
        " " ++ nm ++ "=\"" ++ escAttr u ++ "\""
      let attrStr := String.join <| sortedAttrs.map fun (qn, _, _, _, v) =>
        " " ++ qn ++ "=\"" ++ escAttr v ++ "\""
      "<" ++ qname ++ nsStr ++ attrStr ++ ">" ++
        renderExcC14NList nsScope' rendered' children ++
        "</" ++ qname ++ ">"

def initExcScope : List (String × String) :=
  [("", ""), ("xml", "http://www.w3.org/XML/1998/namespace")]

/-- Independent top-level W3C Exc-C14N serializer for balanced XML content. -/
def renderExcC14N (nodes : List XMLNode) : String :=
  renderExcC14NList initExcScope initExcScope nodes

set_option maxHeartbeats 800000 in
theorem excC14N_prefixed_attr_uri_sort :
    canonicalizeXMLLiteral "<e xmlns:z=\"http://a.example\" xmlns:a=\"http://z.example\" a:k=\"1\" z:k=\"2\"/>" =
      some (renderExcC14N [.elem "e" [("z", "http://a.example"), ("a", "http://z.example")] [("a:k", "1"), ("z:k", "2")] []]) := by decide

end Sabrina.OWL2.Datatypes.XMLCorrespondence
