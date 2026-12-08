/-!
# Reasoning profiles

A profile fixes *which semantics* an answer is about. It is chosen by the user and echoed
in every response's `scope`; unlike `Sabrina.Strategy`, which only changes speed, two
profiles may give different answers for the same document.

* `DLProfile` — how the OWL part is read:
  - `owl2Dl`       (`owl2-dl`, default): OWL 2 Direct Semantics, lenient structural checks;
  - `owl2DlStrict` (`owl2-dl-strict`): additionally enforce W3C §5.8.1–§5.8.2 typing and
    punning and the §11.2 global restrictions (formerly `--strict-owl2dl`).
* `SWRLProfile` — how SWRL rules are read:
  - `dlSafe` (`dl-safe`, default): Motik–Sattler–Studer DL-safe semantics with the W3C
    `swrlb:` built-ins. Recursive successor rules are decided by the bounded-successor
    reduction when it applies.
  - `boundedSuccessor` (`bounded-successor`): the same DL-safe semantics, decided only by
    the verified bounded-successor reduction (`SWRL.ValueBounds.lowerBounded`); inputs
    outside its fragment are rejected instead of falling back to other groundings.
  - `swrltab` (`swrltab`): DL-safe semantics extended with the SWRLTab meta built-ins
    `abox:hasClass`, `tbox:isSubClassOf` and `tbox:isOWLClass` under the stratified
    semantics of `Sabrina.OWL2.SWRL.SWRLTab`. This is not a W3C semantics; it must be
    selected explicitly.
-/

namespace Sabrina.OWL2

inductive DLProfile where
  | owl2Dl
  | owl2DlStrict
  deriving DecidableEq, Repr, Inhabited, BEq

inductive SWRLProfile where
  | dlSafe
  | boundedSuccessor
  | swrltab
  deriving DecidableEq, Repr, Inhabited, BEq

namespace DLProfile

def name : DLProfile → String
  | .owl2Dl => "owl2-dl"
  | .owl2DlStrict => "owl2-dl-strict"

def names : List String := ["owl2-dl", "owl2-dl-strict"]

def ofName? : String → Option DLProfile
  | "owl2-dl" => some .owl2Dl
  | "owl2-dl-strict" => some .owl2DlStrict
  | _ => none

def isStrict : DLProfile → Bool
  | .owl2DlStrict => true
  | .owl2Dl => false

def ofStrict (strict : Bool) : DLProfile :=
  if strict then .owl2DlStrict else .owl2Dl

end DLProfile

namespace SWRLProfile

def name : SWRLProfile → String
  | .dlSafe => "dl-safe"
  | .boundedSuccessor => "bounded-successor"
  | .swrltab => "swrltab"

def names : List String := ["dl-safe", "bounded-successor", "swrltab"]

def ofName? : String → Option SWRLProfile
  | "dl-safe" => some .dlSafe
  | "bounded-successor" => some .boundedSuccessor
  | "swrltab" => some .swrltab
  | _ => none

end SWRLProfile

end Sabrina.OWL2
