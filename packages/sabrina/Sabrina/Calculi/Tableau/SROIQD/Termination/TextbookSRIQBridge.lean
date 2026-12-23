import Sabrina.Calculi.Tableau.GradedBridge
import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQ

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

/-- The typed translation reserves OWL built-in names for their OWL meanings. -/
def encodeName : String → IRI := GradedBridge.symbol

def Role.toOWL : Role → ObjectProperty
  | .named name => .named (encodeName name)
  | .inverse name => .inverse (encodeName name)

def Concept.toOWL : Concept → ClassExpr
  | .atom name => .named (encodeName name)
  | .top => .named thing
  | .bottom => .named nothing
  | .neg c => .complement c.toOWL
  | .conj c e => .intersection c.toOWL e.toOWL
  | .disj c e => .union c.toOWL e.toOWL
  | .some r c => .objectSome r.toOWL c.toOWL
  | .all r c => .objectAll r.toOWL c.toOWL
  | .self r => .objectSelf r.toOWL
  | .min n r c => .objectMin n r.toOWL c.toOWL
  | .max n r c => .objectMax n r.toOWL c.toOWL

def Inclusion.toOWL (a : Inclusion) : Axiom :=
  match a.rest with
  | [] => .subObjectProperty a.first.toOWL (.named (encodeName a.head))
  | r :: rs => .subObjectPropertyChain ((a.first :: r :: rs).map Role.toOWL)
      (.named (encodeName a.head))

def RoleAssertion.toOWL : RoleAssertion → Axiom
  | .localReflexive r => .subClassOf (.objectSome r.toOWL (.named thing)) (.objectSelf r.toOWL)
  | .irreflexive r => .irreflexiveObjectProperty r.toOWL
  | .symmetric r => .symmetricObjectProperty r.toOWL
  | .transitive r => .transitiveObjectProperty r.toOWL
  | .disjoint r s => .disjointObjectProperties [r.toOWL, s.toOWL]

def gciToOWL (gci : Concept × Concept) : Axiom :=
  .subClassOf gci.1.toOWL gci.2.toOWL

def TBoxRBox.toOWL (o : TBoxRBox) : Ontology :=
  o.tbox.map gciToOWL ++ o.hierarchy.map Inclusion.toOWL ++
    o.assertions.map RoleAssertion.toOWL

def Model.fromALC (i : ALC.Interpretation) : Model :=
  ⟨i.Domain, i.nonempty, i.atom, i.role⟩

def Model.toALC (m : Model) : ALC.Interpretation :=
  ⟨m.Object, m.nonempty, m.classes, m.relations⟩

/-- Forget the data component and read the translated object signature. -/
def Model.fromOWL {d : DatatypeMap} (i : Interpretation d) : Model :=
  fromALC (GradedBridge.reduct i)

/-- Expand an object model with the OWL built-ins and an auxiliary data domain.
The object carrier and all relations on translated names are preserved. -/
noncomputable def Model.toOWL (m : Model) (d : DatatypeMap) : Interpretation d :=
  GradedBridge.extend d m.toALC

end Sabrina.OWL2.SROIQD.TextbookSRIQ
