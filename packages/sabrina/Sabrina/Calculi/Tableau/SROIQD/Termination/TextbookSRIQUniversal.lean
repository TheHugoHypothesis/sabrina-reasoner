import Sabrina.Calculi.Tableau.SROIQD.Termination.TextbookSRIQABoxSemantics

/-!
A finite model decision procedure for reference SRIQ knowledge bases whose
concept clauses are universal after accounting for polarity. Role inclusions
and role assertions are checked directly and may use arbitrary finite chains.
-/

namespace Sabrina.OWL2.SROIQD.TextbookSRIQ

/-- At positive polarity, universals are preserved on a restricted domain.
At negative polarity, the complement of an existential is preserved. -/
def Concept.isUniversal (positive : Bool) : Concept → Bool
  | .atom _ | .top | .bottom | .self _ => true
  | .neg c => c.isUniversal !positive
  | .conj c d | .disj c d => c.isUniversal positive && d.isUniversal positive
  | .some _ c => !positive && c.isUniversal false
  | .all _ c => positive && c.isUniversal true
  | .min .. | .max .. => false

def ABoxAssertion.isUniversal : ABoxAssertion → Bool
  | .concept c _ => c.isUniversal true
  | _ => true

def KnowledgeBase.isUniversal (kb : KnowledgeBase) : Bool :=
  kb.tboxRBox.tbox.all (fun (a, b) => a.isUniversal false && b.isUniversal true) &&
  kb.abox.all ABoxAssertion.isUniversal

def Model.pullback (m : Model) {α : Type} [Nonempty α] (f : α → m.Object) : Model where
  Object := α
  nonempty := inferInstance
  classes := fun c x => m.classes c (f x)
  relations := fun r x y => m.relations r (f x) (f y)

def atPolarity (positive : Bool) (p : Prop) : Prop :=
  if positive then p else ¬ p

def ABoxAssertion.individualNames : ABoxAssertion → List String
  | .concept _ a => [a]
  | .role _ a b | .negRole _ a b | .same a b | .different a b => [a, b]

def individualNames (kb : KnowledgeBase) : List String :=
  (kb.abox.flatMap ABoxAssertion.individualNames).eraseDups

def longestName : List String → Nat
  | [] => 0
  | a :: as => max a.length (longestName as)

def freshWitness (kb : KnowledgeBase) : String :=
  String.ofList (List.replicate (longestName (individualNames kb) + 1) 'x')

/-- Add a fresh constant whose denotation witnesses failure of the inclusion.
The fresh constant may denote an object already named in the knowledge base. -/
def KnowledgeBase.withCounterexample (kb : KnowledgeBase) (a b : Concept) : KnowledgeBase :=
  { kb with abox := .concept (.conj a (.neg b)) (freshWitness kb) :: kb.abox }

/-- Enumerate maps on the keys used by the continuation. Values outside the
keys use the default. Keeping enumeration under the continuation permits
short-circuiting at the first satisfying assignment. -/
def searchMaps {α β : Type} [DecidableEq α] (values : List β) (default : β) :
    List α → ((α → β) → Bool) → Bool
  | [], accept => accept (fun _ => default)
  | k :: ks, accept =>
    values.any fun v => searchMaps values default ks fun f =>
      accept (fun a => if a = k then v else f a)

inductive Test (α : Type) where
  | const (b : Bool)
  | var (v : α)
  | neg (t : Test α)
  | conj (t u : Test α)
  | disj (t u : Test α)

def Test.eval {α : Type} (f : α → Bool) : Test α → Bool
  | .const b => b
  | .var v => f v
  | .neg t => !(t.eval f)
  | .conj t u => t.eval f && u.eval f
  | .disj t u => t.eval f || u.eval f

def Test.denote {α : Type} (f : α → Prop) : Test α → Prop
  | .const b => b = true
  | .var v => f v
  | .neg t => ¬ t.denote f
  | .conj t u => t.denote f ∧ u.denote f
  | .disj t u => t.denote f ∨ u.denote f

def Test.variables {α : Type} : Test α → List α
  | .const _ => []
  | .var v => [v]
  | .neg t => t.variables
  | .conj t u | .disj t u => t.variables ++ u.variables

def Test.solve {α : Type} [DecidableEq α] (t : Test α) : Bool :=
  searchMaps [false, true] false t.variables.eraseDups (t.eval ·)

def Test.all {α β : Type} (xs : List β) (f : β → Test α) : Test α :=
  xs.foldr (fun x rest => .conj (f x) rest) (.const true)

def Test.any {α β : Type} (xs : List β) (f : β → Test α) : Test α :=
  xs.foldr (fun x rest => .disj (f x) rest) (.const false)

def Test.implies {α : Type} (a b : Test α) : Test α := .disj (.neg a) b

def Test.every {α : Type} (n : Nat) (f : Fin n → Test α) : Test α :=
  Test.all (List.finRange n) f

def Test.existsAt {α : Type} (n : Nat) (f : Fin n → Test α) : Test α :=
  Test.any (List.finRange n) f

inductive Fact (n : Nat) where
  | member (c : String) (x : Fin n)
  | related (r : String) (x y : Fin n)
  deriving DecidableEq

def readFact {n : Nat} (classes : String → Fin n → Prop) (rel : String → Fin n → Fin n → Prop) :
    Fact n → Prop
  | .member c x => classes c x
  | .related r x y => rel r x y

def edgeTest {n : Nat} (r : Role) (x y : Fin n) : Test (Fact n) :=
  match r with
  | .named r => .var (.related r x y)
  | .inverse r => .var (.related r y x)

def pathTest {n : Nat} : List Role → Fin n → Fin n → Test (Fact n)
  | [], x, y => .const (decide (x = y))
  | r :: rs, x, y => Test.existsAt n fun z => .conj (edgeTest r x z) (pathTest rs z y)

def conceptTest {n : Nat} (x : Fin n) : Concept → Test (Fact n)
  | .atom c => .var (.member c x)
  | .top => .const true
  | .bottom => .const false
  | .neg c => .neg (conceptTest x c)
  | .conj c d => .conj (conceptTest x c) (conceptTest x d)
  | .disj c d => .disj (conceptTest x c) (conceptTest x d)
  | .some r c => Test.existsAt n fun y => .conj (edgeTest r x y) (conceptTest y c)
  | .all r c => Test.every n fun y => (edgeTest r x y).implies (conceptTest y c)
  | .self r => edgeTest r x x
  | .min .. | .max .. => .const false

def roleAssertionTest (n : Nat) : RoleAssertion → Test (Fact n)
  | .localReflexive r => Test.every n fun x => Test.every n fun y =>
      (edgeTest r x y).implies (edgeTest r x x)
  | .irreflexive r => Test.every n fun x => .neg (edgeTest r x x)
  | .symmetric r => Test.every n fun x => Test.every n fun y =>
      (edgeTest r x y).implies (edgeTest r y x)
  | .transitive r => Test.every n fun x => Test.every n fun y => Test.every n fun z =>
      (edgeTest r x y).implies ((edgeTest r y z).implies (edgeTest r x z))
  | .disjoint r s => Test.every n fun x => Test.every n fun y =>
      .neg (.conj (edgeTest r x y) (edgeTest s x y))

def aboxTest {n : Nat} (names : String → Fin n) : ABoxAssertion → Test (Fact n)
  | .concept c a => conceptTest (names a) c
  | .role r a b => edgeTest r (names a) (names b)
  | .negRole r a b => .neg (edgeTest r (names a) (names b))
  | .same a b => .const (decide (names a = names b))
  | .different a b => .const (decide (names a ≠ names b))

def compileKB {n : Nat} (kb : KnowledgeBase) (names : String → Fin n) : Test (Fact n) :=
  .conj
    (Test.all kb.tboxRBox.tbox fun (a, b) => Test.every n fun x =>
      (conceptTest x a).implies (conceptTest x b))
    (.conj
      (Test.all kb.tboxRBox.hierarchy fun a => Test.every n fun x => Test.every n fun y =>
        (pathTest a.body x y).implies (edgeTest (.named a.head) x y))
      (.conj (Test.all kb.tboxRBox.assertions (roleAssertionTest n))
        (Test.all kb.abox (aboxTest names))))

abbrev finiteModel {n : Nat} [Nonempty (Fin n)] (classes : String → Fin n → Prop)
    (rel : String → Fin n → Fin n → Prop) : Model :=
  ⟨Fin n, inferInstance, classes, rel⟩

/-- Decide the universal fragment by grounding over one position per name plus
a default position. Assignments of names may co-denote and all named assertions
are checked in the resulting interpretation. -/
def KnowledgeBase.decideUniversal (kb : KnowledgeBase) (_ : kb.isUniversal = true) : Bool :=
  let n := (individualNames kb).length + 1
  searchMaps (List.finRange n) 0 (individualNames kb) fun names => (compileKB kb names).solve

end Sabrina.OWL2.SROIQD.TextbookSRIQ
