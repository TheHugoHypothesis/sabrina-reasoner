import Sabrina.Logics.RoleChains.TransitiveCompletion
import Proofs.Logics.RoleChains.TransitivePaths

namespace Sabrina.RoleChains.TransitivePaths

open Sabrina.ALC

def atomName (p : String) : String := String.ofList ('a' :: p.toList)

def flagName (n : Nat) : String := String.ofList ('g' :: List.replicate n 'g')

def roleName (r : OrientedRole) : String :=
  String.ofList ((if r.2 then '-' else '+') :: r.1.toList)

def readRole (s : String) : OrientedRole :=
  match s.toList with
  | '-' :: rest => (String.ofList rest, true)
  | _ :: rest => (String.ofList rest, false)
  | [] => ("",false)

def encode : Concept → Concept
  | .top => .top
  | .atom p => .atom (atomName p)
  | .neg c => .neg (encode c)
  | .conj a b => .conj (encode a) (encode b)
  | .some r c => .some (roleName (r,false)) (encode c)

def encodeInclusion (q : Inclusion) : Inclusion := ⟨encode q.sub, encode q.sup⟩

def project (j : Interpretation) : Interpretation :=
  {j with
    atom := fun p x => j.atom (atomName p) x
    role := fun r x y => j.role (roleName (r,false)) x y}

structure Guard where
  target : String
  filler : Concept
  letters : List OrientedRole

def guardList (rules : RoleTheory) (ts : List String) (tbox : TBox) (root : Concept) :
    List Guard :=
  (closure tbox root).flatMap fun
    | .some r c => (compile rules ts (r,false)).repeats.map fun letters => ⟨r,c,letters⟩
    | _ => []

/-- A flag means that the filler is reachable by zero or more letters
    from the chosen repeat branch. The last axiom uses a positive first step. -/
def guardAxioms (g : Guard) (n : Nat) : TBox :=
  let p : Concept := .atom (flagName n)
  ⟨encode g.filler, p⟩ :: g.letters.flatMap fun s =>
    let step := Concept.some (roleName s) p
    [⟨step, p⟩, ⟨step, encode (.some g.target g.filler)⟩]

def guardBox (gs : List Guard) : TBox :=
  (List.finRange gs.length).flatMap fun n => guardAxioms gs[n.val] n.val

def signedName (r : OrientedRole) : OrientedRole := (roleName (r.1,false),r.2)

def guardRules (gs : List Guard) (rules : RoleTheory) : RoleTheory :=
  let names := (gs.flatMap fun g => g.letters.filterMap fun s =>
    if s.2 then some s.1 else none).eraseDups
  rules.map (fun (r,s) => (signedName r,signedName s)) ++
    names.flatMap fun r => ALCHI.inverseRules (roleName (r,false)) (roleName (r,true))

structure Problem where
  rules : RoleTheory
  tbox : TBox
  root : Concept

def prepare (rules : RoleTheory) (ts : List String) (tbox : TBox) (root : Concept) : Problem :=
  let gs := guardList rules ts tbox root
  ⟨guardRules gs rules, tbox.map encodeInclusion ++ guardBox gs, encode root⟩

/-- Satisfiability under the original signed hierarchy and declared transitivity. -/
def ConceptSat (rules : RoleTheory) (ts : List String) (tbox : TBox) (root : Concept) : Prop :=
  ∃ i : Interpretation, modelsRoles i rules ∧ TransitiveRoles i ts ∧ models i tbox ∧
    ∃ x, holds i x root

def reaches (i : Interpretation) (g : Guard) (x : i.Domain) : Prop :=
  ∃ word y, (∀ r ∈ word, r ∈ g.letters) ∧ WordPath i word x y ∧ holds i y g.filler

def expand (i : Interpretation) (gs : List Guard) : Interpretation :=
  {i with
    atom := fun s x => match s.toList with
      | 'a' :: rest => i.atom (String.ofList rest) x
      | 'g' :: rest => match gs[rest.length]? with
        | some g => reaches i g x
        | none => False
      | _ => False
    role := fun r x y => holdsRole i (readRole r) x y}

def check (rules : RoleTheory) (ts : List String) (tbox : TBox) (root : Concept)
    (e : Certificate) : Bool :=
  let p := prepare rules ts tbox root
  checkCertificateUnder p.rules p.tbox p.root e

def search (rules : RoleTheory) (ts : List String) (tbox : TBox) (root : Concept) : Certificate :=
  let p := prepare rules ts tbox root
  searchUnder p.rules p.tbox p.root

def claim (rules : RoleTheory) (ts : List String) (tbox : TBox) (root : Concept) : Certificate → Prop
  | .model _ => ConceptSat rules ts tbox root
  | .refutation _ => ¬ ConceptSat rules ts tbox root

def onlyTransitive (chains : List RoleChains.Chain) : Bool :=
  chains.all fun c => c.body == [(c.head,false),(c.head,false)]

end Sabrina.RoleChains.TransitivePaths
