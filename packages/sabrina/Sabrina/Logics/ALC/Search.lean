import Sabrina.Logics.ALC.Certificates

namespace Sabrina.ALC

variable {edge : String → Row → Row → Bool}

def survivors (rules : RoleTheory) (tbox : TBox) (root : Concept) : List Row :=
  let initial := candidates tbox root
  pruneRoundsWith (closure tbox root) (admitsUnder (closure tbox root) rules) initial.length initial

inductive Certificate where
  | model (pool : List Row)
  | refutation (rounds : Nat)
  deriving Repr

def checkCertificateUnder (rules : RoleTheory) (tbox : TBox) (root : Concept) : Certificate → Bool
  | .model pool => checkModelUnder rules tbox root pool
  | .refutation rounds => checkRefutationUnder rules tbox root rounds

abbrev checkCertificate := checkCertificateUnder []

def certificateClaimUnder (rules : RoleTheory) (tbox : TBox) (root : Concept) : Certificate → Prop
  | .model _ => ConceptSatUnder rules tbox root
  | .refutation _ => ¬ ConceptSatUnder rules tbox root

def certificateClaim (tbox : TBox) (root : Concept) : Certificate → Prop
  | .model _ => ConceptSat tbox root
  | .refutation _ => ¬ ConceptSat tbox root

/-- Total search for finite class and role axioms and a root concept. -/
def searchUnder (rules : RoleTheory) (tbox : TBox) (root : Concept) : Certificate :=
  let pool := survivors rules tbox root
  if hasRoot root pool then .model pool else .refutation (candidates tbox root).length

abbrev search := searchUnder []

/-- Check both model certificates needed for independence of `A ⊑ B`. -/
def checkSentenceIndependence (tbox : TBox) (a b : Concept) (counter positive : List Row) : Bool :=
  checkModel tbox (.conj a (.neg b)) counter && checkModel (⟨a, b⟩ :: tbox) .top positive

/-- Produce both finite models exactly when the inclusion sentence is independent. -/
def searchSentenceIndependence (tbox : TBox) (a b : Concept) : Option (List Row × List Row) :=
  match search tbox (.conj a (.neg b)) with
  | .refutation _ => none
  | .model counter =>
    match search (⟨a, b⟩ :: tbox) .top with
    | .refutation _ => none
    | .model positive => some (counter, positive)

end Sabrina.ALC
