import Sabrina.Strategy.Pipeline.Reference
import Sabrina.Procedures.Classification.CoupledClassifier
import Sabrina.Procedures.Classification.ExactClassifier
import Sabrina.Procedures.Classification.SaturationClassifier
import Sabrina.Semantics.OWL2.RealHierarchy
import Sabrina.Frontend.Preprocess.RealUnfold
import Proofs.Strategy.Pipeline.Reference
import Proofs.Procedures.Classification.CoupledClassifier
import Proofs.Procedures.Classification.ExactClassifier
import Proofs.Procedures.Classification.SaturationClassifier
import Proofs.Semantics.OWL2.RealHierarchy
import Proofs.Frontend.Preprocess.RealUnfold

/-! # The classifiers under the official semantics

Each classifier below is proved exact under `datatypeMap`. On an ontology that is real-free
once its datatype definitions are unfolded (`Ontology.realFreeUnfolded`, checked by the runtime)
its hierarchy is exact under `realDatatypeMap`, the OWL 2 datatype map. -/

namespace Sabrina.OWL2.Classifiers

open Sabrina.OWL2
open Sabrina.OWL2.Classification

theorem classifyCoupled_real {o : Ontology} {namedClasses : List IRI} {numWorkers : Nat}
    {params : SatGraph.Coupled.CoupledParams} {h : ClassHierarchy} (ho : o.realFreeUnfolded = true)
    (hcls : classifyCoupled o namedClasses numWorkers params = some h) :
    HierarchyCorrect Datatypes.realDatatypeMap o namedClasses h :=
  HierarchyCorrect.toReal' ho (classifyCoupled_sound_complete hcls)

theorem classifyEnhancedStd_real {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (ho : o.realFreeUnfolded = true) (hcls : classifyEnhancedStd o namedClasses = some h) :
    HierarchyCorrect Datatypes.realDatatypeMap o namedClasses h :=
  HierarchyCorrect.toReal' ho (classifyEnhancedStd_sound_complete hcls)

theorem classifyExact_real {o : Ontology} {named : List IRI} {numWorkers : Nat}
    {h : ClassHierarchy} (ho : o.realFreeUnfolded = true) (hcls : classifyExact o named numWorkers = some h) :
    HierarchyCorrect Datatypes.realDatatypeMap o named h :=
  HierarchyCorrect.toReal' ho (classifyExact_sound_complete hcls)

theorem classifyPureSaturation_real {o : Ontology} {namedClasses : List IRI} {h : ClassHierarchy}
    (ho : o.realFreeUnfolded = true) (hcls : classifyPureSaturation o namedClasses = some h) :
    HierarchyCorrect Datatypes.realDatatypeMap o namedClasses h :=
  HierarchyCorrect.toReal' ho (classifyPureSaturation_sound_complete hcls)

end Sabrina.OWL2.Classifiers
