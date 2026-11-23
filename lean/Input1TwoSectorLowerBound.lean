import Input1Case1Vanishing
import Input1SectorLowerBound
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1SameClass
open Input1StepBSectors Input1SectorLowerBound Input1ReviewedLowerBound
namespace Input1TwoSectorLowerBound

theorem first_sector : OnEigenCone (fun v => sector1 v = 0) := by
  intro lambda hl hu z _ f0 hf hclass H _ hae hs hXi
  exact Input1Case1Vanishing.case1 lambda hl hu z f0 hf hclass H hae hs hXi

/-- Cases 2 and 3 now suffice for the positive interval in the original spectral space. -/
theorem spectral_exclusion (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (h2 : OnEigenCone (fun v => sector2 v = 0)) (h3 : OnEigenCone (fun v => sector3 v = 0)) :
    KerRealPositiveIntervalImports941.SourceISpecPositive941 :=
  Input1SameClass.spectral_exclusion hER hCP2 (Input1SectorLowerBound.smoothConeVanishing first_sector h2 h3)

theorem core_lower_bound (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hER : DiskEllipticRegularity) (hCP2 : AngularSquareInDiskCoordinates)
    (h2 : OnEigenCone (fun v => sector2 v = 0)) (h3 : OnEigenCone (fun v => sector3 v = 0))
    (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1SectorLowerBound.core_lower_bound hReg hER hCP2 first_sector h2 h3 d

end Input1TwoSectorLowerBound
#print axioms Input1TwoSectorLowerBound.spectral_exclusion
#print axioms Input1TwoSectorLowerBound.core_lower_bound
