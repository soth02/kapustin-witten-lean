import Input1Case2Exclusion
import Input1Case3Exclusion
import Input1TwoSectorLowerBound
set_option autoImplicit false
open MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1StepBSectors
namespace Input1SmoothConeComplete

/-- No additional vanishing, differential, energy, boundary or sector hypotheses.
This is the exact smooth-cone proposition of the original spectral consumer. -/
theorem smooth_cone_vanishing : Input1SameClass.SmoothConeVanishing := by
  apply Input1SectorLowerBound.smoothConeVanishing Input1TwoSectorLowerBound.first_sector
  · intro lambda hl hu z _ f0 hf hclass H _ hae hs hXi
    exact Input1Case2Exclusion.case2 lambda hl hu z f0 hf hclass H hae hs hXi
  · intro lambda hl hu z _ f0 hf hclass H _ hae hs hXi
    exact Input1Case3Exclusion.case3 lambda hl hu z f0 hf hclass H hae hs hXi

/-- The positive-interval exclusion in the completed source is now reduced to the two
actual suppliers of the disk-to-cone theorem. -/
theorem spectral_exclusion (hER : Input1ReviewedLowerBound.DiskEllipticRegularity)
    (hCP2 : Input1ReviewedLowerBound.AngularSquareInDiskCoordinates) :
    KerRealPositiveIntervalImports941.SourceISpecPositive941 :=
  Input1SameClass.spectral_exclusion hER hCP2 smooth_cone_vanishing

/-- Original Input 1 coercivity for every valid original datum and every choice of
its scalar data, under its remaining three analytic and coordinate premises. -/
theorem core_lower_bound (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (hER : Input1ReviewedLowerBound.DiskEllipticRegularity)
    (hCP2 : Input1ReviewedLowerBound.AngularSquareInDiskCoordinates) (d : KWTargetApproximation.Data) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      ∃ C0 : ℝ, 0 < C0 ∧ KWA3CoreCoerciveUniqueness.CoreLowerBound d hs.1 0 C0 :=
  Input1ReviewedLowerBound.core_lower_bound hReg hER hCP2 smooth_cone_vanishing d

end Input1SmoothConeComplete
#print axioms Input1SmoothConeComplete.smooth_cone_vanishing
#print axioms Input1SmoothConeComplete.spectral_exclusion
#print axioms Input1SmoothConeComplete.core_lower_bound
