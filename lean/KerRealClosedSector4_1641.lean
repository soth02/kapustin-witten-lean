import KerRealOddSixFieldZero1631
import KerRealClosedPompeiu1640
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealClosedSector4_1641
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports
open KWE3HExt146 KWTargetApproximation
theorem sector4_zero1641 (d : Data)
    (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity
      (decode (proj 4 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 4 f)) z = 0) :
    ∀ z ∈ spatialH, proj 4 f z = 0 := by
  exact KerRealOddSixFieldZero1631.sector4_zero
    KerRealClosedPompeiu1640.pompeiuZero1640 d hd hs f hf hE hker
end KerRealClosedSector4_1641
