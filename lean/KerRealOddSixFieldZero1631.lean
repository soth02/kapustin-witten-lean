import KerRealOddSixExtension221
import KerRealOddSixMZero228
import CoefZero1623
import KerRealOddSixProjZero228
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixFieldZero1631
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports
open KWE3HExt146 KWTargetApproximation
theorem sector4_zero (hPZ : PompeiuZero) (d : Data)
    (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity
      (decode (proj 4 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 4 f)) z = 0) :
    ∀ z ∈ spatialH, proj 4 f z = 0 := by
  obtain ⟨m, hm, hoff, hmu, hbm⟩ :=
    KerRealOddSixExtension221.odd6_extension221 hPZ d hd hs f hf hE hker
  have hm0 := KerRealOddSixMZero228.kc_m_zero228 d hd hs f hf hE hker m hm hoff hmu hbm
  have hcoef := KerRealOddSixCoefZero228.kc_coefficients_zero228 d (weight d)
    (fun _ _ => Real.exp_pos _) (oddB f) (oddC f) (oddK f) m hm0 hmu hbm
  intro z hz
  obtain ⟨hB, hC, hK⟩ := hcoef z hz
  exact KerRealOddSixProjZero228.proj4_zero_of_odd228 f z hB hC hK
end KerRealOddSixFieldZero1631
