import OddSixMagneticSubharmonic220
import KerRealKCIntIntegrable227
import KerRealOddSixHeightL2221
import KerRealWeightedHalfspaceVanishing1168
import KerRealStep5RowA6S2Weight776
import KerRealDefectVerticalConstancy1014

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixMZero228
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports
open KWE3HExt146 KWTargetApproximation

theorem kc_m_zero228 (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity
      (decode (proj 4 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 4 f)) z = 0)
    (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (hoff : ∀ z ∈ spatialH, (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 →
      m z = muQuotient d (oddB f) z)
    (hmu : ∀ z ∈ spatialH, MuRelations (weight d) (oddC f) (oddK f) m z)
    (hbm : ∀ z ∈ spatialH, oddB f z = Real.sqrt 2 • conjugateProduct d (m z) z) :
    ∀ z ∈ spatialH, m z = 0 := by
  obtain ⟨hC2, hnn, hsub⟩ :=
    KerRealOddSixMagneticSubharmonic220.odd6_magnetic_subharmonic220 d hs f hf hker m hm hbm hmu
  obtain ⟨M, hWB⟩ := KerRealStep5RowA6S2Weight776.s2Weight d hs.1 hs.2.2.1
  have hwc := (KerRealDefectVerticalConstancy1014.weight_contDiffOn1014 d hs).continuousOn
  obtain ⟨hBL, hCL, _⟩ := KerRealOddSixHeightL2221.odd6_heightDivide_memLp221 f hf hE
  have hint := KerRealKCIntIntegrable227.kc_weighted_integrable227 d hd.1 M
    (weight d) hWB hwc (oddB f) (oddC f) m hm hBL hCL hoff
    (fun z hz => (hmu z hz).2)
  have hzero := KerRealWeightedHalfspaceVanishing1168.scalar_weighted_halfspace_liouville1140
    (fun z => ‖weight d z • m z‖ ^ 2) hC2 hnn hsub hint
  intro z hz
  have hn : ‖weight d z • m z‖ = 0 := (pow_eq_zero (hzero z hz))
  have hv : weight d z • m z = 0 := norm_eq_zero.mp hn
  exact (smul_eq_zero.mp hv).resolve_left (Real.exp_ne_zero _)

end KerRealOddSixMZero228
