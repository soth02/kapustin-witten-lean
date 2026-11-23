import RemovableConsumer860
import KerRealStep5RowA6S2Weight776
import KerRealDefectVerticalConstancy1014
import KerRealEvenSixDefectSmoothness1227
import KerRealOddSixMuVertical214
import KerRealOddSixMuCurl214
import KerRealOddSixMuDiv214
import KerRealOddSixHeightL2221
import KerRealOddSixPompeiuEqs221
import OddSixHbm

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixExtension221
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
open KWSequential713 KWJoinObjects796
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports
open KWE3HExt146 KWTargetApproximation

theorem odd6_extension221 (hPZ : PompeiuZero) (d : Data)
    (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity
      (decode (proj 4 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 4 f)) z = 0) :
    ∃ m : SpatialPoint → PairValue, PairSmooth m ∧
      (∀ z ∈ spatialH, (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 →
        m z = muQuotient d (oddB f) z) ∧
      (∀ z ∈ spatialH, MuRelations (weight d) (oddC f) (oddK f) m z) ∧
      (∀ z ∈ spatialH, oddB f z = Real.sqrt 2 • conjugateProduct d (m z) z) := by
  obtain ⟨M, hWB⟩ := KerRealStep5RowA6S2Weight776.s2Weight d hs.1 hs.2.2.1
  have hB : PairSmooth (oddB f) :=
    KerRealDefectCalculus1227.pair_smooth
      (KerRealDefectCalculus1227.co_smooth hf 4 0)
      (KerRealDefectCalculus1227.co_smooth hf 4 1)
  have hC : PairSmooth (oddC f) :=
    KerRealDefectCalculus1227.pair_smooth
      (KerRealDefectCalculus1227.co_smooth hf 4 2)
      (KerRealDefectCalculus1227.co_smooth hf 4 3)
  have hK : PairSmooth (oddK f) :=
    KerRealDefectCalculus1227.pair_smooth
      (KerRealDefectCalculus1227.co_smooth hf 4 4)
      (KerRealDefectCalculus1227.co_smooth hf 4 5)
  have hws := KerRealDefectVerticalConstancy1014.weight_contDiffOn1014 d hs
  have hwpos : ∀ z ∈ spatialH, 0 < weight d z :=
    fun z _ => Real.exp_pos _
  obtain ⟨hBL, hCL, hKL⟩ :=
    KerRealOddSixHeightL2221.odd6_heightDivide_memLp221 f hf hE
  have hstrand := hPZ d hd.1 M (weight d) hWB
    (oddB f) (oddC f) (oddK f) hB hC hK hBL hCL hKL
    (fun z hz => (KerRealOddSixPompeiuEqs221.odd6_pompeiu_equations221
      d f hf z hz (hker z hz)).1)
    (fun z hz => (KerRealOddSixPompeiuEqs221.odd6_pompeiu_equations221
      d f hf z hz (hker z hz)).2)
  obtain ⟨m, hm, hoff, hmu⟩ := KerRealLocalSpatialExtension860.removable
    d hd.1 (weight d) (oddB f) (oddC f) (oddK f) hws hwpos hB hC hK hstrand
    (fun z hz hP => ⟨
      KerRealOddSixMuVertical214.mu_vertical214 d f hf z hz hP (hker z hz),
      KerRealOddSixMuCurl214.mu_curl214 d f hf z hz hP (hker z hz),
      KerRealOddSixMuDiv214.mu_div214 d f hf z hz hP (hker z hz)⟩)
  exact ⟨m, hm, hoff, hmu, fun z hz =>
    KerRealOddSixHbm221.odd6_hbm221 d hd.1 (oddB f) m hstrand hoff z hz⟩

end KerRealOddSixExtension221
