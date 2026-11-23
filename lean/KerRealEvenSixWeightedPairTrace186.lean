import KerRealEvenSixLocalWeight1226
import KerRealEvenSixFieldPairTraces1229
import KerRealEvenSixCompactTestTransfer1226
import KerRealDefectCalculus1227

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealEvenSixWeightedPairTrace186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

theorem multiplier_bound (w C x t : ℝ) (hw : 0 ≤ w) (hC : w ≤ C)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖pair (w * (t*x)) (w * (t*0))‖^2 ≤ C^2 * ‖pair x 0‖^2 := by
  rw [KerRealEvenSixFieldPairTraces1229.pair_norm_sq,
    KerRealEvenSixFieldPairTraces1229.pair_norm_sq]
  have hwt : w*t ≤ C := (mul_le_of_le_one_right hw ht1).trans hC
  have hsq : (w*t)^2 ≤ C^2 :=
    (sq_le_sq₀ (mul_nonneg hw ht) (hw.trans hC)).mpr hwt
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg x)]

theorem pair_multiplier_bound (w C x v t : ℝ) (hw : 0 ≤ w) (hC : w ≤ C)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖pair (w * (t*x)) (w * (t*v))‖^2 ≤ C^2 * ‖pair x v‖^2 := by
  have h1 := multiplier_bound w C x t hw hC ht ht1
  have h2 := multiplier_bound w C v t hw hC ht ht1
  simp only [KerRealEvenSixFieldPairTraces1229.pair_norm_sq] at *
  nlinarith

theorem weighted_pair_compact186 (hb : BottomTrace) (d : Data)
    (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure) :
    KerRealEvenSixCompactTestTransfer1226.CompactL2Zero
      (fun z => pair (weight d z * ((Real.sqrt 2)⁻¹ * co 2 4 f z))
        (weight d z * ((Real.sqrt 2)⁻¹ * co 2 5 f z))) := by
  intro K hK
  obtain ⟨C, hC, hbound⟩ := KerRealEvenSixLocalWeight1226.local_weight_bound1226 d hs K hK
  have htrace := (KerRealEvenSixFieldPairTraces1229.field_pair_traces1229 hb f hf hE).2 K hK
  have hu := htrace.const_mul (C^2)
  simp only [mul_zero] at hu
  have hw := KerRealDefectCalculus1227.weight_smooth d hs.1
  have hc4 := KerRealDefectCalculus1227.co_smooth hf 2 4
  have hc5 := KerRealDefectCalculus1227.co_smooth hf 2 5
  have hF : PairSmooth (fun z => pair
      (weight d z * ((Real.sqrt 2)⁻¹ * co 2 4 f z))
      (weight d z * ((Real.sqrt 2)⁻¹ * co 2 5 f z))) :=
    KerRealDefectCalculus1227.pair_smooth
    (hw.mul (contDiffOn_const.mul hc4)) (hw.mul (contDiffOn_const.mul hc5))
  have hG := KerRealDefectCalculus1227.pair_smooth hc4 hc5
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Filter.Eventually.of_forall (fun y => integral_nonneg (fun q => sq_nonneg _))
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
    have hc : Continuous (fun q : Fin 2 → ℝ => (![q 0,q 1,y] : SpatialPoint)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have hm : MapsTo (fun q : Fin 2 → ℝ => ![q 0,q 1,y]) K spatialH := by
      intro q hq
      exact hy.1
    have hiF : IntegrableOn (fun q : Fin 2 → ℝ =>
        ‖pair (weight d ![q 0,q 1,y] * ((Real.sqrt 2)⁻¹ * co 2 4 f ![q 0,q 1,y]))
          (weight d ![q 0,q 1,y] * ((Real.sqrt 2)⁻¹ * co 2 5 f ![q 0,q 1,y]))‖^2) K :=
      ((hF.continuousOn.comp hc.continuousOn hm).norm.pow 2).integrableOn_compact hK
    have hiG : IntegrableOn (fun q : Fin 2 → ℝ =>
        ‖pair (co 2 4 f ![q 0,q 1,y]) (co 2 5 f ![q 0,q 1,y])‖^2) K :=
      ((hG.continuousOn.comp hc.continuousOn hm).norm.pow 2).integrableOn_compact hK
    rw [← integral_const_mul]
    apply setIntegral_mono_on hiF (hiG.const_mul (C^2)) hK.measurableSet
    intro q hq
    have hw0 : 0 ≤ weight d ![q 0,q 1,y] := (Real.exp_pos _).le
    have hwC : weight d ![q 0,q 1,y] ≤ C :=
      (hbound q hq y hy.1 hy.2.le).trans (mul_le_of_le_one_right hC hy.2.le)
    have hsqrt : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact pair_multiplier_bound _ C _ _ _ hw0 hwC (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_le_one_of_one_le₀ hsqrt)

end KerRealEvenSixWeightedPairTrace186
