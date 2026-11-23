import KerRealSolidBallMeanConsumer1161
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace KerRealWeightedBallTail1162

theorem ball_weight_comparison (h : KWA3StaticSlices.SpatialPoint → ℝ)
    (hn : ∀ z ∈ KWA3SliceCore.spatialH, 0 ≤ h z)
    (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWA3SliceCore.spatialH)
    (w : KWA3StaticSlices.SpatialPoint)
    (hw : w ∈ BallMeanBinding1157.qball z (z 2 / 2)) :
    0 ≤ h w / (w 2)^4 ∧
      h w ≤ (3 * z 2 / 2)^4 * (h w / (w 2)^4) := by
  have hy : 0 < z 2 := hz
  have hwc : w ∈ BallMeanBinding1157.qclosedBall z (z 2 / 2) := by
    change (∑ j : Fin 3, (w j - z j)^2) ≤ (z 2 / 2)^2
    exact le_of_lt hw
  have hb := BallMeanBinding1157.height_closed z w (z 2 / 2) hz
    (by linarith) le_rfl hwc
  have hwpos : 0 < w 2 := hb.2.2
  have hf : 0 ≤ h w / (w 2)^4 := div_nonneg (hn w hb.2.2) (pow_nonneg hwpos.le 4)
  refine ⟨hf, ?_⟩
  have hp : (w 2)^4 ≤ (3 * z 2 / 2)^4 := pow_le_pow_left₀ hwpos.le hb.2.1 4
  calc
    h w = (w 2)^4 * (h w / (w 2)^4) := by field_simp
    _ ≤ (3 * z 2 / 2)^4 * (h w / (w 2)^4) := mul_le_mul_of_nonneg_right hp hf

theorem weighted_ball_tail_bound1162
    (h : KWA3StaticSlices.SpatialPoint → ℝ)
    (hh : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h KWA3SliceCore.spatialH)
    (hn : ∀ z ∈ KWA3SliceCore.spatialH, 0 ≤ h z)
    (hl : ∀ z ∈ KWA3SliceCore.spatialH,
      0 ≤ KWCoordinateLaplacian.laplacian
        (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2))
    (hi : Integrable (fun w => h w / (w 2)^4) KWA3SliceMeasure.spatialMeasure) :
    ∀ z ∈ KWA3SliceCore.spatialH,
      h z ≤ (243 / (8 * Real.pi)) * (z 2) *
        ∫ w in {w : KWA3StaticSlices.SpatialPoint | z 2 / 2 ≤ w 2},
          (h w / (w 2)^4) ∂KWA3SliceMeasure.spatialMeasure := by
  intro z hz
  have hy : 0 < z 2 := hz
  have hr : 0 < z 2 / 2 := by linarith
  let B := BallMeanBinding1157.qball z (z 2 / 2)
  let T := {w : KWA3StaticSlices.SpatialPoint | z 2 / 2 ≤ w 2}
  let f := fun w : KWA3StaticSlices.SpatialPoint => h w / (w 2)^4
  let C := (3 * z 2 / 2)^4
  have hB : MeasurableSet B := BallMeanBinding1157.qball_measurable z _ hr
  have hBH : B ⊆ KWA3SliceCore.spatialH :=
    BallMeanBinding1157.qball_subset_original z _ hz hr le_rfl
  have hBT : B ⊆ T := by
    intro w hw
    have hwc : w ∈ BallMeanBinding1157.qclosedBall z (z 2 / 2) := by
      change (∑ j : Fin 3, (w j - z j)^2) ≤ (z 2 / 2)^2
      exact le_of_lt hw
    exact (BallMeanBinding1157.height_closed z w _ hz hr le_rfl hwc).1
  have hfB : IntegrableOn f B KWA3SliceMeasure.spatialMeasure := hi.restrict
  have hCB : IntegrableOn (fun w => C * f w) B KWA3SliceMeasure.spatialMeasure :=
    hfB.const_mul C
  have hcomp : ∀ w ∈ B, h w ≤ C * f w := by
    intro w hw
    exact (ball_weight_comparison h hn z hz w hw).2
  have hhB : IntegrableOn h B KWA3SliceMeasure.spatialMeasure := by
    refine hCB.mono' ((hh.continuousOn.mono hBH).aestronglyMeasurable hB) ?_
    filter_upwards [ae_restrict_mem hB] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hn w (hBH hw))]
    exact hcomp w hw
  have hlocal : (∫ w in B, h w ∂KWA3SliceMeasure.spatialMeasure) ≤
      C * ∫ w in B, f w ∂KWA3SliceMeasure.spatialMeasure := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hhB hCB hB hcomp
  have hfpos : 0 ≤ᵐ[KWA3SliceMeasure.spatialMeasure] f := by
    have hH : ∀ᵐ w ∂KWA3SliceMeasure.spatialMeasure, w ∈ KWA3SliceCore.spatialH :=
      ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
    filter_upwards [hH] with w hw
    exact div_nonneg (hn w hw) (pow_nonneg (le_of_lt hw) 4)
  have htail : (∫ w in B, f w ∂KWA3SliceMeasure.spatialMeasure) ≤
      ∫ w in T, f w ∂KWA3SliceMeasure.spatialMeasure :=
    setIntegral_mono_set hi.restrict (ae_restrict_of_ae hfpos)
      (Filter.Eventually.of_forall hBT)
  have hm := KerRealSolidBallMeanConsumer1161.spatial_measure_supplier h hh hl z hz
    (z 2 / 2) hr le_rfl
  rw [BallMeanBinding1157.arbitrary_original_geometry z hz] at hm
  have htotal : (Real.pi * (z 2)^3 / 6) * h z ≤
      C * ∫ w in T, f w ∂KWA3SliceMeasure.spatialMeasure :=
    hm.trans (hlocal.trans (mul_le_mul_of_nonneg_left htail (by dsimp [C]; positivity)))
  have hv : 0 < Real.pi * (z 2)^3 / 6 := by positivity
  have hdivide := (le_div_iff₀ hv).2 (by simpa only [mul_comm] using htotal)
  calc
    h z ≤ (C * ∫ w in T, f w ∂KWA3SliceMeasure.spatialMeasure) /
        (Real.pi * (z 2)^3 / 6) := hdivide
    _ = (243 / (8 * Real.pi)) * (z 2) *
        ∫ w in T, f w ∂KWA3SliceMeasure.spatialMeasure := by
      have hc : C / (Real.pi * (z 2)^3 / 6) = (243 / (8 * Real.pi)) * (z 2) := by
        dsimp [C]
        convert BallMeanBinding1157.weighted_coefficient_algebra (z 2) hy using 1 <;> ring
      calc
        _ = (C / (Real.pi * (z 2)^3 / 6)) *
            ∫ w in T, f w ∂KWA3SliceMeasure.spatialMeasure := by ring
        _ = _ := by rw [hc]
end KerRealWeightedBallTail1162
