import KerRealPompeiuDisk789
import BallCS218

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealDiskToPlane218
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open MeasureTheory Set

/-- A horizontal slice at positive height of a field smooth on the open
upper half-space is continuous on the plane `ℂ`. -/
theorem slice_continuous218 (f : SpatialPoint → PairValue) (hf : PairSmooth f)
    (y : ℝ) (hy : 0 < y) : Continuous (fun ξ : ℂ => f ![ξ.re, ξ.im, y]) := by
  have hφ : Continuous (fun ξ : ℂ => (![ξ.re, ξ.im, y] : SpatialPoint)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  exact hf.continuousOn.comp_continuous hφ (fun ξ => by simpa [spatialH] using hy)

/-- `‖f z‖² = y² ‖heightDivide 1 f z‖²` at height `z 2 = y > 0`. -/
theorem slice_norm_sq218 (f : SpatialPoint → PairValue) (y : ℝ) (hy : 0 < y)
    (x0 x1 : ℝ) :
    ‖f ![x0, x1, y]‖ ^ 2 = y ^ 2 * ‖heightDivide 1 f ![x0, x1, y]‖ ^ 2 := by
  have h2 : (![x0, x1, y] : SpatialPoint) 2 = y := rfl
  simp only [heightDivide, h2, pow_one, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hy]
  rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy.ne'), one_mul]

/-- The disk integral of the squared slice is at most `y²` times the plane
integral of the squared inverse-height slice. -/
theorem disk_slice_le_plane218 (f : SpatialPoint → PairValue) (a y : ℝ) (hy : 0 < y)
    (hfi : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 f ![q 0, q 1, y]‖ ^ 2)) :
    (∫ ξ in Metric.ball (a : ℂ) y, ‖f ![ξ.re, ξ.im, y]‖ ^ 2) ≤
      y ^ 2 * ∫ q : Fin 2 → ℝ, ‖heightDivide 1 f ![q 0, q 1, y]‖ ^ 2 := by
  have he := Complex.volume_preserving_equiv_pi
  have hHc : Integrable (fun ξ : ℂ =>
      ‖heightDivide 1 f ![Complex.measurableEquivPi ξ 0,
        Complex.measurableEquivPi ξ 1, y]‖ ^ 2) :=
    (he.integrable_comp_emb Complex.measurableEquivPi.measurableEmbedding
      (g := fun q : Fin 2 → ℝ => ‖heightDivide 1 f ![q 0, q 1, y]‖ ^ 2)).mpr hfi
  have hpt : ∀ ξ : ℂ, ‖f ![ξ.re, ξ.im, y]‖ ^ 2 =
      y ^ 2 * ‖heightDivide 1 f ![Complex.measurableEquivPi ξ 0,
        Complex.measurableEquivPi ξ 1, y]‖ ^ 2 := by
    intro ξ
    exact slice_norm_sq218 f y hy ξ.re ξ.im
  have hint : Integrable (fun ξ : ℂ => ‖f ![ξ.re, ξ.im, y]‖ ^ 2) :=
    (hHc.const_mul (y ^ 2)).congr (ae_of_all _ fun ξ => (hpt ξ).symm)
  calc (∫ ξ in Metric.ball (a : ℂ) y, ‖f ![ξ.re, ξ.im, y]‖ ^ 2)
      ≤ ∫ ξ : ℂ, ‖f ![ξ.re, ξ.im, y]‖ ^ 2 :=
        setIntegral_le_integral hint
          (ae_of_all _ fun ξ => (sq_nonneg _ : (0 : ℝ) ≤ _))
    _ = ∫ ξ : ℂ, y ^ 2 * ‖heightDivide 1 f ![Complex.measurableEquivPi ξ 0,
          Complex.measurableEquivPi ξ 1, y]‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = y ^ 2 * ∫ ξ : ℂ, ‖heightDivide 1 f ![Complex.measurableEquivPi ξ 0,
          Complex.measurableEquivPi ξ 1, y]‖ ^ 2 :=
        integral_const_mul _ _
    _ = y ^ 2 * ∫ q : Fin 2 → ℝ, ‖heightDivide 1 f ![q 0, q 1, y]‖ ^ 2 := by
        rw [he.integral_comp'
          (fun q : Fin 2 → ℝ => ‖heightDivide 1 f ![q 0, q 1, y]‖ ^ 2)]

theorem disk_sq_le_plane218 (b c : SpatialPoint → PairValue) (hb : PairSmooth b)
    (hc : PairSmooth c) (a y α β u : ℝ) (hy : 0 < y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu : 0 ≤ u)
    (hbi : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2))
    (hci : Integrable (fun q : Fin 2 → ℝ => ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2))
    (hpt : u ≤ (Real.pi)⁻¹ * ∫ ξ in Metric.ball (a : ℂ) y,
      (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖)) :
    u ^ 2 ≤ (2 * y ^ 4 * α ^ 2 / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
      (2 * y ^ 4 * β ^ 2 / Real.pi) *
        (∫ q : Fin 2 → ℝ, ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2) := by
  have hcC := (slice_continuous218 c hc y hy).norm
  have hbC := (slice_continuous218 b hb y hy).norm
  have hg : Continuous (fun ξ : ℂ =>
      α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) :=
    (continuous_const.mul hcC).add (continuous_const.mul hbC)
  have hCS : (∫ ξ in Metric.ball (a : ℂ) y,
        (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖)) ^ 2 ≤
      Real.pi * y ^ 2 * ∫ ξ in Metric.ball (a : ℂ) y,
        (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) ^ 2 :=
    KerRealBallCauchySchwarz218.ball_integral_sq_le218 _ hg (a : ℂ) y hy
  have hci2 : IntegrableOn (fun ξ : ℂ => ‖c ![ξ.re, ξ.im, y]‖ ^ 2)
      (Metric.ball (a : ℂ) y) :=
    KerRealBallCauchySchwarz218.disk_integrable _ (hcC.pow 2) (a : ℂ) y
  have hbi2 : IntegrableOn (fun ξ : ℂ => ‖b ![ξ.re, ξ.im, y]‖ ^ 2)
      (Metric.ball (a : ℂ) y) :=
    KerRealBallCauchySchwarz218.disk_integrable _ (hbC.pow 2) (a : ℂ) y
  have hg2 : IntegrableOn (fun ξ : ℂ =>
      (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) ^ 2)
      (Metric.ball (a : ℂ) y) :=
    KerRealBallCauchySchwarz218.disk_integrable _ (hg.pow 2) (a : ℂ) y
  have hS : (∫ ξ in Metric.ball (a : ℂ) y,
        (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) ^ 2) ≤
      2 * α ^ 2 * (∫ ξ in Metric.ball (a : ℂ) y, ‖c ![ξ.re, ξ.im, y]‖ ^ 2) +
        2 * β ^ 2 * (∫ ξ in Metric.ball (a : ℂ) y, ‖b ![ξ.re, ξ.im, y]‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hci2.const_mul _) (hbi2.const_mul _)]
    refine setIntegral_mono hg2 ((hci2.const_mul _).add (hbi2.const_mul _)) ?_
    intro ξ
    show (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) ^ 2 ≤
      2 * α ^ 2 * ‖c ![ξ.re, ξ.im, y]‖ ^ 2 + 2 * β ^ 2 * ‖b ![ξ.re, ξ.im, y]‖ ^ 2
    nlinarith [sq_nonneg (α * ‖c ![ξ.re, ξ.im, y]‖ - β * ‖b ![ξ.re, ξ.im, y]‖)]
  have hJc := disk_slice_le_plane218 c a y hy hci
  have hJb := disk_slice_le_plane218 b a y hy hbi
  have hπ : 0 < Real.pi := Real.pi_pos
  have hU : u ^ 2 ≤ ((Real.pi)⁻¹ * ∫ ξ in Metric.ball (a : ℂ) y,
      (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖)) ^ 2 := by
    nlinarith
  calc u ^ 2
      ≤ ((Real.pi)⁻¹ * ∫ ξ in Metric.ball (a : ℂ) y,
          (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖)) ^ 2 := hU
    _ = (Real.pi)⁻¹ * (Real.pi)⁻¹ * (∫ ξ in Metric.ball (a : ℂ) y,
          (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖)) ^ 2 := by ring
    _ ≤ (Real.pi)⁻¹ * (Real.pi)⁻¹ * (Real.pi * y ^ 2 *
          ∫ ξ in Metric.ball (a : ℂ) y,
            (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (Real.pi)⁻¹ * y ^ 2 * ∫ ξ in Metric.ball (a : ℂ) y,
          (α * ‖c ![ξ.re, ξ.im, y]‖ + β * ‖b ![ξ.re, ξ.im, y]‖) ^ 2 := by
        field_simp
        ring
    _ ≤ (Real.pi)⁻¹ * y ^ 2 *
          (2 * α ^ 2 * (∫ ξ in Metric.ball (a : ℂ) y, ‖c ![ξ.re, ξ.im, y]‖ ^ 2) +
            2 * β ^ 2 * (∫ ξ in Metric.ball (a : ℂ) y, ‖b ![ξ.re, ξ.im, y]‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (Real.pi)⁻¹ * y ^ 2 *
          (2 * α ^ 2 * (y ^ 2 *
              ∫ q : Fin 2 → ℝ, ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
            2 * β ^ 2 * (y ^ 2 *
              ∫ q : Fin 2 → ℝ, ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left hJc (by positivity)
        · exact mul_le_mul_of_nonneg_left hJb (by positivity)
    _ = (2 * y ^ 4 * α ^ 2 / Real.pi) *
          (∫ q : Fin 2 → ℝ, ‖heightDivide 1 c ![q 0, q 1, y]‖ ^ 2) +
        (2 * y ^ 4 * β ^ 2 / Real.pi) *
          (∫ q : Fin 2 → ℝ, ‖heightDivide 1 b ![q 0, q 1, y]‖ ^ 2) := by ring

end KerRealDiskToPlane218
