import KerRealPompeiuDisk789
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealBallCauchySchwarz218
open MeasureTheory
open scoped ENNReal

theorem disk_volume (a : ℂ) (y : ℝ) (hy : 0 ≤ y) :
    (volume (Metric.ball a y)).toReal = Real.pi * y ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hy]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

theorem disk_integrable (g : ℂ → ℝ) (hg : Continuous g) (a : ℂ) (y : ℝ) :
    IntegrableOn g (Metric.ball a y) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall a y)).mono_set
    Metric.ball_subset_closedBall

set_option maxHeartbeats 600000 in
theorem ball_integral_sq_le218 (g : ℂ → ℝ) (hg : Continuous g) (a : ℂ) (y : ℝ)
    (hy : 0 < y) :
    (∫ ξ in Metric.ball a y, g ξ) ^ 2 ≤
      Real.pi * y ^ 2 * ∫ ξ in Metric.ball a y, g ξ ^ 2 := by
  let V : ℝ := Real.pi * y ^ 2
  let I : ℝ := ∫ ξ in Metric.ball a y, g ξ
  have hV : 0 < V := mul_pos Real.pi_pos (sq_pos_of_pos hy)
  have hi := disk_integrable g hg a y
  have hj := disk_integrable (fun z => g z ^ 2) (hg.pow 2) a y
  have hc := disk_integrable (fun _ : ℂ => I ^ 2) continuous_const a y
  have h1 : IntegrableOn (fun z => V ^ 2 * g z ^ 2) (Metric.ball a y) :=
    hj.const_mul (V ^ 2)
  have h2 : IntegrableOn (fun z => (2 * V * I) * g z) (Metric.ball a y) :=
    hi.const_mul (2 * V * I)
  have he : (∫ z in Metric.ball a y, (V * g z - I) ^ 2) =
      V ^ 2 * (∫ z in Metric.ball a y, g z ^ 2) - V * I ^ 2 := by
    have hf : (fun z => (V * g z - I) ^ 2) =
        (fun z => V ^ 2 * g z ^ 2 - (2 * V * I) * g z + I ^ 2) := by
      funext z; ring
    have ha : (∫ z in Metric.ball a y,
        V ^ 2 * g z ^ 2 - (2 * V * I) * g z + I ^ 2) =
        (∫ z in Metric.ball a y, V ^ 2 * g z ^ 2 - (2 * V * I) * g z) +
        ∫ _z in Metric.ball a y, I ^ 2 := by
      exact integral_add (h1.sub h2) hc
    have hs : (∫ z in Metric.ball a y, V ^ 2 * g z ^ 2 - (2 * V * I) * g z) =
        (∫ z in Metric.ball a y, V ^ 2 * g z ^ 2) -
        ∫ z in Metric.ball a y, (2 * V * I) * g z := by
      exact integral_sub h1 h2
    rw [hf, ha, hs, integral_const_mul,
      integral_const_mul, setIntegral_const]
    simp only [smul_eq_mul, measureReal_def, disk_volume a y hy.le]
    change V ^ 2 * (∫ z in Metric.ball a y, g z ^ 2) - (2 * V * I) * I +
      V * I ^ 2 = _
    ring
  have hn : 0 ≤ ∫ z in Metric.ball a y, (V * g z - I) ^ 2 :=
    setIntegral_nonneg measurableSet_ball (fun z _ => sq_nonneg _)
  rw [he] at hn
  have ht : 0 ≤ V * ((V * ∫ z in Metric.ball a y, g z ^ 2) - I ^ 2) := by
    nlinarith only [hn]
  have hd := nonneg_of_mul_nonneg_right ht hV
  change I ^ 2 ≤ V * _
  linarith only [hd]

end KerRealBallCauchySchwarz218
