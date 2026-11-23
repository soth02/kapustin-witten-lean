import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Real logarithms of actual positive complex moduli and the quadratic ratio.
No scalar estimate or complex logarithm branch is assumed. -/
noncomputable section
namespace KWEndLogBounds

theorem abs_log_norm_one_sub (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) :
    |Real.log ‖(1 : ℂ) - w‖| ≤ 2 * ‖w‖ := by
  have hr := norm_nonneg w
  have hlo : 1 - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) w
  have hhi : ‖(1 : ℂ) - w‖ ≤ 1 + ‖w‖ := by
    simpa only [norm_one] using norm_sub_le (1 : ℂ) w
  have hpos : 0 < ‖(1 : ℂ) - w‖ := by linarith
  have hinv : ‖(1 : ℂ) - w‖⁻¹ ≤ 1 + 2 * ‖w‖ := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    have hfactor : 0 ≤ 1 - 2 * ‖w‖ := by linarith
    have hprod := mul_nonneg hr hfactor
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1 + 2 * ‖w‖ by positivity)
    nlinarith
  apply abs_le.mpr
  constructor
  · have hlog := Real.one_sub_inv_le_log_of_pos hpos
    linarith
  · have hlog := Real.log_le_sub_one_of_pos hpos
    linarith

theorem quadratic_ratio_norm (a : ℝ) (z : ℂ) (hz : z ≠ 0) :
    ‖z ^ 2 - (a : ℂ) ^ 2‖ / ‖z‖ ^ 2 =
      ‖(1 : ℂ) - (a : ℂ) ^ 2 / z ^ 2‖ := by
  calc
    _ = ‖(z ^ 2 - (a : ℂ) ^ 2) / z ^ 2‖ := by rw [norm_div, norm_pow]
    _ = _ := by rw [sub_div, div_self (pow_ne_zero 2 hz)]

theorem quadratic_ratio_log_control (a : ℝ) (z : ℂ) (hz : z ≠ 0)
    (hsmall : 2 * a ^ 2 ≤ ‖z‖ ^ 2) :
    0 < ‖z ^ 2 - (a : ℂ) ^ 2‖ / ‖z‖ ^ 2 ∧
      |Real.log (‖z ^ 2 - (a : ℂ) ^ 2‖ / ‖z‖ ^ 2)| ≤
        2 * a ^ 2 / ‖z‖ ^ 2 := by
  have hden : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hnorm : ‖(a : ℂ) ^ 2 / z ^ 2‖ = a ^ 2 / ‖z‖ ^ 2 := by
    simp [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hw : ‖(a : ℂ) ^ 2 / z ^ 2‖ ≤ 1 / 2 := by
    rw [hnorm, div_le_iff₀ hden]
    linarith
  rw [quadratic_ratio_norm a z hz]
  constructor
  · have hlo : 1 - ‖(a : ℂ) ^ 2 / z ^ 2‖ ≤
        ‖(1 : ℂ) - (a : ℂ) ^ 2 / z ^ 2‖ := by
      simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) ((a : ℂ) ^ 2 / z ^ 2)
    linarith
  · have hlog := abs_log_norm_one_sub ((a : ℂ) ^ 2 / z ^ 2) hw
    rw [hnorm] at hlog
    simpa only [mul_div_assoc] using hlog

end KWEndLogBounds
