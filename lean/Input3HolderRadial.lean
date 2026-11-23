import CubeOrthogonality1160
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory Set Metric
namespace Input3HolderRadial

/-- The finite Pi norm is the coordinate supremum norm, with ordinary
three-dimensional Lebesgue measure. -/
abbrev Space := Fin 3 → ℝ
noncomputable def unitVolume := volume.real (ball (0 : Space) 1)
noncomputable def tail (t : ℝ) (x : Space) : ℝ := if t < ‖x‖ then ‖x‖^(-(10/3):ℝ) else 0
noncomputable def radial (t : ℝ) (x : Space) : ℝ := (max t ‖x‖)^(-(5/3):ℝ)

theorem unitVolume_pos : 0 < unitVolume := by
  apply ENNReal.toReal_pos
  · exact (measure_ball_pos volume (0:Space) one_pos).ne'
  · exact measure_ball_lt_top.ne

/-- Exact radial tail for the square of the far-region weight. -/
theorem integral_tail {t : ℝ} (ht : 0 < t) :
    ∫ x : Space, tail t x = 9 * unitVolume * t ^ (-(1/3):ℝ) := by
  let f (r : ℝ) := if t < r then r ^ (-(10/3):ℝ) else 0
  change ∫ x : Space, f (‖x‖) = _
  rw [integral_fun_norm_addHaar]
  simp only [Module.finrank_fin_fun,Fintype.card_fin,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
  have hg (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      s^2 * f s = (Ioi t).indicator (fun u : ℝ => u ^ (-(4/3):ℝ)) s := by
    by_cases h : t < s
    · rw [indicator_of_mem (show s ∈ Ioi t from h)]
      simp only [f,if_pos h,← Real.rpow_natCast,← Real.rpow_add hs]
      norm_num
    · simp [f,h,Set.indicator_of_not_mem (show s ∉ Ioi t from h)]
  rw [setIntegral_congr_fun measurableSet_Ioi hg, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi ht.le),integral_Ioi_rpow_of_lt (by norm_num) ht]
  norm_num [unitVolume]; ring

theorem integrable_tail {t : ℝ} (ht : 0 < t) : Integrable (tail t) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_tail ht]
  exact (mul_pos (mul_pos (by norm_num) unitVolume_pos) (Real.rpow_pos_of_pos ht _)).ne'

private theorem sq_shape {t : ℝ} (ht : 0 < t) (x : Space) :
    radial t x ^ 2 = (closedBall (0:Space) t).indicator
      (fun _ => t ^ (-(10/3):ℝ)) x + tail t x := by
  rw [radial,← Real.rpow_natCast,← Real.rpow_mul (le_max_of_le_left ht.le)]
  norm_num
  by_cases hx : ‖x‖ ≤ t
  · simp [tail,hx,not_lt.mpr hx,Set.indicator_of_mem,mem_closedBall_zero_iff,hx]
  · simp [tail,lt_of_not_ge hx,max_eq_right (le_of_not_ge hx),Set.indicator_of_not_mem,mem_closedBall_zero_iff,hx]

theorem radial_sq {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Space => radial t x ^ 2) ∧
      (∫ x : Space, radial t x ^ 2) = 10 * unitVolume * t ^ (-(1/3):ℝ) := by
  let B := closedBall (0:Space) t
  have hi : Integrable (B.indicator (fun _ : Space => t ^ (-(10/3):ℝ))) :=
    (integrableOn_const.mpr (Or.inr (isCompact_closedBall (0:Space) t).measure_lt_top)).integrable_indicator
      measurableSet_closedBall
  simp only [sq_shape ht]
  refine ⟨hi.add (integrable_tail ht), ?_⟩
  rw [integral_add hi (integrable_tail ht), integral_indicator_const,integral_tail ht,
    Measure.addHaar_real_closedBall volume _ ht.le]
  · simp only [Module.finrank_fin_fun,Fintype.card_fin,smul_eq_mul]
    have hp : t ^ 3 * t ^ (-(10/3):ℝ) = t ^ (-(1/3):ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add ht]; norm_num
    unfold unitVolume
    linear_combination (volume.real (ball (0:Space) 1)) * hp
  · exact measurableSet_closedBall

end Input3HolderRadial
