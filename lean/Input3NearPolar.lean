import Input3NearChart
import Mathlib.Data.Real.Pi.Bounds
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
namespace Input3NearVolume

theorem polar (f : ℝ → ℝ) :
    (∫ x : E, f ‖x‖) = 2 * Real.pi^2 * ∫ t in Ioi (0:ℝ), t^3 * f t := by
  have hvol : volume.real (Metric.ball (0 : E) 1) = Real.pi^2 / 2 := by
    unfold Measure.real
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp [E])]
    norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]
  rw [integral_fun_norm_addHaar,hvol]
  simp only [E,finrank_euclideanSpace_fin,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
  ring

theorem radial_scaled (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y)
    (hi : Integrable (fun z : E => f ‖z‖)) :
    Integrable (fun z : E => f (‖z‖/y)) ∧
      (∫ z : E, f (‖z‖/y)) = y^4 * (2 * Real.pi^2) * ∫ t in Ioi (0:ℝ), t^3 * f t := by
  have he (z : E) : ‖y⁻¹ • z‖ = ‖z‖ / y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),div_eq_inv_mul]
  have h := (integrable_comp_smul_iff volume (fun z : E => f ‖z‖) (inv_ne_zero hy.ne')).mpr hi
  simp only [he] at h
  refine ⟨h,?_⟩
  have hv := Measure.integral_comp_smul_of_nonneg (volume : Measure E) (fun z : E => f ‖z‖)
    (y⁻¹) (hR := (inv_pos.mpr hy).le)
  simpa only [he,E,finrank_euclideanSpace_fin,inv_pow,inv_inv,smul_eq_mul,polar, mul_assoc] using hv

theorem shell_coefficient : 2 * Real.pi^2 / (1-3/64) ≤ 32 := by
  have h := Real.pi_lt_d2
  have h2 : Real.pi ^ 2 < (3.15:ℝ)^2 := by nlinarith [Real.pi_pos]
  norm_num at h2 ⊢
  linarith

end Input3NearVolume
