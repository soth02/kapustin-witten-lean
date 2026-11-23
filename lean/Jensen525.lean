import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Input2SteklovContraction525

/-- Scalar variance proof; no differentiability or pointwise boundedness is used. -/
theorem scalar_integral_sq_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℝ) (hm : 0 < m)
    (hmass : μ.real univ = m) (f : α → ℝ) (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ)^2 ≤ m * ∫ x, (f x)^2 ∂μ := by
  let A := ∫ x, f x ∂μ
  let b := A / m
  have hi : Integrable f μ := hf.integrable (by norm_num)
  have hs := hf.integrable_sq
  have hc : Integrable (fun _ : α => b^2) μ := integrable_const _
  have hx : 0 ≤ ∫ x, (f x - b)^2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have he : (fun x => (f x - b)^2) =
      (fun x => (f x)^2 - (2*b) * f x + b^2) := by
    funext x; ring
  have hadd := integral_add (hs.sub (hi.const_mul (2*b))) hc
  have hsub := integral_sub hs (hi.const_mul (2*b))
  simp only [Pi.sub_apply] at hadd
  rw [he, hadd, hsub, integral_const_mul, integral_const] at hx
  simp only [smul_eq_mul, hmass] at hx
  have hb : b*m = A := by dsimp [b]; field_simp
  change A^2 ≤ m * ∫ x, f x ^ 2 ∂μ
  nlinarith [mul_nonneg (le_of_lt hm) hx]

theorem norm_integral_sq_le {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (m : ℝ) (hm : 0 < m) (hmass : μ.real univ = m)
    (g : α → K) (hg : MemLp g 2 μ) :
    ‖∫ x, g x ∂μ‖^2 ≤ m * ∫ x, ‖g x‖^2 ∂μ := by
  have H := scalar_integral_sq_le μ m hm hmass (fun x => ‖g x‖) hg.norm
  have N := norm_integral_le_integral_norm (μ := μ) g
  have P : 0 ≤ ∫ x, ‖g x‖ ∂μ := integral_nonneg (fun x => norm_nonneg _)
  nlinarith [norm_nonneg (∫ x, g x ∂μ)]

theorem interval_jensen {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K]
    (R h : ℝ) (hh : 0 < h) (g : ℝ → K)
    (hg : MemLp g 2 (volume.restrict (Ioc R (R+h)))) :
    ‖h⁻¹ • ∫ t in R..R+h, g t‖^2 ≤
      h⁻¹ * ∫ t in R..R+h, ‖g t‖^2 := by
  have hm : (volume.restrict (Ioc R (R+h))).real univ = h := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal, le_of_lt hh]
  have H := norm_integral_sq_le (volume.restrict (Ioc R (R+h))) h hh hm g hg
  rw [intervalIntegral.integral_of_le (by linarith : R ≤ R+h),
    intervalIntegral.integral_of_le (by linarith : R ≤ R+h)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  have hi := mul_le_mul_of_nonneg_left H (sq_nonneg h⁻¹)
  calc
    (h⁻¹ * ‖∫ x in Ioc R (R+h), g x‖)^2 =
        h⁻¹^2 * ‖∫ x in Ioc R (R+h), g x‖^2 := by ring
    _ ≤ h⁻¹^2 * (h * ∫ x in Ioc R (R+h), ‖g x‖^2) := hi
    _ = h⁻¹ * ∫ x in Ioc R (R+h), ‖g x‖^2 := by field_simp; ring

end Input2SteklovContraction525
