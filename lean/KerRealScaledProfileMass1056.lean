import KerRealPoissonProfileMass1053
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
set_option autoImplicit false
noncomputable section
namespace KerRealScaledProfileMass1056
open KWA3StaticSlices KerRealPoissonProfile1050 KerRealRadialLaplacian1025 MeasureTheory
noncomputable def rho1056 (a : ℝ) (z : SpatialPoint) : ℝ :=
  (a ^ 3)⁻¹ * profile1045 (radialQ z / a ^ 2)

/-- Under the actual spatial dilation `a⁻¹ • z`, `radialQ` scales by `/ a ^ 2`. -/
theorem radialQ_inv_smul (a : ℝ) (z : SpatialPoint) :
    radialQ (a⁻¹ • z) = radialQ z / a ^ 2 := by
  simp only [radialQ, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_pow, inv_pow]
  ring

/-- Pointwise rewrite of `rho1056 a z` as `(a ^ 3)⁻¹` times the `a⁻¹`-dilated fixed profile. -/
theorem rho1056_eq_inv_pow_mul_comp_inv_smul (a : ℝ) (z : SpatialPoint) :
    rho1056 a z = (a ^ 3)⁻¹ * profile1045 (radialQ (a⁻¹ • z)) := by
  rw [rho1056, radialQ_inv_smul]

/-- The real vector-space dimension of `SpatialPoint = Fin 3 → ℝ` is `3`. -/
theorem finrank_spatialPoint : Module.finrank ℝ SpatialPoint = 3 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Haar dilation identity on `SpatialPoint = Fin 3 → ℝ` for the unscaled profile composition. -/
theorem integral_comp_inv_smul_profile1045 (a : ℝ) :
    (∫ z : SpatialPoint, profile1045 (radialQ (a⁻¹ • z))) =
      |a ^ 3| * (∫ z : SpatialPoint, profile1045 (radialQ z)) := by
  have h := MeasureTheory.Measure.integral_comp_inv_smul
    (volume : Measure SpatialPoint) (fun z : SpatialPoint => profile1045 (radialQ z)) a
  simpa only [finrank_spatialPoint, smul_eq_mul] using h

/-- Integral of the unscaled dilated profile `z ↦ profile1045 (radialQ z / a ^ 2)` on `SpatialPoint`. -/
theorem integral_profile1045_radialQ_div_sq (a : ℝ) :
    (∫ z : SpatialPoint, profile1045 (radialQ z / a ^ 2)) =
      |a ^ 3| * (∫ z : SpatialPoint, profile1045 (radialQ z)) := by
  simp_rw [← radialQ_inv_smul a]
  exact integral_comp_inv_smul_profile1045 a

/-- The accepted P02 fixed mass `∫ z, profile1045 (radialQ z)` is strictly positive. -/
theorem integral_profile1045_radialQ_pos :
    0 < (∫ z : SpatialPoint, profile1045 (radialQ z)) :=
  lt_of_lt_of_le (by norm_num) KerRealPoissonProfileMass1053.profile1045_mass.2.1

/-- For `0 < a`, the `(a ^ 3)⁻¹` prefactor cancels the `a ^ 3` Haar determinant factor. -/
theorem integral_rho1056 (a : ℝ) (ha : 0 < a) :
    (∫ z : SpatialPoint, rho1056 a z) =
      (∫ z : SpatialPoint, profile1045 (radialQ z)) := by
  unfold rho1056
  rw [MeasureTheory.integral_const_mul, integral_profile1045_radialQ_div_sq a]
  have ha3 : 0 < a ^ 3 := pow_pos ha 3
  rw [abs_of_nonneg (le_of_lt ha3), ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha3), one_mul]

/-- For `0 < a`, the Bochner integral of `rho1056 a` is strictly positive. -/
theorem integral_rho1056_pos (a : ℝ) (ha : 0 < a) :
    0 < (∫ z : SpatialPoint, rho1056 a z) := by
  rw [integral_rho1056 a ha]
  exact integral_profile1045_radialQ_pos

/-- Since the Bochner integral of `rho1056 a` is strictly positive for `0 < a`, `rho1056 a` is genuinely integrable. -/
theorem integrable_rho1056 (a : ℝ) (ha : 0 < a) :
    Integrable (rho1056 a) :=
  MeasureTheory.Integrable.of_integral_ne_zero (ne_of_gt (integral_rho1056_pos a ha))

theorem scaled_profile_mass (a : ℝ) (ha : 0 < a) :
    Integrable (rho1056 a) ∧
      (∫ z : SpatialPoint, rho1056 a z) =
        (∫ z : SpatialPoint, profile1045 (radialQ z)) ∧
      0 < (∫ z : SpatialPoint, rho1056 a z) :=
  ⟨integrable_rho1056 a ha, integral_rho1056 a ha, integral_rho1056_pos a ha⟩

end KerRealScaledProfileMass1056
