import A3StaticSlices
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
noncomputable section
namespace KerRealCubeInverseNormMass1053
open KWA3StaticSlices MeasureTheory
noncomputable def cubeInverseNorm (R : ℝ) (z : SpatialPoint) : ℝ :=
  if 0 < ‖z‖ ∧ ‖z‖ < R then ‖z‖⁻¹ else 0

/-- Dimension of the original spatial slice carrier `SpatialPoint = Fin 3 → ℝ`. -/
theorem finrank_spatialPoint : Module.finrank ℝ SpatialPoint = 3 := by
  simp [SpatialPoint]

/-- Real Lebesgue volume of the unit Pi-norm ball in `SpatialPoint = Fin 3 → ℝ`. -/
theorem volume_real_unitBall_spatialPoint :
    (volume : Measure SpatialPoint).real (Metric.ball (0 : SpatialPoint) 1) = 8 := by
  rw [MeasureTheory.measureReal_def, Real.volume_pi_ball (0 : SpatialPoint) zero_lt_one,
    Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
  norm_num

/-- Pointwise radial integrand reduction on `ℝ`: `y ^ 2 • (if 0 < y ∧ y < R then y⁻¹ else 0)`
equals the indicator of `Set.Ioo 0 R` applied to `y ↦ y`. -/
theorem radial_integrand_eq_indicator (R : ℝ) (y : ℝ) :
    y ^ (3 - 1) • (if 0 < y ∧ y < R then y⁻¹ else 0) =
      Set.indicator (Set.Ioo (0 : ℝ) R) (fun t : ℝ => t) y := by
  by_cases hy : 0 < y ∧ y < R
  · have hy_mem : y ∈ Set.Ioo (0 : ℝ) R := hy
    have hy_ne : y ≠ 0 := ne_of_gt hy.1
    rw [if_pos hy, Set.indicator_of_mem hy_mem, smul_eq_mul]
    calc
      y ^ (3 - 1) * y⁻¹ = y * (y * y⁻¹) := by ring
      _ = y * 1 := by rw [mul_inv_cancel₀ hy_ne]
      _ = y := mul_one y
  · have hy_nmem : y ∉ Set.Ioo (0 : ℝ) R := hy
    rw [if_neg hy, Set.indicator_of_not_mem hy_nmem, smul_zero]

/-- One-dimensional radial integral evaluation for `0 < R`. -/
theorem radial_integral_eval (R : ℝ) (hR : 0 < R) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (if 0 < y ∧ y < R then y⁻¹ else 0)) =
      R ^ 2 / 2 := by
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) R = Set.Ioo (0 : ℝ) R :=
    Set.inter_eq_self_of_subset_right (fun _ hx => hx.1)
  simp_rw [radial_integrand_eq_indicator R]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, hinter,
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hR.le, integral_id]
  ring

/-- Totalized Bochner integral of `cubeInverseNorm R` on `SpatialPoint` for `0 < R`. -/
theorem cubeInverseNorm_integral (R : ℝ) (hR : 0 < R) :
    (∫ z : SpatialPoint, cubeInverseNorm R z) = 12 * R ^ 2 := by
  change (∫ z : SpatialPoint, (fun y : ℝ => if 0 < y ∧ y < R then y⁻¹ else 0) ‖z‖) = 12 * R ^ 2
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure SpatialPoint))
    (fun y : ℝ => if 0 < y ∧ y < R then y⁻¹ else 0)]
  rw [finrank_spatialPoint, volume_real_unitBall_spatialPoint, radial_integral_eval R hR]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem cubeInverseNorm_mass (R : ℝ) (hR : 0 < R) :
    Integrable (cubeInverseNorm R) ∧
      (∫ z : SpatialPoint, cubeInverseNorm R z) = 12 * R ^ 2 := by
  have hint_eq : (∫ z : SpatialPoint, cubeInverseNorm R z) = 12 * R ^ 2 :=
    cubeInverseNorm_integral R hR
  have hne : (∫ z : SpatialPoint, cubeInverseNorm R z) ≠ 0 := by
    rw [hint_eq]
    positivity
  exact ⟨MeasureTheory.Integrable.of_integral_ne_zero hne, hint_eq⟩
end KerRealCubeInverseNormMass1053
